// Copyright (c) 2026 Houston Haynes / Braidpoint
// SPDX-License-Identifier: MIT

/// Source-owned immutable identity snapshots, independent of diagnostic rendering.
module Clef.Compiler.NativeTypedTree.TypeIdentities

open Clef.Compiler.NativeTypedTree.NativeTypes
open Clef.Compiler.NativeTypedTree.UnionFind

let constructor (tycon: TypeConRef) : ConstructorIdentity =
    { Declaration = NominalTypeIdentity.ofConstructor tycon
      Parameters = tycon.ParamKinds
      NativeKind = tycon.NTUKind }

/// Normalize the current source substitution once, then copy identities rather than cells.
/// Unresolved variables retain their representative identity and sort. This operation makes
/// no representation decision and proves neither resolution nor runtime admission.
let rec ofType (ty: NativeType) : TypeIdentity =
    match applySubst ty with
    | NativeType.TApp (tycon, arguments) -> TypeIdentity.Application(constructor tycon, List.map ofType arguments)
    | NativeType.TNum (carrier, dimension) ->
        let carrier =
            match CarrierRef.resolve carrier with
            | CarrierRef.Carrier tycon -> CarrierIdentity.Constructor(constructor tycon)
            | CarrierRef.CVar parameter -> CarrierIdentity.Variable(parameter.Id, parameter.Kind)
        TypeIdentity.Numeric(carrier, dimension)
    | NativeType.TMeasure dimension -> TypeIdentity.Measure dimension
    | NativeType.TVar parameter ->
        let representative, _ = find parameter
        TypeIdentity.Variable(representative.Id, representative.Kind)
    | NativeType.TFun (domain, range) -> TypeIdentity.Function(ofType domain, ofType range)
    | NativeType.TTuple (elements, isStruct) -> TypeIdentity.Tuple(isStruct, List.map ofType elements)
    | NativeType.TAnon (fields, isStruct) -> TypeIdentity.AnonymousRecord(isStruct, fields |> List.map (fun (name, ty) -> name, ofType ty))
    | NativeType.TUnion (tycon, cases) ->
        TypeIdentity.Union(constructor tycon,
            cases |> List.map (fun case -> case.Name, case.Index, case.Fields |> List.map (fun (name, ty) -> name, ofType ty)))
    | NativeType.TForall (parameters, body) -> TypeIdentity.Forall(parameters |> List.map (fun parameter -> parameter.Id, parameter.Kind), ofType body)
    | NativeType.TByref (element, kind) -> TypeIdentity.Byref(kind, ofType element)
    | NativeType.TNativePtr element -> TypeIdentity.NativePointer(ofType element)
    | NativeType.TLazy element -> TypeIdentity.Lazy(ofType element)
    | NativeType.TSeq element -> TypeIdentity.Sequence(ofType element)
    | NativeType.TSeqEnumerator element -> TypeIdentity.Enumerator(ofType element)
    | NativeType.TList element -> TypeIdentity.List(ofType element)
    | NativeType.TMap (key, value) -> TypeIdentity.Map(ofType key, ofType value)
    | NativeType.TSet element -> TypeIdentity.Set(ofType element)
    | NativeType.TError message -> TypeIdentity.Error message
/// Frame typed specialization arguments without using diagnostic type formatting.
let private frame tag values =
    (tag :: values) |> List.map (fun value -> string (String.length value) + ":" + value) |> String.concat ""

let private frameOptions tag values =
    (values, Some []) ||> List.foldBack (Option.map2 (fun value rest -> value :: rest))
    |> Option.map (frame tag)

let private parameterKind = function
    | TypeParamKind.Type -> "type"
    | TypeParamKind.Measure -> "measure"
    | TypeParamKind.Carrier -> "carrier"

let private width = function
    | NTUWidth.Fixed bits -> frame "fixed" [string bits]
    | NTUWidth.Resolved WidthDimension.Pointer -> "pointer"
    | NTUWidth.Resolved WidthDimension.Register -> "register"

let private nativeKind = function
    | NTUKind.NTUint size -> frame "int" [width size]
    | NTUKind.NTUuint size -> frame "uint" [width size]
    | NTUKind.NTUfloat size -> frame "float" [width size]
    | NTUKind.NTUposit (size, exponent) -> frame "posit" [width size; string exponent]
    | NTUKind.NTUptr -> "ptr"
    | NTUKind.NTUfnptr -> "fnptr"
    | NTUKind.NTUsize -> "size"
    | NTUKind.NTUdiff -> "diff"
    | NTUKind.NTUstring -> "string"
    | NTUKind.NTUbool -> "bool"
    | NTUKind.NTUchar -> "char"
    | NTUKind.NTUunit -> "unit"
    | NTUKind.NTUdecimal -> "decimal"
    | NTUKind.NTUlazy -> "lazy"
    | NTUKind.NTUseq -> "seq"
    | NTUKind.NTUarray -> "array"
    | NTUKind.NTUborrowedview -> "borrowed-view"
    | NTUKind.NTUlist -> "list"
    | NTUKind.NTUmap -> "map"
    | NTUKind.NTUset -> "set"
    | NTUKind.NTUuuid -> "uuid"
    | NTUKind.NTUdatetime -> "datetime"
    | NTUKind.NTUtimespan -> "timespan"

let private nominalKey (identity: ConstructorIdentity) =
    frame "constructor"
        [ frame "module" identity.Declaration.Module
          identity.Declaration.Name
          frame "parameter-kinds" (List.map parameterKind identity.Parameters)
          identity.NativeKind |> Option.map nativeKind |> Option.defaultValue "" ]

let private binder scope id kind =
    scope |> List.tryFindIndex ((=) (id, kind)) |> Option.map (string >> List.singleton >> frame "bound")

let private dimensionKey externalMeasure scope (dimension: Clef.Compiler.NativeTypedTree.DimensionAlgebra.Dimension) =
    let bases =
        dimension.Bases |> Map.toList |> List.map (fun (decl, exponent) ->
            frame "base" [frame "module" decl.Module; decl.Name; string exponent])
    let powers = dimension.Vars |> Map.toList |> List.map (fun (variable, exponent) -> variable.Id, exponent) |> Map.ofList
    let variables =
        scope |> List.indexed |> List.choose (fun (ordinal, (id, kind)) ->
            if kind <> TypeParamKind.Measure then None else
            powers.TryFind id |> Option.map (fun exponent -> frame "variable" [string ordinal; string exponent]))
    if variables.Length = dimension.Vars.Count then
        Some (frame "dimension" [frame "bases" bases; frame "variables" variables])
    else
        let localIds = scope |> List.choose (fun (id, kind) -> if kind = TypeParamKind.Measure then Some id else None) |> Set.ofList
        let external =
            powers |> Map.toList |> List.choose (fun (id, exponent) ->
                if localIds.Contains id then None
                else
                    externalMeasure id |> Option.map (fun (address, ordinal) ->
                        frame "lexical-variable" [address; string ordinal; string exponent]) |> Some)
        if variables.Length + external.Length <> dimension.Vars.Count then None
        else
            frameOptions "variables" (List.map Some variables @ List.sort external)
            |> Option.map (fun variableFrame -> frame "dimension" [frame "bases" bases; variableFrame])

let private byrefKind = function
    | ByrefKind.In -> "in"
    | ByrefKind.Out -> "out"
    | ByrefKind.InOut -> "inout"

let rec private specializationType externalMeasure scope ty =
    let from child = specializationType externalMeasure scope child
    let unary tag child = frameOptions tag [from child]
    match ty with
    | TypeIdentity.Application (ctor, arguments) -> frameOptions "application" (Some (nominalKey ctor) :: List.map from arguments)
    | TypeIdentity.Numeric (carrier, dimension) ->
        let carrierKey =
            match carrier with
            | CarrierIdentity.Constructor ctor -> Some (nominalKey ctor)
            | CarrierIdentity.Variable (id, kind) -> binder scope id kind
        frameOptions "numeric" [carrierKey; dimensionKey externalMeasure scope dimension]
    | TypeIdentity.Measure dimension -> frameOptions "measure" [dimensionKey externalMeasure scope dimension]
    | TypeIdentity.Variable (id, kind) -> binder scope id kind
    | TypeIdentity.Function (domain, range) -> frameOptions "function" [from domain; from range]
    | TypeIdentity.Tuple (isStruct, elements) -> frameOptions "tuple" (Some (string isStruct) :: List.map from elements)
    | TypeIdentity.AnonymousRecord (isStruct, fields) ->
        let field (name, ty) = frameOptions "field" [Some name; from ty]
        frameOptions "record" (Some (string isStruct) :: List.map field fields)
    | TypeIdentity.Union (ctor, cases) ->
        let field (name, ty) =
            let label = name |> Option.map (List.singleton >> frame "named") |> Option.defaultValue "unnamed"
            frameOptions "field" [Some label; from ty]
        let case (name, tag, fields) = frameOptions "case" (Some name :: Some (string tag) :: List.map field fields)
        frameOptions "union" (Some (nominalKey ctor) :: List.map case cases)
    | TypeIdentity.Forall (parameters, body) ->
        frameOptions "forall"
            [Some (frame "parameters" (parameters |> List.map (snd >> parameterKind)))
             specializationType externalMeasure (parameters @ scope) body]
    | TypeIdentity.Byref (kind, element) -> frameOptions "byref" [Some (byrefKind kind); from element]
    | TypeIdentity.NativePointer element -> unary "pointer" element
    | TypeIdentity.Lazy element -> unary "lazy" element
    | TypeIdentity.Sequence element -> unary "sequence" element
    | TypeIdentity.Enumerator element -> unary "enumerator" element
    | TypeIdentity.List element -> unary "list" element
    | TypeIdentity.Map (key, value) -> frameOptions "map" [from key; from value]
    | TypeIdentity.Set element -> unary "set" element
    | TypeIdentity.Error _ -> None

/// A free measure needs a checked lexical declaration and its parameter ordinal.
let internal specializationKey (externalMeasure: int -> (string * int) option) arguments =
    arguments
    |> List.map (function
        | None -> Some "omitted"
        | Some ty -> ofType ty |> specializationType externalMeasure [] |> Option.map (List.singleton >> frame "argument"))
    |> frameOptions "specialization"

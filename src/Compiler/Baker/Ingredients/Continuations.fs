// Copyright (c) 2026 Houston Haynes / Braidpoint
// SPDX-License-Identifier: MIT

/// Typed continuation ingredients consume settled frame residence and source
/// slot identities. Range-bearing reads and constants preserve those facts
/// during runtime graph construction after range analysis.
module Clef.Compiler.Baker.Ingredients.Continuations

open XParsec.Parsers
open Clef.Compiler.NativeTypedTree.NativeTypes
open Clef.Compiler.PSGSaturation.SemanticGraph.Types
open Clef.Compiler.Baker.Ingredients.SaturationCombinators
open Clef.Compiler.Baker.Ingredients.Primitives

/// Continuation nodes use the shared PSG emission ingredient.
let create = createWithChildren

let index (value: int) =
    saturation {
        let! state = getUserState
        let node = mkNode state (SemanticKind.Literal (NativeLiteral.Int(int64 value, NTUKind.NTUint(NTUWidth.Resolved WidthDimension.Pointer)))) Types.nintType []
        let node = { node with ValueRange = Some (ValueRange.bounded (bigint value) (bigint value)) }
        do! emit node
        return node.Id
    }

let integer (value: int) =
    saturation {
        let! state = getUserState
        let node = mkNode state (SemanticKind.Literal (NativeLiteral.Int(int64 value, NTUKind.NTUint(NTUWidth.Resolved WidthDimension.Register)))) Types.intType []
        let node = { node with ValueRange = Some (ValueRange.bounded (bigint value) (bigint value)) }
        do! emit node
        return node.Id
    }

/// A finite domain established by the owning construction, not a width choice.
/// Earlier recipes still use the ordinary helpers and their later range pass.
let private within range kind ty children =
    saturation {
        let! state = getUserState
        let node = mkNode state kind ty children
        do! emit { node with ValueRange = Some range }
        return node.Id
    }

let mutableBindingWithin range name value ty = within range (SemanticKind.Binding(name, true, false, None)) ty [value]
let referenceWithin range name binding ty = within range (SemanticKind.VarRef(name, Some binding)) ty []
let assignWithin range binding name ty value =
    saturation {
        let! target = referenceWithin range name binding ty
        return! create (SemanticKind.Set(target, value)) Types.unitType [target; value]
    }

let mutableBinding name value ty = create (SemanticKind.Binding(name, true, false, None)) ty [value]

let assign binding name ty value =
    saturation {
        let! target = varRef name (Some binding) ty
        return! create (SemanticKind.Set(target, value)) Types.unitType [target; value]
    }

let read frame (slot: SemanticNode) =
    saturation {
        let! state = getUserState
        let node = mkNode state (SemanticKind.FrameRead(frame, slot.Id)) slot.Type [frame]
        do! emit { node with ValueRange = slot.ValueRange }
        return node.Id
    }

let write frame slot value = create (SemanticKind.FrameWrite(frame, slot, value)) Types.unitType [frame; value]

let block actions ty = create (SemanticKind.Sequential actions) ty actions

[<RequireQualifiedAccess>]
type internal IndexDispatchRole =
    | SequenceAction
    | SequenceResume
    | AsyncResume

let internal sequenceMachine = "Seq.resume"
let internal asyncMachine = "Async.frame"

let internal indexDispatchRoleName = function
    | IndexDispatchRole.SequenceAction -> "sequence-action"
    | IndexDispatchRole.SequenceResume -> "sequence-resume"
    | IndexDispatchRole.AsyncResume -> "async-resume"

let private sourceKey role = "Continuation.IndexSource/" + indexDispatchRoleName role

let private producingMachine = function
    | IndexDispatchRole.AsyncResume -> asyncMachine
    | IndexDispatchRole.SequenceAction | IndexDispatchRole.SequenceResume -> sequenceMachine

/// Ordered producer provenance: the checked source occurrence, then its callable.
let internal indexDispatchSource (node: SemanticNode) =
    let producer =
        match node.Metadata.TryFind ElaborationMetadata.For with
        | Some (MetadataValue.String owner) -> Some owner
        | _ -> None
    [IndexDispatchRole.SequenceAction; IndexDispatchRole.SequenceResume; IndexDispatchRole.AsyncResume]
    |> List.choose (fun role -> node.Metadata.TryFind (sourceKey role) |> Option.map (fun value -> role, value))
    |> function
    | [role, MetadataValue.NodeIdList [origin; callable]]
        when origin <> callable && producer = Some (producingMachine role) ->
        Ok (Some (role, origin, callable))
    | [] ->
        match producer with
        | Some owner when owner = sequenceMachine || owner = asyncMachine -> Error ()
        | _ -> Ok None
    | _ -> Error ()

let internal dispatch role origin callable selector cases otherwise =
    saturation {
        let! state = getUserState
        let children = selector :: (cases |> List.map snd) @ [otherwise]
        let node = mkNode state (SemanticKind.ContinuationDispatch(selector, cases, otherwise)) Types.unitType children
        let source = MetadataValue.NodeIdList [origin; callable]
        do! emit { node with Metadata = node.Metadata.Add(sourceKey role, source) }
        return node.Id
    }

let rec collect make = function
    | [] -> saturation { return [] }
    | item :: rest -> saturation {
        let! value = make item
        let! values = collect make rest
        return value :: values
      }

/// A typed occurrence that retains the analysed range of the source value it
/// stands for. Construction after range settlement publishes no new range.
let createWithRange (range: ValueRange option) kind ty children =
    saturation {
        let! state = getUserState
        let node = mkNode state kind ty children
        do! emit { node with ValueRange = range }
        return node.Id
    }

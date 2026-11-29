// Normative: clef-lang-spec/spec/{namespaces-and-modules,inference-name-resolution,units-of-measure}.md
module Clef.Compiler.Service.Tests.ModuleScopeCases

open System
open System.IO
open Clef.Compiler.NativeService
open Clef.Compiler.Project
open Clef.Compiler.NativeTypedTree.NativeTypes
open Clef.Compiler.PSGSaturation.SemanticGraph.Types
open Clef.Compiler.PSGSaturation.SemanticGraph.Diagnostics

let private check (files: (string * string) list) =
    files
    |> List.map (fun (file, source) ->
        match parseStringWithDefaults source file with
        | ParseSuccess input -> input
        | ParseError errors -> failwithf "Parse failed for %s: %A" file errors)
    |> checkParsedInputs

let private checkLibraryProject (files: (string * string) list) =
    let directory = Directory.CreateTempSubdirectory("clef-module-scope-")
    try
        let sourceNames =
            files |> List.map (fun (name, source) ->
                File.WriteAllText(Path.Combine(directory.FullName, name), source)
                sprintf "\"%s\"" name)
            |> String.concat ", "
        let manifest = Path.Combine(directory.FullName, "App.fidproj")
        File.WriteAllText(manifest,
            "[package]\nname = \"ModuleScope\"\n[compilation]\ntarget = \"library\"\n"
            + "[build]\noutput_kind = \"library\"\nsources = [" + sourceNames + "]\n")
        match ProjectChecker.checkProject manifest with
        | Ok result when not (ProjectChecker.hasErrors result) -> result
        | Ok result -> failwithf "Unexpected project diagnostics: %A" (ProjectChecker.getErrorMessages result)
        | Result.Error error -> failwithf "Could not check the module-scope project: %A" error
    finally
        directory.Delete true

let private noErrors (result: CheckResult) =
    let errors = result.Diagnostics |> List.filter (fun d -> d.Severity = NativeDiagnosticSeverity.Error)
    if not errors.IsEmpty then failwithf "Unexpected errors: %A" errors

// Parser coordinates are one-based lines and zero-based UTF-16 columns.
let private site file (source: string) line (needle: string) =
    let text = source.Split('\n').[line - 1]
    let column = text.IndexOf(needle, StringComparison.Ordinal)
    if column < 0 then failwithf "No '%s' at %s:%d" needle file line
    (file, line, column)

let private contains (file, line, column) (range: SourceRange) =
    range.File = file
    && (range.Start.Line, range.Start.Column) <= (line, column)
    && (line, column) < (range.End.Line, range.End.Column)

let private errorAt position (result: CheckResult) =
    match result.Diagnostics |> List.tryFind (fun d ->
        d.Severity = NativeDiagnosticSeverity.Error && contains position d.Range) with
    | Some diagnostic -> diagnostic
    | None -> failwithf "Expected an error at %A; diagnostics: %A" position result.Diagnostics

let private bindingAt file line (result: CheckResult) =
    let currentDeclarations =
        result.Graph.Nodes.Values |> Seq.collect (fun node ->
            match node.Kind with
            | SemanticKind.ModuleDef(_, members) | SemanticKind.Sequential members -> members :> seq<_>
            | _ -> Seq.empty) |> Set.ofSeq
    result.Graph.Nodes.Values
    |> Seq.filter (fun node ->
        // Applied specialization retains the source declaration as historical
        // evidence. These library checks have no executable entry point, so
        // lexical declaration membership (not reachability) selects its clone.
        currentDeclarations.Contains node.Id && node.Range.File = file && node.Range.Start.Line = line
        && match node.Kind with SemanticKind.Binding _ -> true | _ -> false)
    |> Seq.exactlyOne

let private referencesAt position (result: CheckResult) =
    result.Graph.Nodes.Values
    |> Seq.choose (fun node ->
        match node.Kind with
        | SemanticKind.VarRef(_, Some definition) when contains position node.Range -> Some definition
        | _ -> None)
    |> Seq.toList

let private referenceTo position definitionFile definitionLine result =
    let expected = (bindingAt definitionFile definitionLine result).Id
    let actual = referencesAt position result
    if actual <> [expected] then
        failwithf "Expected reference at %A to %s:%d (%A), got %A"
            position definitionFile definitionLine expected actual

let private unresolved position result =
    let diagnostic = errorAt position result
    let references = referencesAt position result
    if not references.IsEmpty then
        failwithf "Unavailable name at %A retained definition edges %A" position references
    diagnostic

// clef #211: same-module callable dependency groups are discovered from source,
// so the mutual/self controls belong with the other module-scope name-resolution
// cases. Growth reason: one existing owner carries the whole module-scope family;
// no new test file or owner is introduced.
let private settledMembers (result: CheckResult) =
    result.Graph.Nodes.Values |> Seq.collect (fun node ->
        match node.Kind with
        | SemanticKind.ModuleDef(_, members) | SemanticKind.Sequential members -> members :> seq<_>
        | _ -> Seq.empty) |> Set.ofSeq

let private declaration name (result: CheckResult) =
    let members = settledMembers result
    let found =
        result.Graph.Nodes.Values |> Seq.filter (fun node ->
            Set.contains node.Id members
            && match node.Kind with SemanticKind.Binding(declared, _, _, _) -> declared = name | _ -> false)
    match Seq.toList found with
    | [node] -> node
    | _ -> failwithf "Expected exactly one settled declaration of '%s': %A" name (Seq.toList found)

let private nodeOf id (result: CheckResult) =
    result.Graph.Nodes.Values |> Seq.find (fun node -> node.Id = id)

let private settlesAsCheckedGroup (node: SemanticNode) =
    match node.Kind with
    | SemanticKind.Binding(_, _, true, _) -> true
    | _ -> false

let private referenceToNode node position (result: CheckResult) =
    let actual = referencesAt position result
    if actual <> [node.Id] then
        failwithf "Expected the reference at %A to bind declaration %A, got %A" position node.Id actual

let private mutualSource =
    "module ImplicitScc\n\nlet even (n : int) : bool =\n    if n = 0 then\n        true\n    else\n        odd (n - 1)\n\nlet odd (n : int) : bool =\n    if n = 0 then\n        false\n    else\n        even (n - 1)\n\nlet reached () : bool = even 4\n"

let private units =
    "module Demo.Units\n[<Measure>] type m\n[<Measure>] type s\nlet speed (distance: float<m>) (elapsed: float<s>) = distance / elapsed\n"

let private interleavedSource =
    "module LexicalControl\n\nlet even (n: int): bool =\n    if n = 0 then true else odd (n - 1)\n\nlet threshold = 0\n\nlet odd (n: int): bool =\n    if n = threshold then false else even (n - 1)\n\nlet reached () : bool = even 4\n"

let private simpleUnits =
    "module Demo.Units\nlet speed distance elapsed = distance / elapsed\n"

let tests = [
    "removing and restoring an import removes and restores the definition edge", fun () ->
        let main =
            "module Demo.Main\nopen Demo.Units\n[<EntryPoint>]\nlet main argv =\n    let velocity = speed 12.0<m> 3.0<s>\n    if velocity > 0.0<m/s> then 0 else 1\n"
        let run source = check ["Units.clef", units; "Main.clef", source]
        let position = site "Main.clef" main 5 "speed"
        let good = run main
        noErrors good
        referenceTo position "Units.clef" 4 good
        let withoutOpen = run (main.Replace("open Demo.Units", "// open Demo.Units"))
        let diagnostic = unresolved position withoutOpen
        if not (diagnostic.Message.Contains("speed", StringComparison.Ordinal)) then
            failwithf "Missing import diagnostic did not identify speed: %A" diagnostic
        if Diagnostic.effectiveSeverity diagnostic <> NativeDiagnosticSeverity.Error then
            failwithf "Reachable missing-name diagnostic was demoted: %A" diagnostic
        let restored = run main
        noErrors restored
        referenceTo position "Units.clef" 4 restored

    "removing an imported definition cannot retain a reference from an earlier check", fun () ->
        let main = "module Demo.Main\nopen Demo.Units\nlet value = speed 12.0 3.0\n"
        let position = site "Main.clef" main 3 "speed"
        let run provider = check ["Units.clef", provider; "Main.clef", main]
        let good = run simpleUnits
        noErrors good
        referenceTo position "Units.clef" 2 good
        run (simpleUnits.Replace("let speed", "// let speed")) |> unresolved position |> ignore
        let restored = run simpleUnits
        noErrors restored
        referenceTo position "Units.clef" 2 restored

    "fully qualified values and measures require no open", fun () ->
        let main =
            "module Demo.Main\nlet value = Demo.Units.speed 12.0<Demo.Units.m> 3.0<Demo.Units.s>\n"
        let result = check ["Units.clef", units; "Main.clef", main]
        noErrors result
        referenceTo (site "Main.clef" main 2 "Demo.Units.speed") "Units.clef" 4 result

    "same-namespace sibling modules remain accessible by module name", fun () ->
        let first = "namespace Demo\nmodule Units =\n    let speed distance elapsed = distance / elapsed\n"
        let second = "namespace Demo\nmodule Main =\n    let value = Units.speed 12.0 3.0\n"
        let result = check ["Units.clef", first; "Main.clef", second]
        noErrors result
        referenceTo (site "Main.clef" second 3 "Units.speed") "Units.clef" 3 result

    "opening a parent exposes child modules but not their contents", fun () ->
        let qualified = "module Client\nopen Demo\nlet value = Units.speed 12.0 3.0\n"
        let good = check ["Units.clef", simpleUnits; "Main.clef", qualified]
        noErrors good
        referenceTo (site "Main.clef" qualified 3 "Units.speed") "Units.clef" 2 good
        let flattened = qualified.Replace("Units.speed", "speed")
        check ["Units.clef", simpleUnits; "Main.clef", flattened]
        |> unresolved (site "Main.clef" flattened 3 "speed") |> ignore

    "an open in one file does not leak into another module", fun () ->
        let first = "module First\nopen Demo.Units\nlet value = speed 12.0 3.0\n"
        let second = "module Second\nlet value = speed 12.0 3.0\n"
        let result = check ["Units.clef", simpleUnits; "First.clef", first; "Second.clef", second]
        referenceTo (site "First.clef" first 3 "speed") "Units.clef" 2 result
        unresolved (site "Second.clef" second 2 "speed") result |> ignore

    "an open in one nested module does not leak into its sibling", fun () ->
        let main =
            "module Client\nmodule First =\n    open Demo.Units\n    let value = speed 12.0 3.0\nmodule Second =\n    let value = speed 12.0 3.0\n"
        let result = check ["Units.clef", simpleUnits; "Main.clef", main]
        referenceTo (site "Main.clef" main 4 "speed") "Units.clef" 2 result
        unresolved (site "Main.clef" main 6 "speed") result |> ignore

    "measure names are available only through their lexical import or qualified path", fun () ->
        let measures = "module Demo.Measures\n[<Measure>] type distance\n"
        let main = "module Demo.Main\nopen Demo.Measures\nlet value = 1.0<distance>\n"
        let run source = check ["Measures.clef", measures; "Main.clef", source]
        run main |> noErrors
        run (main.Replace("open Demo.Measures", "// open Demo.Measures"))
        |> errorAt (site "Main.clef" main 3 "distance") |> ignore
        run (main.Replace("open Demo.Measures", "// open Demo.Measures").Replace("1.0<distance>", "1.0<Demo.Measures.distance>"))
        |> noErrors

    "a local declaration shadows an imported value with its own definition edge", fun () ->
        let main =
            "module Demo.Main\nopen Demo.Units\nlet speed distance elapsed = distance + elapsed\nlet value = speed 12.0 3.0\n"
        let result = check ["Units.clef", simpleUnits; "Main.clef", main]
        noErrors result
        referenceTo (site "Main.clef" main 4 "speed") "Main.clef" 3 result

    "record annotations preserve canonical ownership through open and qualification", fun () ->
        let provider = "module Demo.Types\ntype Token = { Value: int }\n"
        let main = "module Client\nopen Demo.Types\nlet keep (value: Token) = value\n"
        let run source = check ["Types.clef", provider; "Main.clef", source]
        let imported = run main
        noErrors imported
        let withoutOpen = main.Replace("open Demo.Types", "// open Demo.Types")
        run withoutOpen |> errorAt (site "Main.clef" main 3 "Token") |> ignore
        let qualified = run (withoutOpen.Replace("value: Token", "value: Demo.Types.Token"))
        noErrors qualified
        let owner result =
            match (bindingAt "Main.clef" 3 result).Type with
            | NativeType.TFun(NativeType.TApp(owner, []), _) -> owner.Name, owner.Module
            | ty -> failwithf "Record annotation lost its owner: %A" ty
        if owner imported <> owner qualified then
            failwith "Import and qualification selected different nominal record owners"

    "type aliases follow lexical imports without flattening child modules", fun () ->
        let provider = "module Demo.Types\ntype Count = int\n"
        let imported = "module Client\nopen Demo.Types\nlet count: Count = 1\n"
        let run source = check ["Types.clef", provider; "Main.clef", source]
        run imported |> noErrors
        let parentOnly = imported.Replace("open Demo.Types", "open Demo")
        run parentOnly |> errorAt (site "Main.clef" parentOnly 3 "Count") |> ignore
        run (parentOnly.Replace("count: Count", "count: Types.Count")) |> noErrors
        let sibling = "module Sibling\nlet count: Count = 1\n"
        check ["Types.clef", provider; "Main.clef", imported; "Sibling.clef", sibling]
        |> errorAt (site "Sibling.clef" sibling 2 "Count") |> ignore

    "global qualification bypasses a lexical module shadow for values and aliases", fun () ->
        let provider = "module Demo.Types\ntype Count = int\nlet marker = 41\n"
        let main =
            "module Client\nmodule Demo =\n    module Types =\n        type Count = bool\n        let marker = true\nlet local: Demo.Types.Count = Demo.Types.marker\nlet absolute: global.Demo.Types.Count = global.Demo.Types.marker\n"
        let result = check ["Types.clef", provider; "Main.clef", main]
        noErrors result
        referenceTo (site "Main.clef" main 6 "Demo.Types.marker") "Main.clef" 5 result
        referenceTo (site "Main.clef" main 7 "global.Demo.Types.marker") "Types.clef" 3 result

    "qualified record context resolves a literal without importing its labels", fun () ->
        let provider = "module Demo.Types\ntype Token = { Value: int }\ntype Other = { Value: int }\n"
        let main = "module Client\nlet token: Demo.Types.Token = ({ Value = 1 })\n"
        let run source = check ["Types.clef", provider; "Main.clef", source]
        run main |> noErrors
        let unannotated = "module Client\nlet token = { Value = 1 }\n"
        run unannotated |> errorAt (site "Main.clef" unannotated 2 "Value") |> ignore
        let following = main + "let stray = { Value = 2 }\n"
        run following |> errorAt (site "Main.clef" following 3 "Value") |> ignore
        let conflicting = main.Replace("{ Value = 1 }", "{ Demo.Types.Other.Value = 1 }")
        let diagnostic = run conflicting |> errorAt (site "Main.clef" conflicting 2 "Demo.Types.Other.Value")
        if diagnostic.Code <> "CCS8003" then failwithf "Conflicting field owner was not rejected: %A" diagnostic

    "qualified record context retains concrete measure arguments", fun () ->
        let provider = "module Demo.Types\ntype Quantity<[<Measure>] 'u> = { Value: float<'u> }\n"
        let main = "module Client\n[<Measure>] type m\n[<Measure>] type s\nlet value: Demo.Types.Quantity<m> = { Value = 1.0<m> }\n"
        let run source = check ["Types.clef", provider; "Main.clef", source]
        run main |> noErrors
        let invalid = main.Replace("1.0<m>", "1.0<s>")
        let diagnostic = run invalid |> errorAt (site "Main.clef" invalid 4 "1.0<s>")
        if diagnostic.Code <> "CCS8040" then failwithf "Annotated measure argument was lost: %A" diagnostic

    "type lookup chooses the nearest declaration across aliases and nominal types", fun () ->
        let provider = "module Lib\ntype Token = int\n"
        let main = "module Client\nopen Lib\ntype Token = { Value: bool }\nlet keep (x: Token) = x\n"
        let result = check ["Lib.clef", provider; "Main.clef", main]
        noErrors result
        match (bindingAt "Main.clef" 4 result).Type with
        | NativeType.TFun(NativeType.TApp(owner, []), _) when owner.Module = ["Client"] -> ()
        | ty -> failwithf "Imported alias displaced the local nominal declaration: %A" ty
        let result = check ["Lib.clef", "module Lib\ntype Token = { Value: int }\n";
                            "Main.clef", "module Client\nopen Lib\ntype Token = bool\nlet keep (x: Token) = x\n"]
        noErrors result
        match (bindingAt "Main.clef" 4 result).Type with
        | NativeType.TFun(domain, _) when formatType domain = "bool" -> ()
        | ty -> failwithf "Imported nominal declaration displaced the local alias: %A" ty

    "keyword-free mutual callables settle as one checked dependency group", fun () ->
        let result = check ["App.clef", mutualSource]
        noErrors result
        let even = declaration "even" result
        let odd = declaration "odd" result
        let reached = declaration "reached" result
        if even.Id = odd.Id then failwith "The mutual pair settled on one declaration node"
        if not (settlesAsCheckedGroup even && settlesAsCheckedGroup odd) then
            failwithf "The mutual pair did not settle as a checked group: %A / %A" even.Kind odd.Kind
        if settlesAsCheckedGroup reached then
            failwith "The reached caller was pulled into the callable group's settlement"
        referenceToNode odd (site "App.clef" mutualSource 7 "odd") result
        referenceToNode even (site "App.clef" mutualSource 13 "even") result
        referenceToNode even (site "App.clef" mutualSource 15 "even") result
        // Declaration provenance is kept per member, not per group.
        for name, node in [("even", even); ("odd", odd)] do
            match node.Metadata.TryFind "SourceBinding.NameRange" with
            | Some (MetadataValue.SourceRange range) ->
                if range.File <> "App.clef" || range.Start.Line <> (if name = "even" then 3 else 9) then
                    failwithf "%s lost its own declaration range: %A" name range
            | _ -> failwithf "%s lost its declaration provenance" name

    "a keyword-free self call settles with its own checked reference", fun () ->
        let self =
            "module SelfControl\n\nlet count (n : int) : int =\n    if n = 0 then\n        0\n    else\n        count (n - 1)\n\nlet reached () : int = count 3\n"
        let result = check ["App.clef", self]
        noErrors result
        let count = declaration "count" result
        if not (settlesAsCheckedGroup count) then
            failwithf "The self call did not settle as a checked group: %A" count.Kind
        referenceToNode count (site "App.clef" self 7 "count") result
        referenceToNode count (site "App.clef" self 9 "count") result

    "a formal named like a sibling binds its own checked symbol", fun () ->
        let shadow =
            "module ShadowingControl\n\nlet even (n : int) : bool =\n    if n = 0 then true else odd (n - 1)\n\nlet odd (n : int) : bool =\n    if n = 0 then false else even (n - 1)\n\nlet usesEven even (n : int) : bool = even n\n\nlet reached () : bool = usesEven (fun x -> x = 0) 3\n"
        let result = check ["App.clef", shadow]
        noErrors result
        let groupEven = declaration "even" result
        let groupOdd = declaration "odd" result
        let usesEven = declaration "usesEven" result
        match referencesAt (site "App.clef" shadow 9 "even n") result with
        | [target] ->
            if target = groupEven.Id then
                failwith "The formal named like a sibling bound the sibling declaration"
            match (nodeOf target result).Kind with
            | SemanticKind.PatternBinding "even" -> ()
            | kind -> failwithf "The shadowing formal settled as %A" kind
        | other -> failwithf "Expected one checked reference for the formal at line 9, got %A" other
        referenceToNode groupOdd (site "App.clef" shadow 4 "odd") result
        referenceToNode groupEven (site "App.clef" shadow 7 "even") result
        referenceToNode usesEven (site "App.clef" shadow 11 "usesEven") result
        if settlesAsCheckedGroup usesEven then failwith "A non-cycle declaration joined the callable group"

    "an acyclic forward call remains out of scope", fun () ->
        // Removing the reciprocal call leaves an ordinary unresolved forward use.
        let bypass = mutualSource.Replace("        even (n - 1)", "        n - 1 > 0")
        let failing = check ["App.clef", bypass]
        let diagnostic = unresolved (site "App.clef" bypass 7 "odd") failing
        if diagnostic.Code <> "CCS8009" then
            failwithf "Bypassing the group gave %A instead of CCS8009: %A" diagnostic.Code diagnostic
        if not (diagnostic.Message.Contains("'odd'", StringComparison.Ordinal)) then
            failwithf "Raw failure did not name the missing later member: %A" diagnostic.Message
        let restored = check ["App.clef", mutualSource]
        noErrors restored
        referenceToNode (declaration "odd" restored) (site "App.clef" mutualSource 7 "odd") restored

    "a genuinely absent name still yields the exact existing diagnostic", fun () ->
        let absent = mutualSource.Replace("        odd (n - 1)", "        oddNotDeclared (n - 1)")
        let diagnostic = unresolved (site "App.clef" absent 7 "oddNotDeclared") (check ["App.clef", absent])
        if diagnostic.Code <> "CCS8009" then failwithf "Absent name gave %A: %A" diagnostic.Code diagnostic
        if not (diagnostic.Message.Contains("oddNotDeclared", StringComparison.Ordinal)) then
            failwithf "Absent name diagnostic did not name the occurrence: %A" diagnostic.Message

    "a later SCC member sees its own intervening module declaration", fun () ->
        let result = check ["App.clef", interleavedSource]
        noErrors result
        let even = declaration "even" result
        let odd = declaration "odd" result
        if not (settlesAsCheckedGroup even && settlesAsCheckedGroup odd) then
            failwith "The mutually recursive pair did not settle as one group"
        referenceToNode odd (site "App.clef" interleavedSource 4 "odd") result
        referenceToNode even (site "App.clef" interleavedSource 9 "even") result
        referenceToNode (declaration "threshold" result) (site "App.clef" interleavedSource 9 "threshold") result

    "an earlier SCC member cannot see a later unrelated binding", fun () ->
        let source = interleavedSource.Replace("if n = 0 then true", "if n = threshold then true")
        let result = check ["App.clef", source]
        let diagnostic = unresolved (site "App.clef" source 4 "threshold") result
        if diagnostic.Code <> "CCS8009" || diagnostic.Message <> "The value or constructor 'threshold' is not defined." then
            failwithf "Expected the exact threshold refusal, got %A" diagnostic
        referenceToNode (declaration "threshold" result) (site "App.clef" source 9 "threshold") result

    "a caller between recursive members stays outside the component", fun () ->
        let source =
            interleavedSource.Replace("let odd (n: int): bool =", "let caller () : bool = even 4\n\nlet odd (n: int): bool =")
                .Replace("let reached () : bool = even 4", "let reached () : bool = caller ()")
        let result = check ["App.clef", source]
        noErrors result
        let caller = declaration "caller" result
        if settlesAsCheckedGroup caller then failwith "The SCC captured its one-way caller"
        referenceToNode (declaration "even" result) (site "App.clef" source 8 "even") result
        referenceToNode caller (site "App.clef" source 13 "caller") result

    "an intervening ordinary caller uses the settled polymorphic scheme", fun () ->
        let original =
            "module PolymorphicInterleave\n\nlet left x = right x\nlet asInt : int = left 1\nlet asBool : bool = left true\nlet right x = if true then x else left x\n"
        let combined =
            original.Replace("let asBool", "let threshold = 0\nlet asBool").Replace("if true then", "if threshold = 0 then")
        // Each annotated consumer must type-check at its own instantiation.
        // Generic declarations need not survive executable specialization.
        for source in [original; combined] do
            check ["App.clef", source] |> noErrors

    "implicit SCC bodies preserve an already visible imported name", fun () ->
        let provider = "module Demo.Lib\nlet step (n: int) : int = n - 1\n"
        let main =
            "module Demo.Main\nopen Demo.Lib\nlet step (n: int) : int = if n > 10 then step (n - 1) else back n\nlet back (n: int) : int = if n = 0 then 0 else step (n - 1)\n"
        let run source = check ["Lib.clef", provider; "Main.clef", source]
        let result = run main
        noErrors result
        let step = bindingAt "Main.clef" 3 result
        let back = bindingAt "Main.clef" 4 result
        if not (settlesAsCheckedGroup step && settlesAsCheckedGroup back) then
            failwith "The imported name displaced the mutual component"
        referenceTo (site "Main.clef" main 3 "step (n - 1)") "Lib.clef" 2 result
        referenceToNode back (site "Main.clef" main 3 "back n") result
        referenceToNode step (site "Main.clef" main 4 "step (n - 1)") result

        let qualified = main.Replace("else back n", "else if n > 0 then Demo.Main.back n else back n")
        let qualifiedResult = run qualified
        noErrors qualifiedResult
        referenceTo (site "Main.clef" qualified 3 "Demo.Main.back") "Main.clef" 4 qualifiedResult

    "literal patterns preserve the earlier declaration of each implicit member", fun () ->
        let provider = "module Demo.Lib\n[<Literal>]\nlet Limit = 1\n"
        let grouped =
            "module Demo.Main\nopen Demo.Lib\nlet even (n: int) : bool = if n = 0 then true else odd (n - 1)\n[<Literal>]\nlet Limit = 5\nlet odd (n: int) : bool =\n    match n with\n    | Limit -> false\n    | _ -> even (n - 1)\n"
        let control = grouped.Replace("else odd (n - 1)", "else false")
        for source, expectedGroup in [grouped, true; control, false] do
            let project = checkLibraryProject ["Lib.clef", provider; "Main.clef", source]
            let result = project.CheckResult
            let main =
                project.InputFiles |> List.map fst |> List.find (fun path -> Path.GetFileName path = "Main.clef")
            let odd = bindingAt main 6 result
            if settlesAsCheckedGroup odd <> expectedGroup then
                failwithf "Unexpected callable group membership for odd: %A" odd.Kind
            let actual =
                result.Graph.Nodes.Values |> Seq.choose (fun node ->
                    match node.Kind with
                    | SemanticKind.Application(callee, [_; rhs])
                        when node.Range.File = main && node.Range.Start.Line = 7 ->
                        match (nodeOf callee result).Kind, (nodeOf rhs result).Kind with
                        | SemanticKind.Intrinsic { Operation = "op_Equality" },
                          SemanticKind.Literal (NativeLiteral.Int (value, _)) -> Some value
                        | _ -> None
                    | _ -> None) |> Seq.toList
            if actual <> [5L] then
                failwithf "Expected local literal 5L at Main.clef:8, got %A" actual
            let referenceToWritten name occurrenceLine definitionLine =
                let _, line, column = site main source occurrenceLine name
                let expected = (bindingAt main definitionLine result).Id
                let actual =
                    result.Graph.Nodes.Values |> Seq.choose (fun node ->
                        match node.Kind with
                        | SemanticKind.VarRef(written, Some target)
                            when written = name && node.Range.File = main &&
                                 node.Range.Start.Line = line && node.Range.Start.Column = column -> Some target
                        | _ -> None) |> Seq.toList
                if actual <> [expected] then
                    failwithf "Expected written %s at line %d to bind %A, got %A" name line expected actual
            referenceToWritten "even" 9 3
            if expectedGroup then referenceToWritten "odd" 3 6

    "a qualified root binding precedes forward peer admission", fun () ->
        let provider = "module Main\nlet back (n: int) : int = 100\n"
        let grouped =
            "module Demo.Main\nlet step (n: int) : int = if n > 10 then Main.back n else back n\nlet back (n: int) : int = if n = 0 then 0 else step (n - 1)\n"
        let control = grouped.Replace("else back n", "else 0")
        for source, expectedGroup in [grouped, true; control, false] do
            let result = check ["Main.clef", provider; "App.clef", source]
            noErrors result
            let step = bindingAt "App.clef" 2 result
            if settlesAsCheckedGroup step <> expectedGroup then
                failwithf "Unexpected callable group membership for step: %A" step.Kind
            referenceTo (site "App.clef" source 2 "Main.back") "Main.clef" 2 result
            referenceToNode step (site "App.clef" source 3 "step") result
            if expectedGroup then
                referenceTo (site "App.clef" source 2 "else back" |> fun (file, line, column) -> file, line, column + 5)
                    "App.clef" 3 result

    "an ordinary library scheme cannot create a phantom callable component", fun () ->
        let source = "module IntrinsicScope\nlet first (n: int) : int = abs n\nlet abs (n: int) : int = first n\n"
        let result = check ["App.clef", source]
        noErrors result
        for name in ["first"; "abs"] do
            if settlesAsCheckedGroup (declaration name result) then
                failwithf "Ordinary abs lookup gave %s a phantom SCC" name
        let intrinsic =
            result.Graph.Nodes.Values |> Seq.exists (fun node ->
                node.Range.File = "App.clef" && node.Range.Start.Line = 2 &&
                match node.Kind with SemanticKind.Intrinsic { Operation = "abs" } -> true | _ -> false)
        if not intrinsic then failwith "The earlier abs call did not retain its ordinary library binding"
        referenceToNode (declaration "first" result) (site "App.clef" source 3 "first") result

    "module abbreviations cannot replace bare value parameters", fun () ->
        let provider = "module Lib\nlet item = 1\n"
        let main = "module Client\nmodule short = Lib\nlet keep (short: int) = short\nlet imported = short.item\n"
        let result = check ["Lib.clef", provider; "Main.clef", main]
        noErrors result
        match (bindingAt "Main.clef" 3 result).Type with
        | NativeType.TFun(domain, result) when formatType domain = "int" && formatType result = "int" -> ()
        | ty -> failwithf "Module alias displaced the parameter: %A" ty
        referenceTo (site "Main.clef" main 4 "short.item") "Lib.clef" 2 result
]

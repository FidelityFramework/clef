module Clef.Interactive.Program

[<EntryPoint>]
let main (argv: string[]) : int =
    Clef.Interactive.ReplCli.run argv

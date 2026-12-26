# Clef Compiler Service

This repository contains the compiler service and core library for [Clef](https://clef-lang.com/). The self-hosted compiler reads `.clef` source files in the order specified by a `.fidproj` manifest. Clef.Arena parses the source, and Clef.Compiler.Service checks types and publishes an immutable program hypergraph.

[Composer](https://forge.brdpt.dev/FidelityFramework/Composer) builds the `clef` executable. See its [bootstrap instructions](https://forge.brdpt.dev/FidelityFramework/Composer/src/branch/main/artifacts/README.md) if you do not have a compiler installed. Editors can start the [native language server](src/Clef.LSP/Clef.LSP.fidproj) with `clef lsp`.

## Specification & Proofs

- **Normative Specification:** [Clef language specification](https://clef-lang.com/spec/)
- **Mechanized Proofs:** `ClefSpec.Parsing.*`, `ClefSpec.Arena.ClefArenaPlan`, `ClefSpec.Phg.SaturationInvariants`, `ClefSpec.Semantics.AccessLattice`
- **Agent Rules:** [`AGENTS.md`](AGENTS.md) · **Contributor Tooling:** [`CONTRIBUTING.md`](CONTRIBUTING.md) · **Attributions:** [`attributions.md`](attributions.md)

## Check the project

```sh
clef compile src/Clef.Arena/Clef.Arena.fidproj --check-only
clef compile src/Clef.Compiler.Service/Clef.Compiler.Service.fidproj --check-only
```

The project checks are separate from the extraction drift gate and compiler scorecard. See [AGENTS.md](AGENTS.md) for the required gates. Running them requires a compatible specification checkout with the referenced verification runners.

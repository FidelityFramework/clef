# Clef Compiler Services (clef)

Compact UTF-8 indexed arena parser (Clef.Arena) and native semantic elaboration, saturation, and checking core (Clef.Compiler.Service) producing published Fidelity.PSG revisions.

## Specification & Proofs

- **Normative Specification:** [`../clef-lang-spec/spec/Catalog.json`](../clef-lang-spec/spec/Catalog.json) (68 chapters)
- **Mechanized Proofs:** `ClefSpec.Parsing.*`, `ClefSpec.Arena.ClefArenaPlan`, `ClefSpec.Phg.SaturationInvariants`, `ClefSpec.Semantics.AccessLattice`
- **Agent Rules:** [`AGENTS.md`](AGENTS.md) · **Contributor Tooling:** [`CONTRIBUTING.md`](CONTRIBUTING.md) · **Attributions:** [`attributions.md`](attributions.md)

## Build & Verify

```powershell
dotnet build src/Compiler/Clef.Compiler.Service.fsproj
& ..\clef-lang-spec\build.ps1 runners run --name extraction-drift-gate
& ..\clef-lang-spec\build.ps1 runners run --name clef-arena-diff-fuzzer
```
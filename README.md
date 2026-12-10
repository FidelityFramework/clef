# Clef Compiler Services (clef)

Compact UTF-8 indexed arena parser (Clef.Arena) and native semantic elaboration, saturation, and checking core (Clef.Compiler.Service) producing published Fidelity.PHG revisions.

## Specification & Proofs

- **Normative Specification:** [`../clef-lang-spec/spec/Catalog.json`](../clef-lang-spec/spec/Catalog.json) (68 chapters)
- **Mechanized Proofs:** `ClefSpec.Parsing.*`, `ClefSpec.Arena.ClefArenaPlan`, `ClefSpec.Phg.SaturationInvariants`, `ClefSpec.Semantics.AccessLattice`
- **Agent Rules:** [`AGENTS.md`](AGENTS.md) · **Contributor Tooling:** [`CONTRIBUTING.md`](CONTRIBUTING.md) · **Attributions:** [`attributions.md`](attributions.md)

## Build & Verify

```powershell
clef compile src/Clef.Arena/Clef.Arena.fidproj --check-only
clef compile src/Clef.Compiler.Service/Clef.Compiler.Service.fidproj --check-only
& ..\clef-lang-spec\build.ps1 runners run --name extraction-drift-gate
& ..\clef-lang-spec\build.ps1 runners run --name clef-t2-t3-t4-r2g-scorecard
```
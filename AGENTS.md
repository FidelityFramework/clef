# clef — Agent Rules Redirect

All normative architecture rules, language specifications, and mechanized Rocq proofs are governed centrally by:

- **Workspace Agent Rules:** [`../AGENTS.md`](../AGENTS.md)
- **Primary Specification:** [`../clef-lang-spec/spec/program-hypergraph.md`](../clef-lang-spec/spec/program-hypergraph.md)
- **Backing ClefSpec Proofs:** `ClefSpec.Arena.ClefArenaPlan, ClefSpec.Phg.SaturationInvariants, ClefSpec.Semantics.AccessLattice`
- **Central Verification & Fuzzing:** `& C:\wk\ClefWorkspace\clef-lang-spec\build.ps1 ci` and `build.ps1 runners run`

> Zone A pure core vs Zone B host shell; `GeneratedPlan.fs` is verified by `extraction-drift-gate`.
> Do **not** add competing architectural specs here or invoke ocq/coqc/coqdep/ocqchk directly; transpose proofs into clef-lang-spec per the clef-spec-proofs skill.
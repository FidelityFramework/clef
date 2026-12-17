# clef — Agent Rules, Anti-Drift Contract & Specification Authority

- **Repository Role:** Pure-Clef Compiler Service (CCS) and standard prelude (`.fidproj` projects under `src/`): `Clef.Arena` (`Utf8Lexer.clef`, `ClefParser.clef`), `Clef.Core` (prelude), `Clef.Compiler.Service` (`Frontend/`, `Baker/`, `Diagnostics/`, `Verification/Contracts/`, `Verification/ProofKernel/`), `Clef.Interactive` (`clefx`), and `Clef.LSP` (`clef-lsp`), plus `tests/` (157 `.clef` R2G/Red-Team test files).
- **Governing Spec Chapters (under `$SpecRoot`):** `spec/01-program-structure.md` through `spec/09-representation.md`, `spec/diagnostics-catalog.md`, `spine/NNNN-*.md`, and `spine/FORMAT.md` §9 (`@spec-*` traceability).
- **Embedded Skill:** `.agents/skills/clef-proofkernel-dev/SKILL.md` — **mandatory read** before designing, editing, hardening, or red-teaming compiler or ProofKernel passes (enforces all 9 Cardinal Sins, proof-first contracts, vectorized SoA, and Red-to-Green + Red-Team loops).
- **Repo-Specific Invariants:**
  - Every new language construct integrates end-to-end across `Clef.Arena`, `Frontend/TypeChecker`, `Baker`, `Verification/Contracts`, `ProofKernel`, `Clef.Core`, and downstream `Alex`/`Composer` lowering.
  - Attach `require`/`ensure`/`invariant`/`decreases` directly to runtime functions; maintain `sat: 0` on `--check-only --analysis --no-cache`; never paper over ProofKernel normalization bugs with magic formatting workarounds (Cardinal Sin #9).
  - Keep `theories/ClefArenaPlan.v` mirrored byte-identically with `$SpecRoot/theories/Arena/ClefArenaPlan.v` (enforced by `extraction-drift-gate`).
  - Annotate implementing functions and `tests/**/*.clef` with verified `/// @spec-rule:`, `/// @spec-diag:`, and `/// @spec-test:` `@NNNN` pins.
- **Mandatory Verification:**
  - Fast iteration: `clef compile C:\wk\ClefWorkspace\Composer\src\Composer.fidproj --check-only --analysis --no-cache` (`check: OK`, `0 violated`, `sat: 0`)
  - 3-stage fixed point: `& C:\wk\ClefWorkspace\Composer\build.ps1 -VerifyFixedPoint -Install`
  - Gates: `& "$SpecRoot\build.ps1" ci`, `& "$SpecRoot\build.ps1" runners run --name extraction-drift-gate`, `dotnet fsi --nologo --exec "$SpecRoot\scripts\trace-impl.fsx" -- --require-pins`, and affected runners (`clef-t2-t3-t4-r2g-scorecard`, `clef-stage6-adversarial`, `clef-kernel-hardening`, `clef-rocq-clef-duel`, `clef-core-parity`, `composer-selfhost-fixedpoint`).

## Critical Workspace Rules (Self-Contained)

1. **Anti-Drift & STOP-BEFORE-EDIT:** `$SpecRoot` (`clef-lang-spec`) is the sole normative authority. Read governing `spec/*.md` & `spine/NNNN-*.md` BEFORE editing. If any request contradicts a normative `SHALL`/`SHALL NOT` rule, Rocq theorem, or CI/drift gate, **STOP with ZERO edits**, cite the exact rule/gate, and require explicit human spec approval.
2. **Worktree-Resilient `$SpecRoot` Discovery:** Resolve in order: (1) `../clef-lang-spec` (if `spec/Catalog.json` exists), (2) git common-dir sibling (`$common = git -c safe.directory='*' rev-parse --path-format=absolute --git-common-dir`; `Join-Path (Split-Path (Split-Path $common -Parent) -Parent) 'clef-lang-spec'`), (3) `$env:CLEF_SPEC_ROOT`, (4) `C:\wk\ClefWorkspace\clef-lang-spec`.
3. **Proof-First, Zero Weakening & Opt-In Rocq:** Never weaken ProofKernel, contracts, tests, or CI gates to keep code passing. Primary proof layer is inline Clef contracts; new post-hoc Rocq `.v` authoring is opt-in only. Never invoke `rocq`, `coqc`, `coqdep`, or `rocqchk` directly — route 100% through `& "$SpecRoot\build.ps1"`.
4. **Hard Invariants:** Native RFC 0008 syntax (`type ... : struct`, `let literal`, `byref`/`inref`/`outref`/`ReadOnlyView`, no retired attributes `CCS0040`, no literal tab whitespace `CLEF2009`); no `AccessLattice` widening (`CCS8022`) or local ref-return escape (`CCS8023` / `CLEF7003`); no `.fbnd` format; PHG immutability & soft-delete `Reachable` bitset (`PHG001`–`PHG003`); no native exceptions (`try..with`/`try..finally`, `CCS8300`); no raw pointer math (`Ptr<T>`, `nativeptr`, `voidptr`, `nativeint`) or retired artifacts (`FSharp.Core`, `FSharpSymbol`, `SynExpr`, `Fidelity.PSG`, `FarscapeV2`, `Thuja`, `.serena`, `Firefly`, `Alloy`, `XParsec`).
5. **Keep `AGENTS.md` and `CLAUDE.md` byte-identical** (enforced by `extraction-drift-gate` `fileParity`).

# Lean 4 Low-RAM Agent & GMP-Bitset Kernel Reflection Starter Kit

[![Verify Lean 4 Proofs](https://github.com/Harry-Tech-Guide/lean4-lowram-kernel-kit/actions/workflows/verify.yml/badge.svg)](https://github.com/Harry-Tech-Guide/lean4-lowram-kernel-kit/actions/workflows/verify.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.35.0-blue)](https://github.com/leanprover/lean4)
[![Dependencies](https://img.shields.io/badge/dependencies-zero_(prelude_only)-brightgreen)](#repository-architecture)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A standalone, **zero-Mathlib (`prelude`-only) Lean 4 (`v4.35.0`) starter template** for running large proof-by-reflection and AI-assisted formalization projects on **16 GB consumer laptops** with **dual-kernel (`lean` + `nanoda` / `lake comparator`) verification**.

Extracted from the engineering harness behind **[`PALOMAR-2026-11-20-000011 v2`](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000011&version=2)** ([DOI: `10.5281/zenodo.25704050`](https://doi.org/10.5281/zenodo.25704050))—a 163,584-line zero-dependency Lean 4 proof of both the Combinatorial and Topological $\mathbb{R}^2$ Four Color Theorem that discharged all 633 Robertson–Sanders–Seymour–Thomas (RSST) configurations inside Lean's kernel without `native_decide`, peaking at **1.13 GiB RSS** during export on a 16 GB Windows laptop and **8.82 GiB RSS** across combined Lean + Rust `nanoda` replay.

---

## What Is Included

1. **Consumer-RAM & CPU Throttled Build Runners (`lakefile.lean`, `scripts/build_safe.{ps1,sh}`)**
   Caps per-worker Lean memory to 4 GB and 1 thread (`-M 4096 -j 1`) and builds targets sequentially at `BelowNormal` / `nice 10` priority pinned to 2 logical cores (`0x03` / `taskset -c 0,1`), keeping 6 of 8 cores and $>7\text{ GB}$ RAM free for your OS and `lean-lsp` server.
2. **Zero-`native_decide` CPS GMP-Bitset Reflection Primitives (`KernelKit/StrictCPS.lean`, `KernelKit/KernelRfl.lean`)**
   Reusable `@Nat.rec`, `@StrictBox.rec`, `@Prod.rec`, and `@Bool.rec` continuation-passing macros (`letStrictNat`, `letStrictBox`, `selectNatLit`) that force multi-limb GMP `Nat` bitsets to concrete `NatVal` literals in Lean's C++ kernel while collapsing by `rfl` on symbolic variables in soundness proofs.
3. **Complete End-to-End 576-Bit Worked Example (`Spec.lean`, `KernelKit/BitsetGrid.lean`, `KernelKit/BitsetSoundness.lean`, `Solution.lean`, `SanityChecks.lean`)**
   Compiles a pure relational 2D labyrinth reachability specification (`24 × 24 = 576` cells, nine 64-bit limbs—9× wider than `UInt64`) into parallel GMP shift-and-mask passes, splits a 160-round flood-fill across four 40-round hex-checkpointed `by kernel_rfl` lemmas, and proves the full bidirectional fixed-point characterization (`Spec.Reachable ↔ Nat.testBit = true`) using only `[propext, Quot.sound]`.
4. **Adversarial-Resistant Zero-Import Trust Boundary (`Challenge.lean`, `comparator.json`, `scripts/verify_fast.{ps1,sh}`)**
   Ready for [`lean4export`](https://github.com/leanprover/lean4export), [`lake comparator`](https://github.com/leanprover/comparator), and the [Palomar Registry](https://palomar-registry.org): verifies zero `sorry` / `axiom` / `native_decide` / `ofReduceBool`, byte-for-byte `Spec` parity against a zero-import `Challenge.lean`, and clean transitive `#print axioms`.
5. **Turnkey `lean-lsp` MCP Agent Rules & Skill (`.agents/rules/AGENTS.md`, `.agents/skills/lean-mcp-proving/SKILL.md`)**
   Drop-in guardrails for [Google Antigravity](https://idx.dev) and MCP-capable coding agents (also directly usable as `CLAUDE.md` / `.cursorrules`).

---

## Quick Start

### Prerequisites
- [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`; zero external packages or Mathlib cache download required).

### Build & Run the Full Audit (`< 5 seconds`)

**Windows (PowerShell):**
```powershell
powershell -ExecutionPolicy Bypass -File scripts/verify_fast.ps1
```

**Linux / macOS / WSL2:**
```bash
bash scripts/verify_fast.sh
```

`verify_fast` runs four checks in sequence:
1. Scans all proof `.lean` files (after stripping comments) for `sorry`, `axiom`, `native_decide`, `bv_decide`, `ofReduceBool`, and `trustCompiler`.
2. Verifies that `Challenge.lean` has **zero imports** and that its `namespace Spec ... end Spec` block is byte-for-byte identical to `Spec.lean`.
3. Builds `Spec`, `Challenge`, `KernelKit`, `Solution`, and `SanityChecks` sequentially under CPU/RAM throttling.
4. Runs `lake env lean scripts/AxiomCheck.lean` and confirms all exported theorems depend only on `[propext, Quot.sound]` (within `{propext, Classical.choice, Quot.sound}`).

---

## Repository Architecture

```text
lean4-lowram-kernel-kit/
├── Challenge.lean                 # Zero-import (77-line) problem specification & target theorems
├── Spec.lean                      # Shared relational specification (zero mention of bitsets)
├── Solution.lean                  # 4x40-round 576-bit hex checkpoints + target theorem proofs
├── SanityChecks.lean              # Diagonal, row-wrap, and punctured-wall sharpness tests
├── KernelKit.lean                 # Umbrella import for reusable reflection primitives
├── KernelKit/
│   ├── KernelRfl.lean             # Zero-`import Lean` `kernel_rfl` marker tactic
│   ├── StrictCPS.lean             # `StrictBox`, `letStrictNat`, `selectNatLit` & `rfl` lemmas
│   ├── BitsetGrid.lean            # Tail-recursive mask compiler, 4-neighbor GMP step & chunks
│   └── BitsetSoundness.lean       # Full zero-Mathlib `Reachable <-> testBit` characterization
├── comparator.json                # Ready for `lake comparator` + Rust `nanoda` dual-kernel replay
├── lakefile.lean                  # `-M 4096 -j 1` memory/thread cap
├── scripts/
│   ├── build_safe.ps1 / .sh       # Sequential 2-core low-priority target builder
│   ├── verify_fast.ps1 / .sh      # 4-stage source, parity, build & axiom audit
│   └── AxiomCheck.lean            # Transitive `#print axioms` harness
├── .github/workflows/verify.yml   # Zero-dependency GitHub Actions proof & axiom CI
└── .agents/
    ├── rules/AGENTS.md            # Always-on MCP-first & low-RAM rules
    └── skills/lean-mcp-proving/   # Interactive 4-step `lean-lsp` proving workflow
```

---

## The 5 Battle-Tested Engineering Patterns

### 1. Consumer-RAM & OS-Responsiveness Throttling (`16 GB` Safe)
Running `lake build` on an umbrella module with dozens of heavy kernel-reflection leaves spawns 8+ parallel `lean` processes, easily exceeding 16 GB RAM and locking up the OS UI.
- `lakefile.lean` sets `weakLeanArgs := #["-M", "4096", "-j", "1"]`.
- `scripts/build_safe.ps1` (and `.sh`) builds heavy targets **one by one** at `BelowNormal` (`nice 10`) priority with 2-core processor affinity (`0x03` / `taskset -c 0,1`), leaving 6/8 cores and $>7\text{ GB}$ RAM free for interactive editing and `lean-lsp`.

### 2. Zero-`native_decide` `@Nat.rec` CPS GMP-Bitset Evaluation
`native_decide` injects `Lean.ofReduceBool` / `Lean.trustCompiler`, expanding the trusted computing base to the Lean compiler and C toolchain and breaking external kernel checkers (`nanoda`). Instead, Lean 4's C++ kernel natively accelerates arbitrary-precision GMP `mpz` operations (`Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.mul`, `Nat.div`, `Nat.beq`) during `rfl`—**provided** arguments are reduced to concrete `Expr::Lit(NatVal)` values rather than lazy symbolic thunks:

```lean
scoped macro "letStrictNat" n:term:arg k:term:arg : term =>
  `(@Nat.rec (fun _ => _) default (fun val _ih => $k val) (Nat.succ $n))
```

Three subtle properties make `letStrictNat` work at scale:
- **Forced GMP WHNF on closed terms**: In `type_checker::reduce_rec`, `reduce_nat` evaluates `Nat.succ n` to `NatVal(v + 1)` and passes concrete `NatVal(v)` into `k`, preventing lazy DAG blowup.
- **Linear macro syntax**: Using `default` in the dead `zero` branch means `$k` appears **syntactically once**, avoiding $O(2^d)$ elaboration blowup in deeply nested CPS pipelines.
- **`rfl`-transparent on symbolic variables**: For symbolic `n : Nat` in soundness proofs, `@Nat.rec` iota-reduces `Nat.succ n` in one step to `k n`, so `(letStrictNat n fun v => f v) = f n` holds by **`rfl`** (`letStrictNat_eq`).
- **`noncomputable section`**: Raw recursors (`@Bool.rec`, `@Nat.rec`, `@StrictBox.rec`) are rejected by Lean's C/LLVM IR code generator; wrapping kernel-only evaluators in `noncomputable section` both unlocks raw `@Bool.rec` and eliminates wasted IR codegen time.

### 3. Tail-Recursive `@Nat.rec` Accumulators ($O(1)$ Kernel Stack Depth)
A non-tail-recursive `@Nat.rec` loop over $n = 576$ bits nests 576 C++ `whnf` frames and hits Lean's `maxRecDepth = 512` limit. Writing mask builders and multi-round runners as accumulator functions `@Nat.rec (fun _ => Nat → Nat)` with `letStrictNat` reduces every intermediate state *before* tail-calling `ih nextAcc`, keeping C++ stack depth at $O(1)$ even for 20,000-bit masks.

### 4. Theorem-Boundary Hex Checkpointing (`m_whnf_core_cache` Flushing)
Lean's C++ kernel caches every intermediate WHNF expression inside `m_whnf_core_cache` for the lifetime of a single top-level declaration check, freeing that hash table **only between declarations**. Splitting a long fixed-point computation into $K$-round top-level lemmas:

```lean
theorem chunk1_cert : checkChunk Spec.serpentine24 40 m0 m1 = true := by kernel_rfl
theorem chunk2_cert : checkChunk Spec.serpentine24 40 m1 m2 = true := by kernel_rfl
theorem chunk3_cert : checkChunk Spec.serpentine24 40 m2 m3 = true := by kernel_rfl
theorem chunk4_cert : checkChunk Spec.serpentine24 40 m3 m4 = true := by kernel_rfl
```

and chaining them via `stepGridRounds_chain4` flushes `m_whnf_core_cache` at every theorem boundary, turning unbounded memory growth into a flat plateau.

### 5. Cross-Kernel (`nanoda`) Symbolic-vs-Literal Bitwise Safety
When type-checking a theorem body containing a symbolic boolean `b` (before `b` is instantiated), an expression like:

```lean
-- ANTI-PATTERN: causes >30 GiB OOM in external kernels (nanoda)!
Nat.lor huge20000BitLiteral (selectBool b deltaLiteral 0)
```

pauses immediately in Lean 4's C++ kernel (whose `reduce_nat` fast-path checks whether both operands are concrete `NatVal` literals first), **but** causes external kernels without that fast-path guard (such as Rust `nanoda`) to unfold the prelude definition of `Nat.lor` (`Nat.bitwise` / `WellFounded.fix`) bit-by-bit across 20,000+ bits! Always push `@Bool.rec` **outside** precomputed concrete literals using `selectNatLit b litWhenTrue litWhenFalse`.

---

## Adapting This Template to Your Own Theorem

1. **Write your pure mathematical specification in `Spec.lean`** (with zero mention of bitsets) and copy the `namespace Spec ... end Spec` block + target theorem stubs (`:= sorry`) into zero-import `Challenge.lean`.
2. **Update `theorem_names` in `comparator.json`** to list your target theorem identifiers.
3. **Build your CPS GMP evaluator in `KernelKit/`** inside `noncomputable section` using `letStrictNat`, `StrictBox`, `selectNatLit`, and tail-recursive `@Nat.rec` loops.
4. **Prove bit-exact refinement in `KernelKit/`** using `letStrictNat_eq` (`rfl`) + `Nat.testBit` lemmas, and place your checkpointed `by kernel_rfl` certificates in `Solution.lean`.
5. **Add non-vacuity and boundary-sharpness tests in `SanityChecks.lean`**, update `<owner>/<repo>` in the CI badge URL at the top of `README.md`, and run `scripts/verify_fast.ps1` (or `scripts/verify_fast.sh`).

---

## Citation & License

Licensed under **Apache-2.0** (`Copyright 2026 Harry Wang`). See [`CITATION.cff`](CITATION.cff) for software citation metadata and links to the companion Four Color Theorem formalization (`PALOMAR-2026-11-20-000011`, Zenodo DOI [`10.5281/zenodo.25704050`](https://doi.org/10.5281/zenodo.25704050)).

# Lean 4 Low-RAM Formalization & MCP Proving Rules

Follow these rules for all interactive theorem-proving and kernel-reflection work in this repository.

## 1. MCP-First Interactive Proving (`lean-lsp`)

- **Always use the `lean-lsp` MCP server** for inspecting proof states, checking diagnostics, and testing candidate tactics before running CLI builds:
  - `lean_goal`: Query the exact proof state (`⊢` goal and local hypotheses) at `(file_path, line, column)`.
  - `lean_diagnostic_messages`: Retrieve live compiler errors, warnings, and unsolved goals for a modified `.lean` file in under a second.
  - `lean_multi_attempt`: Test an array of candidate tactic snippets at a proof point in a single call without modifying the file on disk.
  - `lean_hover_info`: Inspect the type signature and documentation of any definition or lemma at `(file_path, line, column)`.
  - `lean_local_search` / `lean_run_code`: Search declarations across the repository or verify `Init` lemma signatures quickly.
- **Do NOT spawn cold `lake env lean` or `lake build` processes** merely to inspect proof goals or iterate on broken tactics.

## 2. Consumer-RAM & CPU Throttling (`-M 4096 -j 1` + `build_safe`)

- `lakefile.lean` enforces `weakLeanArgs := #["-M", "4096", "-j", "1"]` (4 GB max RAM per `lean` process, 1 internal thread per process).
- **Never run unthrottled parallel `lake build` across dozens of heavy reflection batches** on 16 GB machines (which spawns 8 parallel `lean` workers and exhausts system RAM).
- **Always build sequentially via `scripts/build_safe.ps1` (Windows) or `scripts/build_safe.sh` (Linux/macOS/WSL2)**, which runs one target at a time at `BelowNormal` / `nice 10` priority pinned to 2 logical cores:
  ```powershell
  powershell -ExecutionPolicy Bypass -File scripts/build_safe.ps1 Spec Challenge KernelKit Solution SanityChecks
  ```
  ```bash
  bash scripts/build_safe.sh Spec Challenge KernelKit Solution SanityChecks
  ```
- **Never run concurrent `lake build` commands** (overlapping builds corrupt `.lake/build`).
- **Bound per-theorem `kernel_rfl` work via hex checkpoints** (`checkChunk` lemmas) so Lean's C++ kernel clears `m_whnf_core_cache` after every theorem boundary and avoids `maxRecDepth = 512` stack overflows.
- Run the end-to-end audit (forbidden-token scan, `Spec`/`Challenge` parity check, throttled build, and `#print axioms` check) via:
  ```powershell
  powershell -ExecutionPolicy Bypass -File scripts/verify_fast.ps1
  ```

## 3. Dual-Kernel (`nanoda`) & Reflection Guardrails

- **Zero `native_decide` / `bv_decide`**: Never rely on `Lean.ofReduceBool` or `Lean.trustCompiler`; discharge computational certificates via `by kernel_rfl` (`rfl`).
- **Strict CPS & Tail-Recursive `@Nat.rec`**: Wrap multi-limb GMP `Nat` transitions in `letStrictNat` inside `noncomputable section`, and write loops as tail-recursive `@Nat.rec (fun _ => Nat → Nat)` accumulators ($O(1)$ C++ `whnf` stack depth).
- **`nanoda` Symbolic-vs-Literal Bitwise Rule**: Never write `Nat.lor bigLiteral (selectBool c deltaLiteral 0)` where `c` can remain symbolic during type-checking; always push `@Bool.rec` outside concrete literals via `selectNatLit c litTrue litFalse`.

## 4. Mathematical & Trust-Boundary Integrity

- **Zero `sorry`** outside the intentional problem declaration in `Challenge.lean`.
- **Zero Unapproved Axioms**: Transitive axioms of exported theorems must lie strictly within `[propext, Classical.choice, Quot.sound]`.
- **Zero-Import `Challenge.lean` Parity**: Keep `Challenge.lean` completely zero-import (`prelude` only) with `namespace Spec ... end Spec` byte-for-byte identical to `Spec.lean`.

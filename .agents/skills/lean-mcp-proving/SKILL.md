---
name: lean-mcp-proving
description: Interactive Lean 4 theorem-proving and low-RAM GMP-bitset kernel reflection workflow using the lean-lsp MCP server and throttled verification scripts. Use whenever proving lemmas, debugging Lean diagnostics, or verifying reflection certificates.
---

# Lean 4 MCP & Low-RAM Kernel Reflection Workflow

## 1. Interactive 4-Step Tactic Loop (`lean-lsp`)

1. **Inspect Goal & Context**: Call `lean_goal` at `(file_path, line, column)` to inspect hypotheses and `⊢` target, and `lean_hover_info` / `lean_run_code` to confirm exact `Init` lemma signatures before writing tactics.
2. **Batch Candidate Tactics**: Use `lean_multi_attempt` with 2–5 candidate tactic snippets to test `rw`, `omega`, `cases`, or `exact` without touching disk.
3. **Edit & Live-Check**: Apply the winning proof via `edit_file` and immediately call `lean_diagnostic_messages` on the file (`< 1s` feedback via the persistent LSP server).
4. **Never Loop Cold CLI Processes**: Do not run `lake build` or `lake env lean` in a trial-and-error tactic loop.

## 2. Writing Low-RAM, Dual-Kernel (`nanoda`-Safe) `kernel_rfl` Certificates

- Place raw `@Nat.rec` / `@Bool.rec` / `@StrictBox.rec` evaluators inside `noncomputable section` so Lean skips unnecessary C/LLVM IR code generation while allowing raw recursor reduction in the C++ kernel.
- Force intermediate GMP `Nat` bitsets to concrete `Expr::Lit(NatVal)` literals at every step using `letStrictNat`.
- Keep all `@Nat.rec` loops **tail-recursive** (`@Nat.rec (fun _ => Nat → Nat)`), maintaining $O(1)$ C++ kernel recursion depth regardless of bit width.
- Split long fixed-point computations into $K$-round top-level `checkChunk ... = true := by kernel_rfl` theorems chained by transitivity (`stepGridRounds_add`), flushing `m_whnf_core_cache` at every theorem boundary.
- Use `selectNatLit c litTrue litFalse` instead of mixing multi-kilobit literals and symbolic terms inside `Nat.lor` / `Nat.land` / `Nat.xor`.

## 3. Throttled Build & Final Audit

When `lean_diagnostic_messages` reports zero errors across edited files, run the throttled end-to-end verifier:

- **Windows (PowerShell)**:
  ```powershell
  powershell -ExecutionPolicy Bypass -File scripts/verify_fast.ps1
  ```
- **Linux / macOS / WSL2**:
  ```bash
  bash scripts/verify_fast.sh
  ```

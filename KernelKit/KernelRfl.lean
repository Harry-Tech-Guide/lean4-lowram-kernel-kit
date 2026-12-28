module

@[expose] public section

/-!
# `kernel_rfl` Marker Tactic

Zero-`import Lean` macro alias for `rfl`. Marks certificate theorems that are discharged
purely by Lean's C++ kernel definitional equality (`is_def_eq`) — never via `native_decide`
(`Lean.ofReduceBool` / `Lean.trustCompiler`) — so every step replays cleanly in external
verifiers such as `nanoda`.
-/

macro "kernel_rfl" : tactic => `(tactic| rfl)

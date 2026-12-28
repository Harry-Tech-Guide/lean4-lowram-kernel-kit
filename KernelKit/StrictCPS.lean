module

@[expose] public section

/-!
# Strict Continuation-Passing WHNF Primitives (`KernelKit.StrictCPS`)

Lean 4's C++ kernel uses lazy call-by-need reduction (`whnf`), which can build massive
unreduced expression DAGs during multi-round arithmetic reflection. However,
`type_checker::reduce_rec` evaluates the major premise of an inductive recursor (`@Nat.rec`,
`@Bool.rec`, `@Prod.rec`, or a single-field `@StrictBox.rec`) to WHNF *before* beta-reducing
the minor branch.

This module provides reusable CPS macros that:
1. Force multi-limb GMP `Nat` bitsets to concrete `Expr::Lit(NatVal)` values at every step.
2. Keep the continuation `$k` syntactically linear (appearing **once** in macro output via
   `default` in the dead `zero` branch of `@Nat.rec`), avoiding $O(2^d)$ elaboration blowup.
3. Collapse to identity (`rfl`!) on symbolic variables, keeping soundness proofs effortless.
4. Provide `selectNatLit` to avoid mixed symbolic-and-big-literal `Nat.lor` terms that cause
   external kernels (`nanoda`) to unfold `WellFounded.fix` bit-by-bit.
-/

namespace KernelKit

/-! **Why `noncomputable section`?** Raw recursors (`@Bool.rec`, `@Nat.rec`, `@StrictBox.rec`)
    are evaluated directly inside Lean's C++ type-checking kernel (`reduce_rec`) during `rfl`,
    never via compiled C/LLVM IR (`native_decide`). Marking kernel-reflection evaluators
    `noncomputable` both unlocks raw `@Bool.rec` and skips unnecessary IR codegen overhead. -/
noncomputable section

/-- Single-constructor box used to force any non-`Nat` record or tuple to WHNF in isolation
    via `@StrictBox.rec` (`letStrictBox`), with the continuation appearing only once. -/
structure StrictBox (α : Type) where
  val : α

instance {α : Type} [Inhabited α] : Inhabited (StrictBox α) where
  default := StrictBox.mk default

/-- Forces Lean 4's C++ kernel (`reduce_rec` + `reduce_nat`) to evaluate `n` to a concrete
    GMP `NatVal` literal `val` before entering `k val`.
    On symbolic `n`, iota-reduction of `@Nat.rec` on `Nat.succ n` reduces to `k n` by `rfl`. -/
scoped macro "letStrictNat" n:term:arg k:term:arg : term =>
  `(@Nat.rec (fun _ => _) default (fun val _ih => $k val) (Nat.succ $n))

/-- Forces Lean 4's kernel (`reduce_rec`) to evaluate `b : StrictBox α` to `StrictBox.mk val`
    in WHNF before beta-reducing `k val`. -/
scoped macro "letStrictBox" b:term:arg k:term:arg : term =>
  `(@StrictBox.rec _ (fun _ => _) (fun val => $k val) $b)

/-- Forces Lean 4's kernel (`reduce_rec`) to evaluate `p : α × β` to `(a, b)` in WHNF
    before beta-reducing `k a b`. -/
scoped macro "letStrictPair" p:term:arg k:term:arg : term =>
  `(@Prod.rec _ _ (fun _ => _) (fun a b => $k a b) $p)

/-- Branch on `c : Bool` via `@Bool.rec` (`onTrue` first, `onFalse` second). -/
scoped macro "selectBool" c:term:arg onTrue:term:arg onFalse:term:arg : term =>
  `(@Bool.rec (fun _ => _) $onFalse $onTrue $c)

/-- Short-circuiting `a && b` via `@Bool.rec` where `b` appears syntactically once. -/
scoped macro "andLazy" a:term:arg b:term:arg : term =>
  `(@Bool.rec (fun _ => Bool) false $b $a)

/-- Short-circuiting `a || b` via `@Bool.rec` where `b` appears syntactically once. -/
scoped macro "orLazy" a:term:arg b:term:arg : term =>
  `(@Bool.rec (fun _ => Bool) $b true $a)

/-- Kernel-friendly boolean inequality `!(Nat.beq a b)` via `@Bool.rec`. -/
scoped macro "natBne" a:term:arg b:term:arg : term =>
  `(@Bool.rec (fun _ => Bool) true false (Nat.beq $a $b))

/-- Force `x : Nat` to WHNF via `@Bool.rec` without allocating a `Nat.succ` closure. -/
def seqNat {α : Type} (x : Nat) (res : α) : α :=
  @Bool.rec (fun _ => α) res res (Nat.beq x 0)

/-- Cross-kernel (`nanoda`-safe) literal selector: push `@Bool.rec` *outside* precomputed
    concrete `Nat` literals (`selectNatLit c litTrue litFalse`) rather than writing
    `Nat.lor bigBaseLit (selectBool c deltaLit 0)` when `c` can be symbolic during proof
    checking. In external kernels without Lean's C++ fast-path pause, `Nat.lor` on a huge
    concrete literal and a neutral symbolic argument unfolds `Nat.bitwise` (`WellFounded.fix`)
    bit-by-bit across thousands of bits. -/
def selectNatLit (c : Bool) (onTrueLit onFalseLit : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) onFalseLit onTrueLit c

/-! ### Transparency Lemmas for Soundness Proofs -/

@[simp] theorem letStrictNat_eq {α : Type} [Inhabited α] (n : Nat) (f : Nat → α) :
    (letStrictNat n fun val => f val) = f n := rfl

@[simp] theorem letStrictBox_eq {α β : Type} (x : α) (f : α → β) :
    (letStrictBox (StrictBox.mk x) fun val => f val) = f x := rfl

@[simp] theorem letStrictPair_eq {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    (letStrictPair (a, b) fun x y => f x y) = f a b := rfl

@[simp] theorem seqNat_eq {α : Type} (x : Nat) (res : α) :
    seqNat x res = res := by
  unfold seqNat
  cases Nat.beq x 0 <;> rfl

@[simp] theorem selectNatLit_true (t e : Nat) : selectNatLit true t e = t := rfl
@[simp] theorem selectNatLit_false (t e : Nat) : selectNatLit false t e = e := rfl

@[simp] theorem andLazy_eq (a b : Bool) : andLazy a b = (a && b) := by
  cases a <;> rfl

@[simp] theorem orLazy_eq (a b : Bool) : orLazy a b = (a || b) := by
  cases a <;> rfl

@[simp] theorem natBne_eq (a b : Nat) : natBne a b = !(Nat.beq a b) := by
  cases Nat.beq a b <;> rfl

end

end KernelKit

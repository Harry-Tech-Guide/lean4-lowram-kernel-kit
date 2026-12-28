module

public import Spec
public import KernelKit.KernelRfl
public import KernelKit.StrictCPS

@[expose] public section

/-!
# Bit-Parallel GMP Grid Flood-Fill Engine (`KernelKit.BitsetGrid`)

Compiles any `Spec.GridLabyrinth` of dimension `W × H` into three `W * H`-bit GMP integers
(`openMask`, `notLeftMask`, `notRightMask`) and runs 4-neighbor parallel flood-fill steps
using only GMP kernel primitives (`Nat.land`, `Nat.lor`, `Nat.shiftLeft`, `Nat.shiftRight`,
`Nat.beq`) wrapped in `letStrictNat`.

Also provides **theorem-boundary hex checkpoint combinators** (`checkChunk`, `isFixedPoint`)
so long fixed-point runs can be split across `K`-round `by kernel_rfl` lemmas, allowing Lean's
C++ kernel to free `m_whnf_core_cache` at every theorem boundary.
-/

namespace KernelKit

noncomputable section

/-- Linear bit index `y * W + x` of grid cell `p = (x, y)`. -/
def cellIdx (W : Nat) (p : Spec.Coord) : Nat :=
  p.2 * W + p.1

/-- Tail-recursive accumulator loop for `buildMask`.
    Using `@Nat.rec (fun _ => Nat → Nat)` with `letStrictNat` keeps Lean's C++ kernel `whnf`
    recursion depth at $O(1)$ regardless of bit width $n$ (avoiding `maxRecDepth = 512` stack
    overflows on multi-hundred-bit or multi-kilobit masks). -/
def buildMaskGo (n : Nat) (pred : Nat → Bool) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun i ih acc =>
      letStrictNat (selectNatLit (pred i) (Nat.shiftLeft 1 i) 0) fun bit =>
      letStrictNat (Nat.lor acc bit) fun nextAcc =>
      ih nextAcc)
    n

/-- Build an `n`-bit GMP `Nat` mask whose `i`-th bit (`i < n`) equals `pred i`. -/
def buildMask (n : Nat) (pred : Nat → Bool) : Nat :=
  buildMaskGo n pred 0

/-- Precompiled GMP bitmasks for a `W × H` grid labyrinth. -/
structure GridMasks where
  width        : Nat
  openMask     : Nat
  notLeftMask  : Nat
  notRightMask : Nat
  deriving Inhabited

/-- Compile a `Spec.GridLabyrinth` into a `StrictBox GridMasks` once before multi-round stepping. -/
def compileMasksBox (g : Spec.GridLabyrinth) : StrictBox GridMasks :=
  let total := Nat.mul g.width g.height
  letStrictNat (buildMask total (fun idx => g.passable (Nat.mod idx g.width, Nat.div idx g.width))) fun openM =>
  letStrictNat (buildMask total (fun idx => natBne (Nat.mod idx g.width) 0)) fun notLeftM =>
  letStrictNat (buildMask total (fun idx => natBne (Nat.add (Nat.mod idx g.width) 1) g.width)) fun notRightM =>
  StrictBox.mk {
    width        := g.width
    openMask     := openM
    notLeftMask  := notLeftM
    notRightMask := notRightM
  }

/-- Initial 1-cell bitset mask for `src`, masked by `openMask`. -/
def initSourceMask (g : Spec.GridLabyrinth) (src : Spec.Coord) : Nat :=
  let m := (compileMasksBox g).val
  Nat.land (Nat.shiftLeft 1 (cellIdx g.width src)) m.openMask

/-- One parallel 4-neighbor expansion step across all `W * H` cells simultaneously. -/
def stepMasksOnce (m : GridMasks) (cur : Nat) : Nat :=
  letStrictNat (Nat.shiftLeft cur m.width) fun south =>
  letStrictNat (Nat.shiftRight cur m.width) fun north =>
  letStrictNat (Nat.shiftLeft (Nat.land cur m.notRightMask) 1) fun east =>
  letStrictNat (Nat.shiftRight (Nat.land cur m.notLeftMask) 1) fun west =>
  letStrictNat (Nat.lor cur (Nat.lor (Nat.lor south north) (Nat.lor east west))) fun expanded =>
  Nat.land expanded m.openMask

/-- Iterate `stepMasksOnce` for `rounds` steps using tail-recursive `@Nat.rec` + `letStrictNat`
    so every intermediate `Nat` is reduced to a raw GMP literal before the next round begins. -/
def stepMasksRounds (m : GridMasks) (rounds : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat)
    (fun cur => cur)
    (fun _ ih cur =>
      letStrictNat (stepMasksOnce m cur) fun next =>
      ih next)
    rounds

/-- Run `rounds` flood-fill steps on `g` starting from `maskIn`. -/
def stepGridRounds (g : Spec.GridLabyrinth) (rounds : Nat) (maskIn : Nat) : Nat :=
  letStrictBox (compileMasksBox g) fun m =>
  stepMasksRounds m rounds maskIn

/-- Checkpointed chunk predicate: verifies that `rounds` flood-fill steps map `maskIn` to `maskOut`.
    Proving `checkChunk g K m_i m_{i+1} = true := by kernel_rfl` as separate top-level theorems
    flushes Lean's C++ `m_whnf_core_cache` between chunks. -/
def checkChunk (g : Spec.GridLabyrinth) (rounds : Nat) (maskIn maskOut : Nat) : Bool :=
  Nat.beq (stepGridRounds g rounds maskIn) maskOut

/-- Fixed-point certificate predicate: one more parallel flood-fill step leaves `mask` unchanged. -/
def isFixedPoint (g : Spec.GridLabyrinth) (mask : Nat) : Bool :=
  letStrictBox (compileMasksBox g) fun m =>
  Nat.beq (stepMasksOnce m mask) mask

end

end KernelKit

module

public import Spec
public import KernelKit

@[expose] public section

/-!
# Specification Sanity & Non-Vacuity Checks (`SanityChecks`)

Independent checks ensuring `Spec.Reachable`, `Spec.Adj4`, and `Spec.IsOpen` have no vacuity
bugs, off-by-one wraparounds, or diagonal leaks:

1. **Diagonal sharpness**: On a 2×2 checkerboard with `(0, 0)` and `(1, 1)` open and
   off-diagonals blocked, `(1, 1)` is *not* 4-connected reachable from `(0, 0)`.
2. **Row-boundary wraparound sharpness**: On a 4×2 grid where only `(0, 1)` and `(3, 0)` are
   open (adjacent linear indices `3` and `4`!), `(0, 1)` is *not* reachable from `(3, 0)`.
3. **Barrier sharpness on `serpentine24`**: Puncturing a single cell `(0, 11)` in row `11`
   makes the previously unreachable vault cell `(23, 23)` genuinely reachable from `(0, 0)`.
-/

namespace SanityChecks

open KernelKit

/-- 2×2 checkerboard: only `(0, 0)` and `(1, 1)` are open. -/
def diagBoard : Spec.GridLabyrinth where
  width    := 2
  height   := 2
  passable := fun (x, y) => (x == 0 && y == 0) || (x == 1 && y == 1)

theorem diagBoard_no_diagonal_leak :
    Spec.IsOpen diagBoard (0, 0) ∧
    Spec.IsOpen diagBoard (1, 1) ∧
    ¬ Spec.Reachable diagBoard (0, 0) (1, 1) := by
  refine ⟨⟨⟨by decide, by decide⟩, by kernel_rfl⟩,
          ⟨⟨by decide, by decide⟩, by kernel_rfl⟩, ?_⟩
  have hIff := bitset_fixed_point_iff diagBoard (by decide)
    (0, 0) ⟨⟨by decide, by decide⟩, by kernel_rfl⟩
    1 0x1 (by kernel_rfl) (by kernel_rfl)
    (1, 1) ⟨by decide, by decide⟩
  intro hReach
  have hTrue := hIff.mp hReach
  have hFalse : Nat.testBit 0x1 (cellIdx diagBoard.width (1, 1)) = false := by kernel_rfl
  rw [hFalse] at hTrue
  contradiction

/-- 4×2 wraparound trap: linear bit `3` is `(3, 0)` and linear bit `4` is `(0, 1)`.
    Verifies that `notRightMask` and `notLeftMask` prevent false East/West row wraparound. -/
def wrapTrap : Spec.GridLabyrinth where
  width    := 4
  height   := 2
  passable := fun (x, y) => (x == 3 && y == 0) || (x == 0 && y == 1)

theorem wrapTrap_no_row_wrap :
    Spec.IsOpen wrapTrap (3, 0) ∧
    Spec.IsOpen wrapTrap (0, 1) ∧
    ¬ Spec.Reachable wrapTrap (3, 0) (0, 1) := by
  refine ⟨⟨⟨by decide, by decide⟩, by kernel_rfl⟩,
          ⟨⟨by decide, by decide⟩, by kernel_rfl⟩, ?_⟩
  have hIff := bitset_fixed_point_iff wrapTrap (by decide)
    (3, 0) ⟨⟨by decide, by decide⟩, by kernel_rfl⟩
    1 0x8 (by kernel_rfl) (by kernel_rfl)
    (0, 1) ⟨by decide, by decide⟩
  intro hReach
  have hTrue := hIff.mp hReach
  have hFalse : Nat.testBit 0x8 (cellIdx wrapTrap.width (0, 1)) = false := by kernel_rfl
  rw [hFalse] at hTrue
  contradiction

/-- `serpentine24` with a 1-cell doorway punched through the barrier wall at `(0, 11)`. -/
def puncturedSerpentine24 : Spec.GridLabyrinth where
  width    := 24
  height   := 24
  passable := fun p => (p.1 == 0 && p.2 == 11) || Spec.serpentinePassable p

def p0 : Nat := 0x1
def p1 : Nat := 0xffffff800000ffffff
def p2 : Nat := 0xfffffc800000ffffff000001ffffff800000ffffff
def p3 : Nat := 0xfffff0800000ffffff000001ffffff800000ffffff000001ffffff800000ffffff
def p4 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000001ffffff800000ffffff000001ffffff800000ffffff000001ffffff800000ffffff

theorem p_init  : initSourceMask puncturedSerpentine24 (0, 0) = p0 := by kernel_rfl
theorem p_c1    : checkChunk puncturedSerpentine24 48 p0 p1 = true := by kernel_rfl
theorem p_c2    : checkChunk puncturedSerpentine24 48 p1 p2 = true := by kernel_rfl
theorem p_c3    : checkChunk puncturedSerpentine24 48 p2 p3 = true := by kernel_rfl
theorem p_c4    : checkChunk puncturedSerpentine24 46 p3 p4 = true := by kernel_rfl
theorem p_fixed : isFixedPoint puncturedSerpentine24 p4 = true := by kernel_rfl

theorem punctured_vault_becomes_reachable :
    Spec.Reachable puncturedSerpentine24 (0, 0) (23, 23) := by
  have hRun :
      stepGridRounds puncturedSerpentine24 (48 + 48 + 48 + 46)
        (initSourceMask puncturedSerpentine24 (0, 0)) = p4 := by
    rw [p_init]
    exact stepGridRounds_chain4 puncturedSerpentine24 48 48 48 46 p0 p1 p2 p3 p4
      p_c1 p_c2 p_c3 p_c4
  have hIff := bitset_fixed_point_iff puncturedSerpentine24 (by decide)
    (0, 0) ⟨⟨by decide, by decide⟩, by kernel_rfl⟩
    (48 + 48 + 48 + 46) p4 hRun p_fixed
    (23, 23) ⟨by decide, by decide⟩
  exact hIff.mpr (by kernel_rfl)

end SanityChecks

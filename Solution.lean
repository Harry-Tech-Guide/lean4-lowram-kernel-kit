module

public import Spec
public import KernelKit

@[expose] public section

/-!
# Checkpointed 576-Bit Certificate & Target Theorems (`Solution`)

Discharges the two target theorems declared in `Challenge.lean` (`serpentine_corridor_reachable`
and `serpentine_vault_unreachable`) with:
- **Zero `sorry`**
- **Zero `native_decide`** (`Lean.ofReduceBool` / `Lean.trustCompiler` absent)
- **Theorem-boundary WHNF cache flushing**: the 160-round 576-bit flood-fill is split into four
  40-round `by kernel_rfl` chunk lemmas (`chunk1_cert`..`chunk4_cert`) plus `fixed_point_cert`,
  clearing Lean's C++ `m_whnf_core_cache` after every 40 rounds.
-/

namespace SerpentineCert

open KernelKit

def m0 : Nat := 0x1
def m1 : Nat := 0xffff00800000ffffff
def m2 : Nat := 0xfc0000800000ffffff000001ffffff800000ffffff
def m3 : Nat := 0x1fffff000001ffffff800000ffffff000001ffffff800000ffffff
def m4 : Nat := 0xffffff800000ffffff000001ffffff800000ffffff000001ffffff800000ffffff

theorem init_cert : initSourceMask Spec.serpentine24 (0, 0) = m0 := by
  kernel_rfl

theorem chunk1_cert : checkChunk Spec.serpentine24 40 m0 m1 = true := by
  kernel_rfl

theorem chunk2_cert : checkChunk Spec.serpentine24 40 m1 m2 = true := by
  kernel_rfl

theorem chunk3_cert : checkChunk Spec.serpentine24 40 m2 m3 = true := by
  kernel_rfl

theorem chunk4_cert : checkChunk Spec.serpentine24 40 m3 m4 = true := by
  kernel_rfl

theorem fixed_point_cert : isFixedPoint Spec.serpentine24 m4 = true := by
  kernel_rfl

theorem full_run_cert :
    stepGridRounds Spec.serpentine24 (40 + 40 + 40 + 40)
      (initSourceMask Spec.serpentine24 (0, 0)) = m4 := by
  rw [init_cert]
  exact stepGridRounds_chain4 Spec.serpentine24 40 40 40 40 m0 m1 m2 m3 m4
    chunk1_cert chunk2_cert chunk3_cert chunk4_cert

theorem src_isOpen : Spec.IsOpen Spec.serpentine24 (0, 0) :=
  ⟨⟨by decide, by decide⟩, by kernel_rfl⟩

theorem vault_isOpen : Spec.IsOpen Spec.serpentine24 (23, 23) :=
  ⟨⟨by decide, by decide⟩, by kernel_rfl⟩

end SerpentineCert

/-- Positive target: `(0, 10)` is reachable from `(0, 0)` through the 148-step winding corridor. -/
theorem serpentine_corridor_reachable :
    Spec.Reachable Spec.serpentine24 (0, 0) (0, 10) := by
  have hIff := KernelKit.bitset_fixed_point_iff
    Spec.serpentine24 (by decide)
    (0, 0) SerpentineCert.src_isOpen
    (40 + 40 + 40 + 40) SerpentineCert.m4
    SerpentineCert.full_run_cert SerpentineCert.fixed_point_cert
    (0, 10) ⟨by decide, by decide⟩
  exact hIff.mpr (by kernel_rfl)

/-- Negative target: `(23, 23)` is an open cell in the lower vault, yet unreachable from `(0, 0)`. -/
theorem serpentine_vault_unreachable :
    Spec.IsOpen Spec.serpentine24 (23, 23) ∧
    ¬ Spec.Reachable Spec.serpentine24 (0, 0) (23, 23) := by
  refine ⟨SerpentineCert.vault_isOpen, ?_⟩
  have hIff := KernelKit.bitset_fixed_point_iff
    Spec.serpentine24 (by decide)
    (0, 0) SerpentineCert.src_isOpen
    (40 + 40 + 40 + 40) SerpentineCert.m4
    SerpentineCert.full_run_cert SerpentineCert.fixed_point_cert
    (23, 23) ⟨by decide, by decide⟩
  intro hReach
  have hBitTrue : Nat.testBit SerpentineCert.m4 (KernelKit.cellIdx 24 (23, 23)) = true :=
    hIff.mp hReach
  have hBitFalse :
      Nat.testBit SerpentineCert.m4 (KernelKit.cellIdx 24 (23, 23)) = false := by
    kernel_rfl
  rw [hBitFalse] at hBitTrue
  contradiction

/--info: 'serpentine_corridor_reachable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms serpentine_corridor_reachable

/--info: 'serpentine_vault_unreachable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms serpentine_vault_unreachable

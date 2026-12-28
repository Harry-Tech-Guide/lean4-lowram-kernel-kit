module

public import Spec
public import KernelKit.StrictCPS
public import KernelKit.BitsetGrid

@[expose] public section

/-!
# Bit-Exact Soundness & Fixed-Point Completeness (`KernelKit.BitsetSoundness`)

Bridges the CPS GMP-bitset flood-fill engine (`KernelKit.BitsetGrid`) back to the pure
relational specification (`Spec.Reachable`) using only Lean 4's prelude/Init lemmas:

1. **Chunk Chaining (`stepGridRounds_add`, `stepGridRounds_chain4`)**: Composes separate
   top-level `checkChunk ... = true := by kernel_rfl` lemmas across theorem boundaries.
2. **Soundness (`maskSound_stepGridRounds`)**: Every set bit in `stepGridRounds` starting
   from `initSourceMask g src` corresponds to a genuinely `Spec.Reachable` grid cell.
3. **Completeness at Fixed Point (`testBit_of_reachable_fixedPoint`)**: Once
   `isFixedPoint g mFinal = true`, every `Spec.Reachable` cell has its bit set in `mFinal`
   (so any `0` bit certifies unreachability).
4. **Exact Characterization (`bitset_fixed_point_iff`)**: Combines both directions into
   `Spec.Reachable g src dst ↔ Nat.testBit mFinal (cellIdx g.width dst) = true`.
-/

namespace KernelKit

/-! ### Elementary Bitwise & 2D Indexing Lemmas -/

private theorem testBit_lor (a b k : Nat) :
    Nat.testBit (Nat.lor a b) k = (Nat.testBit a k || Nat.testBit b k) :=
  Nat.testBit_or a b k

private theorem testBit_land (a b k : Nat) :
    Nat.testBit (Nat.land a b) k = (Nat.testBit a k && Nat.testBit b k) :=
  Nat.testBit_and a b k

private theorem testBit_shiftLeft (a s k : Nat) :
    Nat.testBit (Nat.shiftLeft a s) k = (decide (k ≥ s) && Nat.testBit a (k - s)) :=
  Nat.testBit_shiftLeft a

private theorem testBit_shiftRight (a s k : Nat) :
    Nat.testBit (Nat.shiftRight a s) k = Nat.testBit a (s + k) :=
  Nat.testBit_shiftRight a

private theorem testBit_one_shiftLeft (i k : Nat) :
    Nat.testBit (Nat.shiftLeft 1 i) k = decide (i = k) := by
  change ((1 : Nat) <<< i).testBit k = decide (i = k)
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem testBit_buildMaskGo (n : Nat) (pred : Nat → Bool) (acc k : Nat) :
    Nat.testBit (buildMaskGo n pred acc) k =
      (Nat.testBit acc k || (decide (k < n) && pred k)) := by
  induction n generalizing acc with
  | zero =>
    change Nat.testBit acc k = (Nat.testBit acc k || (decide (k < 0) && pred k))
    have hFalse : decide (k < 0) = false := decide_eq_false (by omega)
    rw [hFalse, Bool.false_and, Bool.or_false]
  | succ i ih =>
    change Nat.testBit
      (buildMaskGo i pred (Nat.lor acc (selectNatLit (pred i) (Nat.shiftLeft 1 i) 0))) k =
      (Nat.testBit acc k || (decide (k < i + 1) && pred k))
    rw [ih, testBit_lor, Bool.or_assoc]
    congr 1
    by_cases hki : i = k
    · subst hki
      have hLtFalse : decide (i < i) = false := decide_eq_false (by omega)
      have hLtTrue : decide (i < i + 1) = true := decide_eq_true (by omega)
      rw [hLtFalse, hLtTrue, Bool.false_and, Bool.or_false, Bool.true_and]
      cases pred i with
      | false => change Nat.testBit 0 i = false; exact Nat.zero_testBit i
      | true =>
        change Nat.testBit (Nat.shiftLeft 1 i) i = true
        rw [testBit_one_shiftLeft]; exact decide_eq_true rfl
    · have hEq : decide (k < i + 1) = decide (k < i) := by
        by_cases hlt : k < i
        · rw [decide_eq_true hlt, decide_eq_true (by omega)]
        · rw [decide_eq_false (by omega), decide_eq_false hlt]
      rw [hEq]
      cases pred i with
      | false =>
        change (Nat.testBit 0 k || (decide (k < i) && pred k)) = (decide (k < i) && pred k)
        rw [Nat.zero_testBit, Bool.false_or]
      | true =>
        change (Nat.testBit (Nat.shiftLeft 1 i) k || (decide (k < i) && pred k)) =
          (decide (k < i) && pred k)
        rw [testBit_one_shiftLeft, decide_eq_false hki, Bool.false_or]

theorem testBit_buildMask (n : Nat) (pred : Nat → Bool) (k : Nat) :
    Nat.testBit (buildMask n pred) k = (decide (k < n) && pred k) := by
  unfold buildMask
  rw [testBit_buildMaskGo, Nat.zero_testBit, Bool.false_or]

theorem cellIdx_lt {W H : Nat} {p : Spec.Coord} (hx : p.1 < W) (hy : p.2 < H) :
    cellIdx W p < W * H := by
  unfold cellIdx
  have h1 : p.2 * W + p.1 < (p.2 + 1) * W := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (p.2 + 1) * W ≤ H * W := Nat.mul_le_mul_right W (by omega)
  rw [Nat.mul_comm W H]
  exact Nat.lt_of_lt_of_le h1 h2

theorem mod_cellIdx {W : Nat} {p : Spec.Coord} (hx : p.1 < W) :
    cellIdx W p % W = p.1 := by
  unfold cellIdx
  have hEq : p.2 * W + p.1 = p.1 + W * p.2 := by rw [Nat.mul_comm p.2 W, Nat.add_comm]
  rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_cellIdx {W : Nat} (hW : 0 < W) {p : Spec.Coord} (hx : p.1 < W) :
    cellIdx W p / W = p.2 := by
  unfold cellIdx
  have hEq : p.2 * W + p.1 = p.1 + W * p.2 := by rw [Nat.mul_comm p.2 W, Nat.add_comm]
  rw [hEq, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hx, Nat.zero_add]

theorem coord_of_lt_area {W H k : Nat} (hW : 0 < W) (hk : k < W * H) :
    k % W < W ∧ k / W < H ∧ cellIdx W (k % W, k / W) = k := by
  refine ⟨Nat.mod_lt k hW, ?_, ?_⟩
  · rcases Nat.lt_or_ge (k / W) H with hLt | hGe
    · exact hLt
    · have hMul : W * H ≤ W * (k / W) := Nat.mul_le_mul_left W hGe
      have hDivMod : W * (k / W) + k % W = k := Nat.div_add_mod k W
      omega
  · unfold cellIdx
    dsimp
    rw [Nat.mul_comm (k / W) W]
    exact Nat.div_add_mod k W

/-! ### Compiled `GridMasks` Bitwise Specifications -/

private theorem testBit_compile_openMask (g : Spec.GridLabyrinth) (k : Nat) :
    Nat.testBit (compileMasksBox g).val.openMask k =
      (decide (k < g.width * g.height) && g.passable (k % g.width, k / g.width)) := by
  change Nat.testBit (buildMask (g.width * g.height)
    (fun idx => g.passable (idx % g.width, idx / g.width))) k = _
  exact testBit_buildMask _ _ k

private theorem testBit_compile_notLeftMask (g : Spec.GridLabyrinth) (k : Nat) :
    Nat.testBit (compileMasksBox g).val.notLeftMask k =
      (decide (k < g.width * g.height) && !(Nat.beq (k % g.width) 0)) := by
  change Nat.testBit (buildMask (g.width * g.height)
    (fun idx => natBne (idx % g.width) 0)) k = _
  rw [testBit_buildMask, natBne_eq]

private theorem testBit_compile_notRightMask (g : Spec.GridLabyrinth) (k : Nat) :
    Nat.testBit (compileMasksBox g).val.notRightMask k =
      (decide (k < g.width * g.height) && !(Nat.beq (k % g.width + 1) g.width)) := by
  change Nat.testBit (buildMask (g.width * g.height)
    (fun idx => natBne (idx % g.width + 1) g.width)) k = _
  rw [testBit_buildMask, natBne_eq]

/-! ### Chunk Composition Across Theorem Boundaries -/

theorem stepMasksRounds_add (m : GridMasks) (a b cur : Nat) :
    stepMasksRounds m (a + b) cur = stepMasksRounds m b (stepMasksRounds m a cur) := by
  induction a generalizing cur with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (stepMasksOnce m cur)

theorem stepGridRounds_add (g : Spec.GridLabyrinth) (a b cur : Nat) :
    stepGridRounds g (a + b) cur = stepGridRounds g b (stepGridRounds g a cur) := by
  unfold stepGridRounds
  cases compileMasksBox g with
  | mk m =>
    dsimp
    exact stepMasksRounds_add m a b cur

theorem stepGridRounds_of_checkChunk {g : Spec.GridLabyrinth} {rounds mIn mOut : Nat}
    (h : checkChunk g rounds mIn mOut = true) :
    stepGridRounds g rounds mIn = mOut :=
  Nat.beq_eq.mp h

theorem stepGridRounds_chain4
    (g : Spec.GridLabyrinth) (k1 k2 k3 k4 m0 m1 m2 m3 m4 : Nat)
    (h1 : checkChunk g k1 m0 m1 = true)
    (h2 : checkChunk g k2 m1 m2 = true)
    (h3 : checkChunk g k3 m2 m3 = true)
    (h4 : checkChunk g k4 m3 m4 = true) :
    stepGridRounds g (k1 + k2 + k3 + k4) m0 = m4 := by
  rw [stepGridRounds_add g (k1 + k2 + k3) k4 m0,
      stepGridRounds_add g (k1 + k2) k3 m0,
      stepGridRounds_add g k1 k2 m0,
      stepGridRounds_of_checkChunk h1,
      stepGridRounds_of_checkChunk h2,
      stepGridRounds_of_checkChunk h3,
      stepGridRounds_of_checkChunk h4]

/-! ### Direction 1: Bitset Soundness (`testBit = true → Spec.Reachable`) -/

/-- Mask invariant: every set bit lies inside `width * height` and decodes to a reachable cell. -/
def MaskSound (g : Spec.GridLabyrinth) (src : Spec.Coord) (cur : Nat) : Prop :=
  ∀ k : Nat, Nat.testBit cur k = true →
    k < g.width * g.height ∧ Spec.Reachable g src (k % g.width, k / g.width)

theorem maskSound_initSourceMask (g : Spec.GridLabyrinth) (hW : 0 < g.width)
    (src : Spec.Coord) (hSrc : Spec.InBounds g src) :
    MaskSound g src (initSourceMask g src) := by
  intro k hk
  unfold initSourceMask at hk
  rw [testBit_land, Bool.and_eq_true, testBit_one_shiftLeft, testBit_compile_openMask,
      Bool.and_eq_true] at hk
  rcases hk with ⟨hIdxEq, hkLt, hPass⟩
  have hEq : cellIdx g.width src = k := of_decide_eq_true hIdxEq
  have hkBound : k < g.width * g.height := of_decide_eq_true hkLt
  have hCoordEq : (k % g.width, k / g.width) = src := by
    rw [← hEq, mod_cellIdx hSrc.1, div_cellIdx hW hSrc.1]
  refine ⟨hkBound, ?_⟩
  rw [hCoordEq] at hPass ⊢
  exact Spec.Reachable.refl ⟨hSrc, hPass⟩

theorem maskSound_stepMasksOnce (g : Spec.GridLabyrinth) (hW : 0 < g.width)
    (src : Spec.Coord) (cur : Nat) (hCur : MaskSound g src cur) :
    MaskSound g src (stepMasksOnce (compileMasksBox g).val cur) := by
  intro k hk
  let W := g.width
  have hStep :
      Nat.testBit
        (Nat.land
          (Nat.lor cur
            (Nat.lor
              (Nat.lor (Nat.shiftLeft cur W) (Nat.shiftRight cur W))
              (Nat.lor
                (Nat.shiftLeft (Nat.land cur (compileMasksBox g).val.notRightMask) 1)
                (Nat.shiftRight (Nat.land cur (compileMasksBox g).val.notLeftMask) 1))))
          (compileMasksBox g).val.openMask) k = true := hk
  rw [testBit_land, Bool.and_eq_true] at hStep
  rcases hStep with ⟨hExp, hOpenBit⟩
  rw [testBit_compile_openMask, Bool.and_eq_true] at hOpenBit
  rcases hOpenBit with ⟨hkLtDec, hPassK⟩
  have hkBound : k < W * g.height := of_decide_eq_true hkLtDec
  have ⟨hxK, hyK, _⟩ := coord_of_lt_area hW hkBound
  have hqOpen : Spec.IsOpen g (k % W, k / W) := ⟨⟨hxK, hyK⟩, hPassK⟩
  refine ⟨hkBound, ?_⟩
  rw [testBit_lor, Bool.or_eq_true] at hExp
  rcases hExp with hStay | hNbrs
  · exact (hCur k hStay).2
  · rw [testBit_lor, Bool.or_eq_true] at hNbrs
    rcases hNbrs with hVert | hHoriz
    · rw [testBit_lor, Bool.or_eq_true] at hVert
      rcases hVert with hSouth | hNorth
      · -- South (`cur <<< W`)
        rw [testBit_shiftLeft, Bool.and_eq_true] at hSouth
        rcases hSouth with ⟨hkGeDec, hPrev⟩
        have hkGe : k ≥ W := of_decide_eq_true hkGeDec
        let j := k - W
        have hjReach : Spec.Reachable g src (j % W, j / W) := (hCur j hPrev).2
        have hkEq : k = j + W := by omega
        have hMod : j % W = k % W := by rw [hkEq, Nat.add_mod_right]
        have hDiv : j / W + 1 = k / W := by rw [hkEq, Nat.add_div_right j hW]
        exact Spec.Reachable.step hjReach (Or.inr (Or.inr (Or.inl ⟨hMod, hDiv⟩))) hqOpen
      · -- North (`cur >>> W`)
        rw [testBit_shiftRight] at hNorth
        let j := W + k
        have hjReach : Spec.Reachable g src (j % W, j / W) := (hCur j hNorth).2
        have hjEq : j = k + W := Nat.add_comm W k
        have hMod : j % W = k % W := by rw [hjEq, Nat.add_mod_right]
        have hDiv : k / W + 1 = j / W := by rw [hjEq, Nat.add_div_right k hW]
        exact Spec.Reachable.step hjReach (Or.inr (Or.inr (Or.inr ⟨hMod, hDiv⟩))) hqOpen
    · rw [testBit_lor, Bool.or_eq_true] at hHoriz
      rcases hHoriz with hEast | hWest
      · -- East (`(cur &&& notRightMask) <<< 1`)
        rw [testBit_shiftLeft, Bool.and_eq_true, testBit_land, Bool.and_eq_true,
            testBit_compile_notRightMask, Bool.and_eq_true] at hEast
        rcases hEast with ⟨hkGe1Dec, hPrev, _, hNotRight⟩
        have hkGe1 : k ≥ 1 := of_decide_eq_true hkGe1Dec
        let j := k - 1
        have hjReach : Spec.Reachable g src (j % W, j / W) := (hCur j hPrev).2
        have hNeW : j % W + 1 ≠ W := by
          intro hEqW
          have hBeq : Nat.beq (j % W + 1) W = true := Nat.beq_eq.mpr hEqW
          rw [hBeq] at hNotRight
          contradiction
        have hjModLt : j % W < W := Nat.mod_lt j hW
        have hxNext : j % W + 1 < W := by omega
        have hkAsCell : k = cellIdx W (j % W + 1, j / W) := by
          unfold cellIdx
          dsimp
          have hDivMod : W * (j / W) + j % W = j := Nat.div_add_mod j W
          rw [Nat.mul_comm (j / W) W]
          omega
        have hMod : j % W + 1 = k % W := by rw [hkAsCell, mod_cellIdx hxNext]
        have hDiv : j / W = k / W := by rw [hkAsCell, div_cellIdx hW hxNext]
        exact Spec.Reachable.step hjReach (Or.inl ⟨hMod, hDiv⟩) hqOpen
      · -- West (`(cur &&& notLeftMask) >>> 1`)
        rw [testBit_shiftRight, testBit_land, Bool.and_eq_true,
            testBit_compile_notLeftMask, Bool.and_eq_true] at hWest
        rcases hWest with ⟨hPrev, _, hNotLeft⟩
        let j := 1 + k
        have hjReach : Spec.Reachable g src (j % W, j / W) := (hCur j hPrev).2
        have hModNe0 : j % W ≠ 0 := by
          intro hEq0
          have hBeq : Nat.beq (j % W) 0 = true := Nat.beq_eq.mpr hEq0
          rw [hBeq] at hNotLeft
          contradiction
        have hkModNeW : k % W + 1 ≠ W := by
          intro hEqW
          have hjMult : j = 0 + W * (k / W + 1) := by
            have hDivMod : W * (k / W) + k % W = k := Nat.div_add_mod k W
            rw [Nat.mul_add, Nat.mul_one]
            omega
          have hjMod0 : j % W = 0 := by
            rw [hjMult, Nat.add_mul_mod_self_left, Nat.zero_mod]
          exact hModNe0 hjMod0
        have hkModLt : k % W < W := Nat.mod_lt k hW
        have hxNext : k % W + 1 < W := by omega
        have hjAsCell : j = cellIdx W (k % W + 1, k / W) := by
          unfold cellIdx
          dsimp
          have hDivMod : W * (k / W) + k % W = k := Nat.div_add_mod k W
          rw [Nat.mul_comm (k / W) W]
          omega
        have hMod : k % W + 1 = j % W := by rw [hjAsCell, mod_cellIdx hxNext]
        have hDiv : j / W = k / W := by rw [hjAsCell, div_cellIdx hW hxNext]
        exact Spec.Reachable.step hjReach (Or.inr (Or.inl ⟨hMod, hDiv⟩)) hqOpen

theorem maskSound_stepGridRounds (g : Spec.GridLabyrinth) (hW : 0 < g.width)
    (src : Spec.Coord) (hSrc : Spec.InBounds g src) (rounds : Nat) :
    MaskSound g src (stepGridRounds g rounds (initSourceMask g src)) := by
  have hAux : ∀ r cur, MaskSound g src cur →
      MaskSound g src (stepMasksRounds (compileMasksBox g).val r cur) := by
    intro r
    induction r with
    | zero => intro cur hCur; exact hCur
    | succ r ih =>
      intro cur hCur
      exact ih (stepMasksOnce (compileMasksBox g).val cur)
        (maskSound_stepMasksOnce g hW src cur hCur)
  have hInit := maskSound_initSourceMask g hW src hSrc
  have hRes := hAux rounds (initSourceMask g src) hInit
  unfold stepGridRounds
  cases hBox : compileMasksBox g with
  | mk m =>
    dsimp
    rw [hBox] at hRes
    exact hRes

/-! ### Direction 2: Monotonicity & Fixed-Point Completeness (`Spec.Reachable → testBit = true`) -/

theorem reachable_isOpen {g : Spec.GridLabyrinth} {src p : Spec.Coord}
    (h : Spec.Reachable g src p) : Spec.IsOpen g p := by
  induction h with
  | refl h0 => exact h0
  | step _ _ hq => exact hq

private theorem testBit_mono_stepMasksOnce (m : GridMasks) (cur k : Nat)
    (hCur : Nat.testBit cur k = true) (hOpen : Nat.testBit m.openMask k = true) :
    Nat.testBit (stepMasksOnce m cur) k = true := by
  change Nat.testBit (Nat.land (Nat.lor cur _) m.openMask) k = true
  rw [testBit_land, Bool.and_eq_true]
  refine ⟨?_, hOpen⟩
  rw [testBit_lor, hCur, Bool.true_or]

private theorem testBit_mono_stepMasksRounds (m : GridMasks) (rounds cur k : Nat)
    (hCur : Nat.testBit cur k = true) (hOpen : Nat.testBit m.openMask k = true) :
    Nat.testBit (stepMasksRounds m rounds cur) k = true := by
  induction rounds generalizing cur with
  | zero => exact hCur
  | succ r ih =>
    exact ih (stepMasksOnce m cur) (testBit_mono_stepMasksOnce m cur k hCur hOpen)

theorem testBit_source_stepGridRounds (g : Spec.GridLabyrinth) (hW : 0 < g.width)
    (src : Spec.Coord) (hSrcOpen : Spec.IsOpen g src) (rounds : Nat) :
    Nat.testBit (stepGridRounds g rounds (initSourceMask g src)) (cellIdx g.width src) = true := by
  let idx := cellIdx g.width src
  have hOpenBit : Nat.testBit (compileMasksBox g).val.openMask idx = true := by
    rw [testBit_compile_openMask, Bool.and_eq_true]
    refine ⟨decide_eq_true (cellIdx_lt hSrcOpen.1.1 hSrcOpen.1.2), ?_⟩
    have hCoord : (idx % g.width, idx / g.width) = src := by
      dsimp [idx]
      rw [mod_cellIdx hSrcOpen.1.1, div_cellIdx hW hSrcOpen.1.1]
    rw [hCoord]
    exact hSrcOpen.2
  have hInitBit : Nat.testBit (initSourceMask g src) idx = true := by
    unfold initSourceMask
    rw [testBit_land, Bool.and_eq_true, testBit_one_shiftLeft]
    exact ⟨decide_eq_true rfl, hOpenBit⟩
  have hMono := testBit_mono_stepMasksRounds (compileMasksBox g).val rounds
    (initSourceMask g src) idx hInitBit hOpenBit
  unfold stepGridRounds
  cases hBox : compileMasksBox g with
  | mk m =>
    dsimp
    rw [hBox] at hMono
    exact hMono

theorem testBit_of_reachable_fixedPoint
    (g : Spec.GridLabyrinth) (hW : 0 < g.width)
    (src : Spec.Coord) (mask : Nat)
    (hSrcBit : Nat.testBit mask (cellIdx g.width src) = true)
    (hFix : isFixedPoint g mask = true)
    {dst : Spec.Coord} (hReach : Spec.Reachable g src dst) :
    Nat.testBit mask (cellIdx g.width dst) = true := by
  have hFixEq : stepMasksOnce (compileMasksBox g).val mask = mask := by
    unfold isFixedPoint at hFix
    cases hBox : compileMasksBox g with
    | mk m =>
      rw [hBox] at hFix
      exact Nat.beq_eq.mp hFix
  induction hReach with
  | refl _ => exact hSrcBit
  | @step p q hPrev hAdj hOpenQ ih =>
    have hpOpen : Spec.IsOpen g p := reachable_isOpen hPrev
    let W := g.width
    let idxP := cellIdx W p
    let idxQ := cellIdx W q
    rw [← hFixEq]
    change Nat.testBit
      (Nat.land
        (Nat.lor mask
          (Nat.lor
            (Nat.lor (Nat.shiftLeft mask W) (Nat.shiftRight mask W))
            (Nat.lor
              (Nat.shiftLeft (Nat.land mask (compileMasksBox g).val.notRightMask) 1)
              (Nat.shiftRight (Nat.land mask (compileMasksBox g).val.notLeftMask) 1))))
        (compileMasksBox g).val.openMask) idxQ = true
    rw [testBit_land, Bool.and_eq_true]
    have hOpenQBit : Nat.testBit (compileMasksBox g).val.openMask idxQ = true := by
      rw [testBit_compile_openMask, Bool.and_eq_true]
      refine ⟨decide_eq_true (cellIdx_lt hOpenQ.1.1 hOpenQ.1.2), ?_⟩
      have hCoord : (idxQ % W, idxQ / W) = q := by
        dsimp [idxQ, W]
        rw [mod_cellIdx hOpenQ.1.1, div_cellIdx hW hOpenQ.1.1]
      rw [hCoord]
      exact hOpenQ.2
    refine ⟨?_, hOpenQBit⟩
    rw [testBit_lor, Bool.or_eq_true]
    right
    rcases hAdj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · -- East (`p.1 + 1 = q.1 ∧ p.2 = q.2`)
      rw [testBit_lor, Bool.or_eq_true]; right
      rw [testBit_lor, Bool.or_eq_true]; left
      rw [testBit_shiftLeft, Bool.and_eq_true, testBit_land, Bool.and_eq_true,
          testBit_compile_notRightMask, Bool.and_eq_true]
      have hIdxEq : idxQ = idxP + 1 := by
        dsimp [idxP, idxQ, cellIdx]; rw [hy]; omega
      refine ⟨decide_eq_true (by omega), ?_, ?_, ?_⟩
      · have hSub : idxQ - 1 = idxP := by omega
        rw [hSub]; exact ih
      · have hSub : idxQ - 1 = idxP := by omega
        rw [hSub]; exact decide_eq_true (cellIdx_lt hpOpen.1.1 hpOpen.1.2)
      · have hSub : idxQ - 1 = idxP := by omega
        rw [hSub, mod_cellIdx hpOpen.1.1]
        have hNe : p.1 + 1 ≠ W := by
          have hqLt : q.1 < W := hOpenQ.1.1
          omega
        cases hBeq : Nat.beq (p.1 + 1) W with
        | false => rfl
        | true => exact False.elim (hNe (Nat.beq_eq.mp hBeq))
    · -- West (`q.1 + 1 = p.1 ∧ p.2 = q.2`)
      rw [testBit_lor, Bool.or_eq_true]; right
      rw [testBit_lor, Bool.or_eq_true]; right
      rw [testBit_shiftRight, testBit_land, Bool.and_eq_true,
          testBit_compile_notLeftMask, Bool.and_eq_true]
      have hIdxEq : 1 + idxQ = idxP := by
        dsimp [idxP, idxQ, cellIdx]; rw [hy]; omega
      rw [hIdxEq]
      refine ⟨ih, decide_eq_true (cellIdx_lt hpOpen.1.1 hpOpen.1.2), ?_⟩
      rw [mod_cellIdx hpOpen.1.1]
      have hNe : p.1 ≠ 0 := by omega
      cases hBeq : Nat.beq p.1 0 with
      | false => rfl
      | true => exact False.elim (hNe (Nat.beq_eq.mp hBeq))
    · -- South (`p.1 = q.1 ∧ p.2 + 1 = q.2`)
      rw [testBit_lor, Bool.or_eq_true]; left
      rw [testBit_lor, Bool.or_eq_true]; left
      rw [testBit_shiftLeft, Bool.and_eq_true]
      have hIdxEq : idxQ = idxP + W := by
        dsimp [idxP, idxQ, cellIdx]
        rw [← hy, Nat.add_mul, Nat.one_mul, ← hx]
        omega
      refine ⟨decide_eq_true (by omega), ?_⟩
      have hSub : idxQ - W = idxP := by omega
      rw [hSub]; exact ih
    · -- North (`p.1 = q.1 ∧ q.2 + 1 = p.2`)
      rw [testBit_lor, Bool.or_eq_true]; left
      rw [testBit_lor, Bool.or_eq_true]; right
      rw [testBit_shiftRight]
      have hIdxEq : W + idxQ = idxP := by
        dsimp [idxP, idxQ, cellIdx]
        rw [← hy, Nat.add_mul, Nat.one_mul, hx]
        omega
      rw [hIdxEq]; exact ih

/-! ### Master Exact Characterization Theorem -/

/-- Exact bitset reflection equivalence at a fixed point:
    After any number of checkpointed `stepGridRounds` from `initSourceMask g src` reaching
    `isFixedPoint g mFinal = true`, bit `y * W + x` of `mFinal` is `true` if and only if
    `(x, y)` is 4-connected `Spec.Reachable` from `src`. -/
theorem bitset_fixed_point_iff
    (g : Spec.GridLabyrinth) (hW : 0 < g.width)
    (src : Spec.Coord) (hSrcOpen : Spec.IsOpen g src)
    (rounds mFinal : Nat)
    (hRun : stepGridRounds g rounds (initSourceMask g src) = mFinal)
    (hFix : isFixedPoint g mFinal = true)
    (dst : Spec.Coord) (hDstBounds : Spec.InBounds g dst) :
    Spec.Reachable g src dst ↔ Nat.testBit mFinal (cellIdx g.width dst) = true := by
  constructor
  · intro hReach
    have hSrcBit : Nat.testBit mFinal (cellIdx g.width src) = true := by
      rw [← hRun]
      exact testBit_source_stepGridRounds g hW src hSrcOpen rounds
    exact testBit_of_reachable_fixedPoint g hW src mFinal hSrcBit hFix hReach
  · intro hBit
    rw [← hRun] at hBit
    have hSound := maskSound_stepGridRounds g hW src hSrcOpen.1 rounds
      (cellIdx g.width dst) hBit
    have hCoord : (cellIdx g.width dst % g.width, cellIdx g.width dst / g.width) = dst := by
      rw [mod_cellIdx hDstBounds.1, div_cellIdx hW hDstBounds.1]
    rw [hCoord] at hSound
    exact hSound.2

end KernelKit

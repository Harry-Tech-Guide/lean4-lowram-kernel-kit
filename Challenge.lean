module

@[expose] public section

/-!
# Zero-Import Trust Boundary (`Challenge`)

Self-contained problem statement with **zero imports** beyond Lean 4's built-in prelude.
The `namespace Spec ... end Spec` block is byte-for-byte identical to `Spec.lean`, allowing
`lake comparator` (and the external Rust `nanoda` kernel) to check `Solution.lean` directly
against this file with a sub-100-line human audit surface.
-/

namespace Spec

/-- A 2D grid coordinate `(x, y)`. -/
abbrev Coord : Type := Nat × Nat

/-- 4-connected orthogonal grid adjacency (`|x₁ - x₂| + |y₁ - y₂| = 1`). -/
def Adj4 (p q : Coord) : Prop :=
  (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨
  (q.1 + 1 = p.1 ∧ p.2 = q.2) ∨
  (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨
  (p.1 = q.1 ∧ q.2 + 1 = p.2)

/-- A finite 2D rectangular labyrinth with decidable cell passability. -/
structure GridLabyrinth where
  width    : Nat
  height   : Nat
  passable : Coord → Bool

/-- Coordinate `p = (x, y)` lies strictly inside `width × height`. -/
def InBounds (g : GridLabyrinth) (p : Coord) : Prop :=
  p.1 < g.width ∧ p.2 < g.height

/-- Coordinate `p` is inside the grid and passable. -/
def IsOpen (g : GridLabyrinth) (p : Coord) : Prop :=
  InBounds g p ∧ g.passable p = true

/-- Reflexive-transitive 4-connected path reachability through open cells. -/
inductive Reachable (g : GridLabyrinth) (src : Coord) : Coord → Prop where
  | refl : IsOpen g src → Reachable g src src
  | step {p q : Coord} : Reachable g src p → Adj4 p q → IsOpen g q → Reachable g src q

/-- Passability predicate for the 24×24 benchmark labyrinth (576 cells = nine 64-bit limbs):
    - Even rows `y ∈ {0, 2, 4, 6, 8, 10}` are open horizontal corridors.
    - Odd rows `y ∈ {1, 3, 5, 7, 9}` have a single open connector alternating between
      `x = 23` and `x = 0`, forming a 148-step winding corridor from `(0, 0)` to `(0, 10)`.
    - Row `y = 11` is a solid barrier wall (`false` for every `x`).
    - Rows `y ∈ {12..23}` form a disconnected open lower vault containing `(23, 23)`. -/
def serpentinePassable (p : Coord) : Bool :=
  let (x, y) := p
  if y < 11 then
    if y % 2 == 0 then true
    else if y % 4 == 1 then x == 23
    else x == 0
  else if y == 11 then
    false
  else
    true

/-- Concrete 24×24 (576-cell) serpentine benchmark labyrinth. -/
def serpentine24 : GridLabyrinth where
  width    := 24
  height   := 24
  passable := serpentinePassable

end Spec

/-- Positive target: `(0, 10)` is reachable from `(0, 0)` via the 148-step winding corridor. -/
theorem serpentine_corridor_reachable :
    Spec.Reachable Spec.serpentine24 (0, 0) (0, 10) := sorry

/-- Negative target: `(23, 23)` is an open cell in the lower vault, yet unreachable from `(0, 0)`. -/
theorem serpentine_vault_unreachable :
    Spec.IsOpen Spec.serpentine24 (23, 23) ∧
    ¬ Spec.Reachable Spec.serpentine24 (0, 0) (23, 23) := sorry

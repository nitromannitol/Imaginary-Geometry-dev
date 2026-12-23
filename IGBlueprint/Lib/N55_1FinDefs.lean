import IGBlueprint.S55LevelsData
import IGBlueprint.Lib.N53_5FinDefs
import IGBlueprint.Lib.N38_6Fin
import IGBlueprint.Lib.N54_3Fin

/-!
# Node 55.1: exact whole-plane levels on the two counterflow banks: the statement and its steps

`Shared55_1` is the statement of the node; the text is the same on the shared main. The only open input is the second clause of 53.5, the law
of the projected and inverted strip path (`TraceLaw`).

Let `a`, `c` be the lower and the upper wall and `X` the strip path. The sheet `n` of a point `u` is `deck n u`. Each sheet in the closed band
`Bd a c` gives the visits of `X` there, so the visits of `exp u` by the projection are the sum over the finitely many sheets in the band.
`Ct a c j` is the contact of the upper wall with the lower wall `j` turns above it: its projection is the set of points with at least `j + 1`
sheets in the band.

The steps; each of them stands alone:
* `ChordStep`: the counts of visits of the critical chord.
* `NullStep`: a fixed null set of the real line has no double point of the chord.
* `ViewStep`: the counts of visits of the strip path on and between the walls (`Vw`), in both sections, with one projection.
* `ContactStep`: the contacts exist below the threshold and have the right dimension (52.1, 54.2, 54.3).
* `MissStep`: a point with at least two sheets in the band is visited once on each of them.
* `CountStep` (deterministic): the levels and the maximum from these facts.
* `MoveStep`: from the strip path to the law of the plane ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet)

/-- The statement of node 55.1. -/
def Shared55_1 : Prop := ∀ K ρ μ : ℝ, 4 < K → crit K < ρ → counterSpectrum K ρ μ

/-- The only clause of 53.5 which is used. -/
def TraceLaw : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → conicalTraceLaw K p (conicalPath K p)

/-- The closed band between the walls. -/
def Bd (a c : Passage) : Set ℂ := {u | u ∉ downSet a.pos ∧ u ∉ upSet c.pos}

/-- The points of the two walls. -/
def Wl (a c : Passage) : Set ℂ := range a.pos ∪ range c.pos

/-- The visits of a point of the logarithmic plane. -/
def Vs (X : Curve) (u : ℂ) : ℕ∞ := X.visits (packed u)

/-- The contact of the upper wall with the lower wall `j` turns above it. -/
def Ct (a c : Passage) (j : ℕ) : Set ℂ := range c.pos ∩ range (deck j ∘ a.pos)

/-- **The strip path on and between the walls.** -/
structure Vw (K : ℝ) (a c : Passage) (X : Curve) : Prop where
  str : N48_4Fin.Str a c
  off : ∀ u ∉ Bd a c, Vs X u = 0
  on : ∀ u ∈ Wl a c, 1 ≤ Vs X u
  two : ∀ u ∈ Wl a c, Vs X u ≤ 2
  all : ∀ u, Vs X u ≤ (intrinsicMax K : ℕ∞)
  touch : ∀ u ∈ range a.pos ∩ range c.pos, Vs X u ≤ 1
  cnt : {u ∈ Wl a c | 2 ≤ Vs X u}.Countable
  dbl : ∃ u ∈ Wl a c, 2 ≤ Vs X u
  tri : 8 ≤ K → ∃ u ∉ Wl a c, 3 ≤ Vs X u
  prj : ∀ (u : ℂ) (F : Finset ℤ), (∀ n ∉ F, Vs X (deck n u) = 0) →
    (X.map expPacked).visits (pt (Complex.exp u)) = ∑ n ∈ F, Vs X (deck n u)

/-- The walls of a field. -/
def wa (p : Seed) (g : PlaneField) : Passage := (wallLines p (sectorWalls p g)).1
def wc (p : Seed) (g : PlaneField) : Passage := (wallLines p (sectorWalls p g)).2

/-- The projected strip path. -/
def Pj (K : ℝ) (p : Seed) (g : PlaneField) : Curve := (conicalPath K p g).map expPacked

/-- **The contacts of the walls of different sheets.** -/
structure Cn (p : Seed) (a c : Passage) : Prop where
  none : ∀ j : ℕ, 1 ≤ j → 2 * lp p.q ≤ j * p.r - period p.q / 2 → Ct a c j = ∅
  some : ∀ j : ℕ, 1 ≤ j → j * p.r - period p.q / 2 < 2 * lp p.q → (Ct a c j).Nonempty
  dim : ∀ j : ℕ, 1 ≤ j → j * p.r - period p.q / 2 < 2 * lp p.q →
    dimH (Complex.exp '' Ct a c j) = ENNReal.ofReal (contactDimension p.q (j * p.r - period p.q / 2))

/-- **Each of several sheets is visited once.** -/
def Mis (a c : Passage) (Y : Curve) : Prop := ∀ (u : ℂ) (F : Finset ℤ), (∀ n, n ∈ F ↔ deck n u ∈ Bd a c) → 2 ≤ F.card →
  Y.visits (pt (Complex.exp u)) ≤ F.card

/-- **The visits of a critical chord.** -/
structure Cv (K : ℝ) (b : Curve) : Prop where
  chd : N48_4Fin.Chd b
  two : ∀ x : ℝ, b.visits (realPt x) ≤ 2
  all : ∀ z ∈ closure half, b.visits z ≤ (intrinsicMax K : ℕ∞)
  cnt : {x : ℝ | 2 ≤ b.visits (realPt x)}.Countable
  dbl : ∃ x : ℝ, x ≠ 0 ∧ 2 ≤ b.visits (realPt x)
  tri : 8 ≤ K → ∃ z ∈ half, 3 ≤ b.visits z

/-! ### The steps -/

/-- **Step 1.** -/
def ChordStep : Prop := ∀ K : ℝ, 4 < K → ∀ᵐ b ∂critical K, Cv K b

/-- **Step 2.** -/
def NullStep : Prop := ∀ (K : ℝ) (N : Set ℝ), 4 < K → volume N = 0 → ∀ᵐ b ∂critical K, ∀ x ∈ N, b.visits (realPt x) ≤ 1

/-- **Step 3.** -/
def ViewStep : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → ∀ᵐ x ∂wpField p.r,
  Vw K (wa p x.rep) (wc p x.rep) (conicalPath K p x.rep) ∧ Pj K p (sectorField p x) = Pj K p x.rep

/-- **Step 4.** -/
def ContactStep : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → period p.q / 2 < p.r →
  ∀ᵐ x ∂wpField p.r, Cn p (wa p x.rep) (wc p x.rep)

/-- **Step 5.** -/
def MissStep : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → period p.q / 2 < p.r → conicalTraceLaw K p (conicalPath K p) →
  ∀ᵐ x ∂wpField p.r, Mis (wa p x.rep) (wc p x.rep) (Pj K p x.rep)

/-- **Step 6.** -/
def CountStep : Prop := ∀ (K ρ : ℝ) (p : Seed) (a c : Passage) (X : Curve), 4 < K → crit K < ρ → p.q = dual K →
  p.r = (ρ + 2) * lam K → Vw K a c X → Cn p a c → Mis a c (X.map expPacked) →
    let J := bankJ K ρ
    let Y := X.map expPacked
    let A := Complex.exp '' Wl a c
    let E := Y.exactLevel A
    ((∀ j : ℕ, 2 ≤ j → j ≤ J → (E j).Nonempty ∧ dimH (E j) = ENNReal.ofReal (bankDimension K ρ j)) ∧
      (J = 1 → (E 2).Nonempty ∧ (E 2).Countable) ∧ ∀ z ∈ A, Y.visits (pt z) ≤ (↑(max J 2) : ℕ∞)) ∧
    Y.maxVisits (({pt 0, pole} : Region)ᶜ) (counterMax K ρ)

/-- **Step 7.** -/
def MoveStep : Prop := ∀ (K : ℝ) (p : Seed) (m : ℕ), p.sector K → conicalTraceLaw K p (conicalPath K p) →
  (∀ᵐ x ∂wpField p.r, (Pj K p x.rep).maxVisits (({pt 0, pole} : Region)ᶜ) m) →
    ∀ᵐ a ∂wpLaw K (p.r / lam K - 2) (-p.b / Real.sqrt K), planeMultiplicity a m

/-! ### The parameters -/

theorem lam_pos {K : ℝ} (hK : 4 < K) : 0 < lam K := div_pos Real.pi_pos (Real.sqrt_pos.2 (by linarith))

theorem lp_dual (K : ℝ) : lp (dual K) = lam K := by
  unfold lp dual
  rw [div_div_cancel₀ (by norm_num)]

theorem period_dual {K : ℝ} (hK : 4 < K) : period (dual K) / 2 = (K / 2 - 2) * lam K := by
  have h0 : 0 < K := by linarith
  have hs := Real.sqrt_pos.2 h0
  have h4 : Real.sqrt (16 / K) = 4 / Real.sqrt K := by
    rw [Real.sqrt_div (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h5 : Real.sqrt K ^ 2 = K := Real.sq_sqrt h0.le
  show 2 * π * (2 / Real.sqrt (16 / K) - Real.sqrt (16 / K) / 2) / 2 = (K / 2 - 2) * (π / Real.sqrt K)
  rw [h4]
  field_simp
  nlinarith [h5]

end IGBlueprint.Lib.N55_1Fin

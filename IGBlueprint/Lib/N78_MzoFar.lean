import IGBlueprint.Lib.N78_MzgTxt
import IGBlueprint.Lib.N78_MvcTxt

/-!
# Node 78.1, `cx_mass`: `FarStep`, the absolute integer of a run

A chart `φ` of a component of the complement of the record has a wall interval `(s', t')` with the argument `2πm` and, somewhere else, a run `(s, t)` along `L`, `Cn` or `Lh`, perhaps with contacts
with the walls. Then `m` and the order of the two intervals give the value on the run. These are the integers of `LandTie`, but the two intervals need not be next to each other.

**Which wall interval.** Beyond the landing point `y` of the line (`0 < y < φ x` or `φ x < y < 0`) the integer is another one: there `LandTie` itself has `m` and not `m - 1` (forward, before the wall, `0 < y`).
So the text asks for an inner wall (`Inner`): no real point of the three lines is between `0` and the wall interval. Off an edge with `EdgeOK` this holds (`inner_of_edge`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzo
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mzd

attribute [-instance] IGBlueprint.curveTopology

/-- The real point `x` is not beyond a real point of the three lines, seen from `0`. -/
def Inner (zm zh : ℂ) (k : Three) (x : ℝ) : Prop := ∀ y : ℝ, realPt y ∈ threeTrace zm zh k → (0 < y → x < y) ∧ (y < 0 → y < x)

/-- **The values on a run `(s, t)` along `c`**, a line of angle `θ`, seen from a wall interval `(s', t')` with the argument `2πm`. -/
def FarVals (q θ : ℝ) (g : ℂ → ℝ) (φ : ℂ → ℂ) (a : ℂ → ℝ) (c : Curve) (s' t' : ℝ) (m : ℤ) (s t : ℝ) : Prop :=
  ∀ τ, Along φ c τ s t →
    (StrictMonoOn τ (Ioo s t) →
      (t' ≤ s → HasVal q g φ a s t (-lam q - θ * chi q - 2 * π * chi q * (m : ℝ))) ∧
      (t ≤ s' → HasVal q g φ a s t (-lam q - θ * chi q - 2 * π * chi q * ((m : ℝ) - 1)))) ∧
    (StrictAntiOn τ (Ioo s t) →
      (t' ≤ s → HasVal q g φ a s t (lam q - θ * chi q - 2 * π * chi q * ((m : ℝ) + 1))) ∧
      (t ≤ s' → HasVal q g φ a s t (lam q - θ * chi q - 2 * π * chi q * (m : ℝ))))

/-- **Open** (law, one field). The absolute integer of a run along `L`, `Cn` or `Lh`. The two conditions on the field are those of `joinedH`. -/
def FarStep : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H → ∀ Cn : HField → Curve,
  Continued' p j σ zm zh Cn → ∀ S : Stop, S.good → ∀ g, RecValued p j σ zm zh Cn S g →
    ∀ᵐ h ∂(movingWord p j).field p.q, N78_Myu.Joined (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) zm 0 h) →
      (∃ y : ℝ, GapLands zh (seedLine p.q (movingWord p j) zh (turn p j σ) h) y) →
      let r := record p j σ zm zh Cn S h
      ∀ φ a, IsChart (recSet zm zh r) φ a → ∀ (s' t' : ℝ) (m : ℤ), s' < t' → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s' t') → OnWall φ a s' t' m →
        (∀ x ∈ Ioo s' t', Inner zm zh r.1 (φ x).re) → ∀ s t : ℝ, s < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) →
          FarVals p.q 0 (g r) φ a (Ray.limitPath hWin zm r.1.1) s' t' m s t ∧ FarVals p.q 0 (g r) φ a r.1.2.1 s' t' m s t ∧
            FarVals p.q (turn p j σ) (g r) φ a (Ray.limitPath hWin zh r.1.2.2) s' t' m s t

/-- Off the edge the walls are inner walls. -/
theorem inner_of_edge {zm zh : ℂ} {k : Three} {E : Set Sph} (hE : EdgeOK zm zh k E) {x : ℝ} (hx : realPt x ∉ E) : Inner zm zh k x := fun y hy =>
  ⟨fun h0 => not_le.1 fun h => hx (hE.2.2 y x (hE.1 hy) (.inl ⟨h0, h⟩)), fun h0 => not_le.1 fun h => hx (hE.2.2 y x (hE.1 hy) (.inr ⟨h, h0⟩))⟩

end IGBlueprint.Lib.N78_Mzo

import IGBlueprint.Lib.N72_7FinAbsDefs

/-!
# Node 72.7, `AboveStep`: the parts for times near the collision

`AbvSideN`, `AbvTurnN`, `AbsBankN` are `AbvSide`, `AbvTurn`, `AbsBank` with one change: the time `v` of the cut can be taken after any given time `v₀` before the collision `T`
(`AbvSideN`, `AbsBankN`), and is used only after some time `v₀` before `T` (`AbvTurnN`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (passageField Calibrated mE)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri)

/-- `AbvSide` with a cut as late as one likes. -/
def AbvSideN : Prop := ∀ p, Fit p → crit p.K < p.c → ∃ A : Set HField, (∀ᵐ G ∂(flat p).law, G ∈ A) ∧
  ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) →
    ∀ d : ConeCollision, Cur p S x d → ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∀ v₀ < T p x.1, ∃ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap), v₀ < v ∧ (v : ℝ≥0) < T p x.1 ∧ Near p x v y ρ f ∧
        Lands p x v y ρ f d.lap.start ∧
        ∀ a, Lift H (localCoord f) a → boundaryValue (passageField p x f a) (Ioo (-(1 / 2)) (1 / 2)) (beta p) →
          ∀ G ∈ A, restrictField cap G = restrictField cap (passageField p x f a) →
            (wlk p G).Simple ∧ halfChord (wlk p G) ∧ ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, ∃ q w : ℝ, 0 ≤ q ∧ q < w ∧ w ≤ 1 ∧
              ((wlk p G).part q w).trace ⊆ pt '' Metric.ball 0 (1 / 4) ∧ ((wlk p G).part q w).map f = (banks p x .left).part l r

/-- `AbvTurn` for late cuts. -/
def AbvTurnN : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∃ v₀ < T p x.1, ∀ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap), v₀ < v → (v : ℝ≥0) < T p x.1 → Near p x v y ρ f → Lands p x v y ρ f d.lap.start →
        ∃ a, Lift H (localCoord f) a ∧ boundaryValue (passageField p x f a) (Ioo (-(1 / 2)) (1 / 2)) (beta p) ∧
          ∀ R : Curve, R.Simple → halfChord R → ∀ l ∈ Ioo (0 : ℝ) t, ∀ r ∈ Ioo t 1, ∀ q w : ℝ, 0 ≤ q → q < w → w ≤ 1 →
            (R.part q w).map f = (banks p x .left).part l r → Calibrated f a (banks p x .left) R (Ioo l r) (Ioo q w)

/-- `AbsBank` with a cut as late as one likes. -/
def AbsBankN : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∀ v₀ < T p x.1, ∃ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap) (s : ℝ≥0), v₀ < v ∧ (v : ℝ≥0) < T p x.1 ∧ ρ < 1 ∧ Near p x v y ρ f ∧ Beyond p x v y ρ ∧ Lands p x v y ρ f d.lap.start ∧
        Alive x v y ρ s ∧ ∀ (w : Word) (τ : ℝ) (g : HField), w.legal → Clean p w ρ τ → Starts p.K x v y τ s w g → ∀ L R' : Curve, Tri L R' (crd p.K w g) →
          ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, ∃ c ∈ Ioc (0 : ℝ) 1,
            (L.part 0 c).trace ⊆ kh ρ τ '' (pt '' Metric.ball 0 (1 / 8) ∩ closure half) ∧
              ∀ R : Curve, R.Simple → halfChord R → ∀ σ ∈ Ioc (0 : ℝ) 1, (R.part 0 σ).trace ⊆ pt '' Metric.ball 0 (1 / 4) →
                (R.part 0 σ).map (kh ρ τ) = L.part 0 c → ∃ q ∈ Ico (0 : ℝ) σ, (R.part q σ).map f = (banks p x .left).part l r

end IGBlueprint.Lib.N72_7Fin

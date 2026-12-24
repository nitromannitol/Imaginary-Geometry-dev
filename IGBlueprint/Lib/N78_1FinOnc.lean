import IGBlueprint.Lib.N78_1FinObs
import IGBlueprint.Lib.N78_SexOpg

/-! Node 78.1: `OnceStep` from `N78_SexOpg.openPointStep_generic`, so that `cuts` has no open part. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- `SingleTips` at the levels of the cuts. -/
theorem tip_level {P : Measure DirectedPair} {u : ℝ} (hu : SingleTips P u) (k : ℕ) : ∀ᵐ x ∂P, singleTip x.1 (u - (k : ℝ)) :=
  hu.mono fun x h => by
    have h1 := (h (-(k : ℚ))).1
    push_cast at h1
    simpa only [sub_eq_add_neg] using h1

/-- **`OnceStep`.** -/
theorem onceStep : OnceStep := by
  intro p P hp hP u hu k
  obtain ⟨Z, hZm, hZ⟩ := Lib.N78_SexOpg.openPointStep_generic hp hP (u - (k : ℝ)) (tip_level hu k)
  have h1 := Lib.N78_SexDbl.doublePointStep p P hp hP Z hZm (hZ.mono fun x hx => hx.1)
  filter_upwards [hZ, h1] with x h2 h3 I hI
  rw [h2.2 I hI]; exact h3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- **E4, the cuts**, in the words of `MovingLaw.lean`. -/
theorem cuts (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (hg : GoodOn p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      (∀ k : ℕ, stubHull (orderedPrefix (S.X ω).1 (u - (k : ℝ))) ⊆ (obs e δ (S.X ω) (S.Γ ω)).region →
        CutGood (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ))) ∧
      ∀ D : ℝ, stubHull (orderedPrefix (S.X ω).1 (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))) ⊆
          (obs e δ (S.X ω) (S.Γ ω)).region ∧
        D < (cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))).modulus :=
  cuts_of_once p P hp hP u hu (onceStep p P hp hP u hu) δ hm hg J hJ e S

end IGBlueprint.E3

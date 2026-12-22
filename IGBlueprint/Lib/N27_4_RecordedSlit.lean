import IGBlueprint.Lib.N27_4_WindowTip
import IGBlueprint.Lib.N27_4_RecordEvent
import IGBlueprint.Lib.N37_3Gm

/-! The inverse slit map is recorded by the window (Node 27.4, card 122). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem recorded_slit {P : Measure HField} [IsProbabilityMeasure P]
    {A : HField → Window} {S : HField → Stage} {s : ℝ≥0} (hs : 0 < s)
    (ha : Measurable A) (hm : Measurable S)
    (hg : ∀ᵐ h ∂P, InnerStage (S h) ∧ points (A h) = H \ (S h).track s) :
    ∃ F : HField → ℂ → ℂ, Measurable F ∧
      (∀ᵐ h ∂P, EqOn (F h) ((S h).unzip s) H) ∧
      ∀ (Z : Type) [MeasurableSpace Z] (R : HField → Z) (p : Z → Window),
        Measurable p → (∀ h, A h = p (R h)) → Recorded P (readSigma P R) F := by
  let N : Set HField := {h | ¬ (InnerStage (S h) ∧ points (A h) = H \ (S h).track s)}
  have hN : P (toMeasurable P N) = 0 := by
    rw [measure_toMeasurable]
    exact hg
  let E : Set HField := (toMeasurable P N)ᶜ
  have hE : MeasurableSet E := (measurableSet_toMeasurable P N).compl
  have he : ∀ᵐ h ∂P, h ∈ E := measure_eq_zero_iff_ae_notMem.1 hN
  have hq : ∀ h ∈ E, InnerStage (S h) ∧ points (A h) = H \ (S h).track s := fun h hh => by
    by_contra h1
    exact hh (subset_toMeasurable P N h1)
  obtain ⟨h₀, hh₀⟩ := he.exists
  classical
  let G : HField → Stage := fun h => if h ∈ E then S h else S h₀
  have hG : Measurable G := Measurable.ite hE hm measurable_const
  have hGi : ∀ h, InnerStage (G h) := fun h => by
    by_cases h1 : h ∈ E
    · rw [show G h = S h from if_pos h1]
      exact (hq h h1).1
    · rw [show G h = S h₀ from if_neg h1]
      exact (hq h₀ hh₀).1
  let F : HField → ℂ → ℂ := fun h z => if z ∈ H then (G h).unzip s z else 0
  have hF : Measurable F := measurable_pi_iff.2 fun z => by
    by_cases hz : z ∈ H
    · have e : (fun h => F h z) = fun h => (G h).unzip s z := funext fun h => if_pos hz
      rw [e]
      exact N37_3Gm.measurable_unzip_fixed hG (fun h => (hGi h).2.1) (fun h => (hGi h).2.2.1) s hz
    · have e : (fun h => F h z) = fun _ => 0 := funext fun h => if_neg hz
      rw [e]
      exact measurable_const
  have hFE : ∀ h ∈ E, EqOn (F h) ((S h).unzip s) H := fun h hh z hz => by
    change (if z ∈ H then (G h).unzip s z else 0) = _
    rw [if_pos hz, show G h = S h from if_pos hh]
  refine ⟨F, hF, he.mono hFE, fun Z _ R p hp hr => ?_⟩
  refine recorded_by_window ha hF he (fun x hx y hy hxy => ?_) R p hp hr
  have h1 : H \ (S x).track s = H \ (S y).track s := by
    rw [← (hq x hx).2, ← (hq y hy).2, hxy]
  have h2 := (window_tip (hq x hx).1 (hq y hy).1 hs h1).2.2.2
  funext z
  by_cases hz : z ∈ H
  · rw [hFE x hx hz, hFE y hy hz]
    exact h2 hz
  · change (if z ∈ H then (G x).unzip s z else 0) = if z ∈ H then (G y).unzip s z else 0
    rw [if_neg hz, if_neg hz]

end IGBlueprint.Lib.N27_4

import IGBlueprint.Lib.N27_4_FirstZero
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_4_ReturnCompact
import IGBlueprint.Lib.N27_4_ImageDistance

/-!
# Node 27.4: the first hit of a random compact image is measurable
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem measurable_compactClock {Ω : Type} [MeasurableSpace Ω]
    {G : Set Ω} (hG : MeasurableSet G) {a : Ω → Curve} (ha : Measurable a)
    {f : Ω → ℂ → ℂ} (hm : ∀ z ∈ H, Measurable (G.indicator fun ω => f ω z))
    (hc : ∀ ω ∈ G, ContinuousOn (f ω) H) {C : Set ℂ} (hC : C ⊆ H) (r : ℚ) :
    ∃ T : Ω → ℝ, Measurable T ∧
      (∀ ω ∈ G, T ω = compactClock C r (a ω) (f ω)) ∧
      ∀ x ∈ G, ∀ y ∈ G, a x = a y → EqOn (f x) (f y) H → T x = T y := by
  let F : Ω → ℂ → ℂ := fun ω z => G.indicator (fun x => f x z) ω
  have hF : ∀ ω ∈ G, F ω = f ω := fun ω hω => funext fun z =>
    indicator_of_mem (f := fun x => f x z) hω
  have hF0 : ∀ ω, ω ∉ G → F ω = fun _ => 0 := fun ω hω => funext fun z =>
    indicator_of_notMem (f := fun x => f x z) hω
  have hFc : ∀ ω, ContinuousOn (F ω) C := fun ω => by
    by_cases hω : ω ∈ G
    · rw [hF ω hω]
      exact (hc ω hω).mono hC
    · rw [hF0 ω hω]
      exact continuousOn_const
  have hT : ∀ ω ∈ G, compactClock C r (a ω) (F ω) = compactClock C r (a ω) (f ω) :=
    fun ω hω => by rw [hF ω hω]
  refine ⟨fun ω => compactClock C r (a ω) (F ω), ?_, hT, fun x hx y hy hxy he => ?_⟩
  · refine measurable_firstZero_comp (f := fun ω q => infDist (value ((a ω).run q)) (F ω '' C))
      (fun q => ?_) r
    exact measurable_infDist_image (fun z hz => hm z (hC hz)) hFc
      (N1_1.measurable_value.comp ((N1_1.measurable_run q).comp ha))
  · change compactClock C r (a x) (F x) = compactClock C r (a y) (F y)
    rw [hT x hx, hT y hy, hxy]
    unfold compactClock
    rw [image_congr (he.mono hC)]

end IGBlueprint.Lib.N27_4

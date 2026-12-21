import IGBlueprint.Lib.N22_1CollarTestSplit
import IGBlueprint.Lib.N22_1ObservedGaussianAdd
import IGBlueprint.Lib.N22_1CutCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 LQGMetric InteractingSLE.GFF

/-- Common scalar readers for tests avoiding the unwanted side extend
to all tests in a larger retained window. The removed part of each
test belongs to the observed collar and is added back exactly. -/
theorem common_scalar_reader_of_split {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {U A Y C : Window}
    (hAU : A≤U) (hYU : Y≤U)
    {H : Ω→Fld Y} {G : Ξ→Fld Y} {F : Ω→Fld U} {L : Ξ→Fld U}
    (hH : Measurable H) (hG : Measurable G) (hF : Measurable F) (hL : Measurable L)
    (hHF : ∀ x,H x=restrictDist Y (F x)) (hGL : ∀ x,G x=restrictDist Y (L x))
    [SigmaFinite (P.map H)] [SigmaFinite (Q.map G)]
    (hGeo : points A∩closure (points C)⊆points Y)
    (hRead : ∀ φ : Test U,Disjoint (tsupport φ) (points C)→
      ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P H (fun x=>F x φ) (fun y=>gaussianReal (r y) v) ∧
      Given Q G (fun x=>L x φ) (fun y=>gaussianReal (r y) v)) :
    ∀ φ : Test A,∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P H (fun x=>restrictDist A (F x) φ) (fun y=>gaussianReal (r y) v) ∧
      Given Q G (fun x=>restrictDist A (L x) φ) (fun y=>gaussianReal (r y) v) := by
  intro φ
  let ψ := testIncl A U φ
  have hψ : tsupport ψ∩closure (points C)⊆points Y := by
    rw [coe_testIncl hAU]
    exact (inter_subset_inter_left _ φ.tsupport_subset).trans hGeo
  obtain ⟨f,g,hfg,hf,_⟩ := split_test_at_collar hYU ψ hψ
  obtain ⟨r,v,hr,hP,hQ⟩ := hRead f hf
  have hP' := given_gaussian_add_observed hH ((measurable_distOn_apply f).comp hF)
    hr (measurable_distOn_apply g) hP
  have hQ' := given_gaussian_add_observed hG ((measurable_distOn_apply f).comp hL)
    hr (measurable_distOn_apply g) hQ
  have hFP : (fun x=>restrictDist A (F x) φ)=fun x=>F x f+H x g := by
    funext x
    rw [restrictDist_apply,show testIncl A U φ=ψ from rfl,hfg,map_add,hHF,restrictDist_apply]
  have hLQ : (fun x=>restrictDist A (L x) φ)=fun x=>L x f+G x g := by
    funext x
    rw [restrictDist_apply,show testIncl A U φ=ψ from rfl,hfg,map_add,hGL,restrictDist_apply]
  refine ⟨fun y=>r y+y g,v,hr.add (measurable_distOn_apply g),?_,?_⟩
  · rw [hFP]
    exact hP'
  · rw [hLQ]
    exact hQ'

end IGBlueprint.Lib.N22_1

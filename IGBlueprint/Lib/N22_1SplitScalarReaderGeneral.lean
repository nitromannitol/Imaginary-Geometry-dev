import IGBlueprint.Lib.N22_1CollarTestSplit
import IGBlueprint.Lib.N22_1ObservedGaussianAdd
import IGBlueprint.Lib.N22_1CutCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 LQGMetric InteractingSLE.GFF

/-- Common scalar readers for tests avoiding the unwanted side extend
to all tests in a larger retained window. The removed part of each
test belongs to the observed collar and is added back exactly. -/
theorem common_scalar_reader_of_split {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {U V A Y C : Window}
    (hAU : A≤U) (hAV : A≤V) (hYU : Y≤U) (hYV : Y≤V)
    {H : Ω→Fld Y} {G : Ξ→Fld Y} {F : Ω→Fld U} {L : Ξ→Fld V}
    (hH : Measurable H) (hG : Measurable G) (hF : Measurable F) (hL : Measurable L)
    (hHF : ∀ x,H x=restrictDist Y (F x)) (hGL : ∀ x,G x=restrictDist Y (L x))
    [SigmaFinite (P.map H)] [SigmaFinite (Q.map G)]
    (hGeo : points A∩closure (points C)⊆points Y)
    (hRead : ∀ φ : Test A,Disjoint (tsupport φ) (points C)→
      ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P H (fun x=>F x (testIncl A U φ)) (fun y=>gaussianReal (r y) v) ∧
      Given Q G (fun x=>L x (testIncl A V φ)) (fun y=>gaussianReal (r y) v)) :
    ∀ φ : Test A,∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P H (fun x=>restrictDist A (F x) φ) (fun y=>gaussianReal (r y) v) ∧
      Given Q G (fun x=>restrictDist A (L x) φ) (fun y=>gaussianReal (r y) v) := by
  intro φ
  have hφ : tsupport φ∩closure (points C)⊆points Y :=
    (inter_subset_inter_left _ φ.tsupport_subset).trans hGeo
  -- Split in the union window. Its two inclusion maps preserve all
  -- tested values under the original restrictions.
  let W := U⊔V
  have hAW : A≤W := hAU.trans le_sup_left
  have hYW : Y≤W := hYU.trans le_sup_left
  let ψ := testIncl A W φ
  have hψ : tsupport ψ∩closure (points C)⊆points Y := by
    rw [coe_testIncl hAW]
    exact hφ
  obtain ⟨f,g,hfg,hf,hfs⟩ := split_test_at_collar hYW ψ hψ
  have hfA : tsupport f⊆points A := hfs.trans (by rw [coe_testIncl hAW]; exact φ.tsupport_subset)
  let fA : Test A := ⟨f,f.contDiff,f.hasCompactSupport,hfA⟩
  obtain ⟨r,v,hr,hP,hQ⟩ := hRead fA (by exact hf)
  have hP' := given_gaussian_add_observed hH ((measurable_distOn_apply (testIncl A U fA)).comp hF)
    hr (measurable_distOn_apply g) hP
  have hQ' := given_gaussian_add_observed hG ((measurable_distOn_apply (testIncl A V fA)).comp hL)
    hr (measurable_distOn_apply g) hQ
  have htestU : testIncl A U φ=testIncl A U fA+testIncl Y U g := by
    ext z
    have he := congrArg (fun k : Test W=>k z) hfg
    rw [show (testIncl A U φ) z=φ z from congrFun (coe_testIncl hAU φ) z]
    change φ z=(testIncl A U fA) z+(testIncl Y U g) z
    rw [show (testIncl A U fA) z=fA z from congrFun (coe_testIncl hAU fA) z,show (testIncl Y U g) z=g z from congrFun (coe_testIncl hYU g) z]
    change φ z=f z+g z
    simpa [ψ,coe_testIncl hAW,coe_testIncl hYW] using he
  have htestV : testIncl A V φ=testIncl A V fA+testIncl Y V g := by
    ext z
    have he := congrArg (fun k : Test W=>k z) hfg
    rw [show (testIncl A V φ) z=φ z from congrFun (coe_testIncl hAV φ) z]
    change φ z=(testIncl A V fA) z+(testIncl Y V g) z
    rw [show (testIncl A V fA) z=fA z from congrFun (coe_testIncl hAV fA) z,show (testIncl Y V g) z=g z from congrFun (coe_testIncl hYV g) z]
    change φ z=f z+g z
    simpa [ψ,coe_testIncl hAW,coe_testIncl hYW] using he
  have hFP : (fun x=>restrictDist A (F x) φ)=fun x=>F x (testIncl A U fA)+H x g := by
    funext x
    rw [restrictDist_apply,htestU,map_add,hHF,restrictDist_apply]
  have hLQ : (fun x=>restrictDist A (L x) φ)=fun x=>L x (testIncl A V fA)+G x g := by
    funext x
    rw [restrictDist_apply,htestV,map_add,hGL,restrictDist_apply]
  refine ⟨fun y=>r y+y g,v,hr.add (measurable_distOn_apply g),?_,?_⟩
  · rw [hFP]
    exact hP'
  · rw [hLQ]
    exact hQ'

end IGBlueprint.Lib.N22_1

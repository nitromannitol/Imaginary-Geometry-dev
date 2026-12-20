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
theorem common_retained_scalar_reader_of_split {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {U V E A Y C : Window}
    (hEU : E≤U) (hEV : E≤V) (hAU : A≤U) (hAV : A≤V) (hYA : Y≤A)
    {H : Ω→Fld A} {G : Ξ→Fld A} {F : Ω→Fld U} {L : Ξ→Fld V}
    (hH : Measurable H) (hG : Measurable G) (hF : Measurable F) (hL : Measurable L)
    (hHF : ∀ x,H x=restrictDist A (F x)) (hGL : ∀ x,G x=restrictDist A (L x))
    [SigmaFinite (P.map H)] [SigmaFinite (Q.map G)]
    (hGeo : points E∩closure (points C)⊆points Y)
    (hRead : ∀ φ : Test E,Disjoint (tsupport φ) (points C)→
      ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P H (fun x=>F x (testIncl E U φ)) (fun y=>gaussianReal (r (restrictDist Y y)) v) ∧
      Given Q G (fun x=>L x (testIncl E V φ)) (fun y=>gaussianReal (r (restrictDist Y y)) v)) :
    ∀ φ : Test E,∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P H (fun x=>restrictDist E (F x) φ) (fun y=>gaussianReal (r (restrictDist Y y)) v) ∧
      Given Q G (fun x=>restrictDist E (L x) φ) (fun y=>gaussianReal (r (restrictDist Y y)) v) := by
  have hYU := hYA.trans hAU
  have hYV := hYA.trans hAV
  intro φ
  have hφ : tsupport φ∩closure (points C)⊆points Y :=
    (inter_subset_inter_left _ φ.tsupport_subset).trans hGeo
  -- Split in the union window. Its two inclusion maps preserve all
  -- tested values under the original restrictions.
  let W := U⊔V
  have hAW : E≤W := hEU.trans le_sup_left
  have hYW : Y≤W := hYU.trans le_sup_left
  let ψ := testIncl E W φ
  have hψ : tsupport ψ∩closure (points C)⊆points Y := by
    rw [coe_testIncl hAW]
    exact hφ
  obtain ⟨f,g,hfg,hf,hfs⟩ := split_test_at_collar hYW ψ hψ
  have hfA : tsupport f⊆points E := hfs.trans (by rw [coe_testIncl hAW]; exact φ.tsupport_subset)
  let fA : Test E := ⟨f,f.contDiff,f.hasCompactSupport,hfA⟩
  obtain ⟨r,v,hr,hP,hQ⟩ := hRead fA (by exact hf)
  have hP' := given_gaussian_add_observed hH ((measurable_distOn_apply (testIncl E U fA)).comp hF)
    (hr.comp (measurable_restrictDist Y)) ((measurable_distOn_apply g).comp (measurable_restrictDist Y)) hP
  have hQ' := given_gaussian_add_observed hG ((measurable_distOn_apply (testIncl E V fA)).comp hL)
    (hr.comp (measurable_restrictDist Y)) ((measurable_distOn_apply g).comp (measurable_restrictDist Y)) hQ
  have htestU : testIncl E U φ=testIncl E U fA+testIncl Y U g := by
    ext z
    have he := congrArg (fun k : Test W=>k z) hfg
    rw [show (testIncl E U φ) z=φ z from congrFun (coe_testIncl hEU φ) z]
    change φ z=(testIncl E U fA) z+(testIncl Y U g) z
    rw [show (testIncl E U fA) z=fA z from congrFun (coe_testIncl hEU fA) z,show (testIncl Y U g) z=g z from congrFun (coe_testIncl hYU g) z]
    change φ z=f z+g z
    simpa [ψ,coe_testIncl hAW,coe_testIncl hYW] using he
  have htestV : testIncl E V φ=testIncl E V fA+testIncl Y V g := by
    ext z
    have he := congrArg (fun k : Test W=>k z) hfg
    rw [show (testIncl E V φ) z=φ z from congrFun (coe_testIncl hEV φ) z]
    change φ z=(testIncl E V fA) z+(testIncl Y V g) z
    rw [show (testIncl E V fA) z=fA z from congrFun (coe_testIncl hEV fA) z,show (testIncl Y V g) z=g z from congrFun (coe_testIncl hYV g) z]
    change φ z=f z+g z
    simpa [ψ,coe_testIncl hAW,coe_testIncl hYW] using he
  have hFP : (fun x=>restrictDist E (F x) φ)=fun x=>F x (testIncl E U fA)+restrictDist Y (H x) g := by
    funext x
    rw [restrictDist_apply,htestU,map_add,hHF,N25_2.restrictDist_restrictDist hYA hAU,restrictDist_apply]
  have hLQ : (fun x=>restrictDist E (L x) φ)=fun x=>L x (testIncl E V fA)+restrictDist Y (G x) g := by
    funext x
    rw [restrictDist_apply,htestV,map_add,hGL,N25_2.restrictDist_restrictDist hYA hAV,restrictDist_apply]
  refine ⟨fun y=>r y+y g,v,hr.add (measurable_distOn_apply g),?_,?_⟩
  · rw [hFP]
    exact hP'
  · rw [hLQ]
    exact hQ'

end IGBlueprint.Lib.N22_1

import IGBlueprint.Lib.N22_1CommonFieldGiven
import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF

/-- If the conditional scalar law depends only on a coarser observation,
it remains its conditional law when only that observation is retained. -/
theorem given_factor_observation {Ω A Y X : Type}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} {H : Ω→A} {F : Ω→X} (hH : Measurable H)
    (r : A→Y) (hr : Measurable r) {K : Y→Measure X} (hK : Measurable K)
    (hProb : ∀ y,IsProbabilityMeasure (K y))
    (h : Given P H F (K∘r)) : Given P (r∘H) F K := by
  refine ⟨(hr.comp hH).aemeasurable,h.2.1,hK.aemeasurable,ae_of_all _ hProb,?_⟩
  intro A B hA hB
  exact h.2.2.2.2 (r ⁻¹' A) B (hr hA) hB

/-- A baseline exterior kernel conditioned on the collar is also the
conditional exterior kernel given a possibly singular retained field.
Only equivalence of the collar marginals is used. -/
theorem exterior_given_of_collar_readers {Ω Ξ A Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A] [MeasurableSpace Y]
    {P : Measure Ω} {Q : Measure Ξ} {E : Window}
    {H : Ω→A} {G : Ξ→A} (hH : Measurable H) (hG : Measurable G)
    (r : A→Y) (hr : Measurable r)
    {F : Ω→Fld E} {L : Ξ→Fld E} (hF : Measurable F) (hL : Measurable L)
    [SigmaFinite (P.map (r∘H))] [SigmaFinite (Q.map G)]
    (hAC : Q.map (r∘G)≪P.map (r∘H))
    (K : Kernel Y (Fld E)) [IsMarkovKernel K] (hK : Given P (r∘H) F K)
    (hShared : ∀ c : CoordJ,∃ k : Y→ℝ,∃ v : ℝ≥0,Measurable k ∧
      Given P H (fun x=>F x (comb E c)) (fun a=>gaussianReal (k (r a)) v) ∧
      Given Q G (fun x=>L x (comb E c)) (fun a=>gaussianReal (k (r a)) v)) :
    Given Q G L (K.comap r hr) := by
  obtain ⟨N,hN,hNG⟩ := exists_sigmaFinite_given (P:=Q) hG hL
  letI := hN
  have hEq (c : CoordJ) : ∀ᵐ a∂Q.map G,
      (N a).map (fun T=>T (comb E c))=(K (r a)).map (fun T=>T (comb E c)) := by
    obtain ⟨k,v,hk,hP,hQ⟩ := hShared c
    have hgm : Measurable (fun y=>gaussianReal (k y) v) :=
      measurable_gaussianReal.comp (hk.prodMk measurable_const)
    have hP' := given_factor_observation hH r hr hgm (fun _=>inferInstance) hP
    have heP := given_eval_kernel_eq_sigmaFinite (hr.comp hH) hF K hK (comb E c) hk hP'
    have heQ := given_eval_kernel_eq_sigmaFinite hG hL N hNG (comb E c) (hk.comp hr) hQ
    have heP' := hAC.ae_le heP
    rw [←Measure.map_map hr hG] at heP'
    have hKM : Measurable (fun y=>(K y).map (fun T=>T (comb E c))) := by
      convert (K.map (fun T=>T (comb E c))).measurable using 1
      funext y
      exact (Kernel.map_apply K (measurable_distOn_apply _) y).symm
    have hm := measurableSet_eq_fun hKM hgm
    have heP'' := (ae_map_iff hr.aemeasurable hm).1 heP'
    filter_upwards [heQ,heP''] with a ha hb
    exact ha.trans hb.symm
  have hAll : ∀ᵐ a∂Q.map G,N a=(K.comap r hr) a := by
    filter_upwards [ae_all_iff.2 hEq] with a ha
    apply fld_measure_eq_of_comb_char
    intro c
    have hm : Measurable (fun x : ℝ=>cis x) := N21_2.continuous_cis.measurable
    have h := congrArg (fun ν : Measure ℝ=>∫ x,cis x∂ν) (ha c)
    rw [integral_map (measurable_distOn_apply _).aemeasurable hm.aestronglyMeasurable,
      integral_map (measurable_distOn_apply _).aemeasurable hm.aestronglyMeasurable] at h
    exact h
  exact N20_0.given_kernel_congr hNG hAll

end IGBlueprint.Lib.N22_1

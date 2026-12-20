import IGBlueprint.Lib.N22_1IntensityConvolution
import IGBlueprint.Laws

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A Gaussian with positive fixed variance has uniformly positive mass
on a fixed interval when its mean ranges over any compact interval. -/
theorem gaussian_interval_lower {v : ℝ≥0} (hv : v≠0) (R : ℝ) (hR : 0≤R) :
    ∃ c : ℝ≥0∞,0<c ∧ ∀ x∈Icc (-R) R,c≤gaussianReal x v (Icc (0:ℝ) 1) := by
  let f (z : ℝ×ℝ) := gaussianPDFReal z.1 v z.2
  have hf : Continuous f := by
    unfold f gaussianPDFReal
    fun_prop
  have hK : IsCompact (Icc (-R) R ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (-R) R ×ˢ Icc (0:ℝ) 1).Nonempty := ⟨(0,0),⟨by linarith, hR⟩,by norm_num⟩
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  let c := ENNReal.ofReal (f z)
  have hc : 0<c := ENNReal.ofReal_pos.2 (gaussianPDFReal_pos _ _ _ hv)
  refine ⟨c,hc,?_⟩
  intro x hx
  rw [gaussianReal_of_var_ne_zero _ hv,withDensity_apply _ measurableSet_Icc]
  have he : ∫⁻ y in Icc (0:ℝ) 1,c∂volume=c := by
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    simp
  rw [←he]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact ENNReal.ofReal_le_ofReal (hmin (show (x,y)∈Icc (-R) R ×ˢ Icc (0:ℝ) 1 from ⟨hx,hy⟩))

/-- A real Gaussian conditional reading with Lebesgue marginal forces
Lebesgue intensity of its conditional center. Sigma-finiteness of the
center law follows from the conditional Gaussian reading itself. -/
theorem center_intensity_of_gaussian {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {N F : Ω→ℝ} (hN : Measurable N) (hF : Measurable F) {v : ℝ≥0} (hv : v≠0)
    (hGiven : Given P N F (fun n=>gaussianReal n v)) (hLaw : P.map F=volume) : P.map N=volume := by
  let ν := P.map N
  have hfinite (n : ℕ) : ν (Icc (-(n:ℝ)) n)<⊤ := by
    obtain ⟨c,hc,hcB⟩ := gaussian_interval_lower hv (n:ℝ) (Nat.cast_nonneg n)
    let A := Icc (-(n:ℝ)) n
    let B := Icc (0:ℝ) 1
    have hA : MeasurableSet A := measurableSet_Icc
    have hB : MeasurableSet B := measurableSet_Icc
    have he : c*ν A≤P {ω|N ω∈A ∧ F ω∈B} := by
      rw [hGiven.2.2.2.2 A B hA hB,Measure.map_apply hN hA]
      rw [←show (∫⁻ _ in N ⁻¹' A,c∂P)=c*P (N ⁻¹' A) by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hN hA)] with x hx
      exact hcB (N x) hx
    have hb : P {ω|N ω∈A ∧ F ω∈B}≤volume B := by
      rw [←hLaw,Measure.map_apply hF hB]
      exact measure_mono fun x hx=>hx.2
    by_contra! hn
    rw [top_le_iff.mp hn,ENNReal.mul_top (ne_of_gt hc)] at he
    have hBfin : volume B<⊤ := by dsimp [B];rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top
    exact (not_le_of_gt hBfin) (he.trans hb)
  haveI : SigmaFinite ν := Measure.sigmaFinite_of_countable (countable_range (fun n : ℕ=>Icc (-(n:ℝ)) n))
    (by rintro _ ⟨n,rfl⟩;exact hfinite n) (by
      rw [sUnion_range]
      ext x
      simp only [mem_iUnion,mem_Icc,mem_univ,iff_true]
      obtain ⟨n,hn⟩ := exists_nat_gt |x|
      exact ⟨n,by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩)
  apply intensity_eq_volume_of_gaussian_convolution hv
  ext B hB
  rw [Measure.map_apply measurable_add hB,Measure.prod_apply (measurable_add hB)]
  have he (n : ℝ) : gaussianReal 0 v (Prod.mk n ⁻¹' ((fun z : ℝ×ℝ=>z.1+z.2) ⁻¹' B))=gaussianReal n v B := by
    have h := congrArg (fun μ : Measure ℝ=>μ B) (gaussianReal_map_const_add (μ:=0) (v:=v) n)
    have hm : Measurable (fun y : ℝ=>n+y) := measurable_const.add measurable_id
    rw [Measure.map_apply hm hB,zero_add] at h
    exact h
  simp_rw [he]
  have hm : Measurable (fun n : ℝ=>gaussianReal n v B) := by
    simp_rw [gaussianReal_of_var_ne_zero _ hv,withDensity_apply _ hB]
    exact (measurable_uncurry_gaussianPDF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).lintegral_prod_right'
  rw [lintegral_map hm hN]
  have hh := hGiven.2.2.2.2 univ B MeasurableSet.univ hB
  simp only [mem_univ,true_and,preimage_univ,Measure.restrict_univ] at hh
  rw [←hh,←hLaw,Measure.map_apply hF hB]
  rfl

end IGBlueprint.Lib.N22_1

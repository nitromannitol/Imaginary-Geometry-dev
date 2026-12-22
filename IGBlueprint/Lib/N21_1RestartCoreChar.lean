import IGBlueprint.Lib.N21_1PartsEnd

/-!
# Node 21.1, Fact 7: the conditional law of the field given the path

`exists_condChar`: the joint law disintegrates over the path, and for almost every path the
characters of the conditional law are the terminal Gaussian characters for *all* tests at once.
So they may be used at a test which depends on the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1RestartCore

open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Parts

theorem memLp_const_path {N : ℕ} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (φ : DiskTest) :
    MemLp (diskIntegrand N (fun _ : Unit => r) φ ()) 2 (volume.restrict (Ioi 0)) := by
  have hm := measurable_diskIntegrand_section N (fun _ : Unit => r) φ ()
  have hb := diskIntegrand_bound N (fun _ : Unit => r) (fun _ => hc) φ ()
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)]
  exact hb.trans_lt ENNReal.ofReal_lt_top

theorem termCov_eq_vcov {N : ℕ} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (hg : radialValidityEvent N r) (φ : DiskTest) :
    termCov r φ = diskVCov N (fun _ : Unit => r) (fun _ => r.life) φ φ () := by
  have hs : MeasurableSet ({u : ℝ | ENNReal.ofReal u < r.life} ∩ Ioi 0) :=
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const).inter measurableSet_Ioi
  unfold diskVCov termCov
  congr 1
  refine setIntegral_congr_fun hs fun u hu => ?_
  have h := diskIntegrand_eq (X := fun _ : Unit => r) (ω := ()) hc.1 hg hu.1 φ
  simp only [h]

/-- The terminal variance is continuous in the test. -/
theorem tendsto_termCov {N : ℕ} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (hg : radialValidityEvent N r)
    {φ : DiskTest} {ψ : ℕ → DiskTest} (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun k => termCov r (ψ k)) atTop (𝓝 (termCov r φ)) := by
  have h0 : greenCov D (0 : DiskTest) (0 : DiskTest) = 0 := by
    simpa using disk_greenCov_smul_left RadGen.isOpen_D subset_rfl 0 (0 : DiskTest) (0 : DiskTest)
  have hd : Tendsto (fun k => greenCov D (ψ k - φ : DiskTest) (ψ k - φ : DiskTest)) atTop (𝓝 0) := by
    have ht := hψ.sub_const φ
    rw [sub_self] at ht
    simpa only [h0] using tendsto_disk_greenCov ht
  have hplus : Tendsto (fun k => greenCov D (ψ k + φ : DiskTest) (ψ k + φ : DiskTest)) atTop
      (𝓝 (greenCov D (φ + φ : DiskTest) (φ + φ : DiskTest))) := tendsto_disk_greenCov (hψ.add_const φ)
  have hb := (hd.sqrt).mul (hplus.sqrt)
  simp only [Real.sqrt_zero, zero_mul] at hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb
  rw [Real.norm_eq_abs, termCov_eq_vcov hc hg, termCov_eq_vcov hc hg]
  exact diskVCov_abs_sub_le (X := fun _ : Unit => r) hc (memLp_const_path hc) _ _ _

theorem norm_charGaussian_le {m v : ℝ} (hv : 0 ≤ v) : ‖charGaussian m v‖ ≤ 1 := by
  unfold charGaussian
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.2
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, one_mul, sub_zero, zero_sub, Complex.div_ofNat_re]
  linarith

theorem continuous_charGaussian : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
  unfold charGaussian; fun_prop

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem exists_condChar {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    {P : Measure DiskPair} (hP : DiskTerminal q b C a P) {N : Radial → DiskField}
    (hN : EndMean q b C a N) :
    ∃ κ : Kernel Radial DiskField, IsMarkovKernel κ ∧
      P = (radial q (b/Real.sqrt q) a) ⊗ₘ κ ∧
      ∀ᵐ r ∂radial q (b/Real.sqrt q) a, ∀ φ : DiskTest,
        ∫ u, cis (u φ) ∂κ r = charGaussian (N r φ) (termCov r φ) := by
  set ρ := radial q (b/Real.sqrt q) a with hρ
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_radial hq ha
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure hq ha
  let κ : Kernel Radial DiskField := condDistrib (Prod.snd : DiskPair → DiskField) Prod.fst P
  have hκ : P = ρ ⊗ₘ κ := by
    have h := compProd_map_condDistrib (μ := P) (X := (Prod.fst : DiskPair → Radial))
      (Y := (Prod.snd : DiskPair → DiskField)) measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [hP.1] at h
    exact (h.trans Measure.map_id).symm
  refine ⟨κ, inferInstance, hκ, ?_⟩
  have hfix (φ : DiskTest) :
      ∀ᵐ r ∂ρ, ∫ u, cis (u φ) ∂κ r = charGaussian (N r φ) (termCov r φ) := by
    have hm : Measurable fun p : Radial × DiskField => cis (p.2 φ) :=
      (measurable_cis_apply φ).comp measurable_snd
    have hi : Integrable (fun p : Radial × DiskField => cis (p.2 φ)) (ρ ⊗ₘ κ) :=
      (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun p => (norm_cis _).le)
    let Z (r : Radial) : ℂ := charGaussian (N r φ) (max (termRead φ r) 0)
    have hZ : Measurable Z := continuous_charGaussian.measurable.comp
      (((LQGMetric.measurable_distOn_apply φ).comp hN.1).prodMk
        ((measurable_termRead φ).max measurable_const))
    have hZi : Integrable Z ρ := (integrable_const (1 : ℝ)).mono' hZ.aestronglyMeasurable
      (ae_of_all _ fun r => norm_charGaussian_le (le_max_right _ _))
    have hZe : ∀ᵐ r ∂ρ, Z r = charGaussian (N r φ) (termCov r φ) := by
      filter_upwards [ae_termRead hq ha φ] with r hr
      change charGaussian (N r φ) (max (termRead φ r) 0) = _
      rw [max_eq_left hr.2, hr.1]
    have h : (fun r => ∫ u, cis (u φ) ∂κ r) =ᵐ[ρ] Z := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi.integral_compProd hZi fun A hA _ => ?_
      have e := hP.char_endMean hN φ hA
      rw [← hρ] at e
      rw [integral_congr_ae (ae_restrict_of_ae hZe), ← e, hκ, ← prod_univ,
        Measure.setIntegral_compProd hA .univ hi.integrableOn]
      simp only [Measure.restrict_univ]
    filter_upwards [h, hZe] with r h₁ h₂
    rw [h₁, h₂]
  have hall : ∀ᵐ r ∂ρ, ∀ c : LQGMetric.CoordJ, ∫ u, cis (u (LQGMetric.comb dWin c)) ∂κ r =
      charGaussian (N r (LQGMetric.comb dWin c)) (termCov r (LQGMetric.comb dWin c)) :=
    ae_all_iff.2 fun c => hfix _
  filter_upwards [hall, ae_cont_termRead (μ := b/Real.sqrt q) hq ha 0,
    ae_radialValidityEvent (μ := b/Real.sqrt q) hq ha] with r hr hc hg φ
  obtain ⟨c, hcφ⟩ := exists_disk_comb_tendsto φ
  have hL : Tendsto (fun k => ∫ u, cis (u (LQGMetric.comb dWin (c k))) ∂κ r) atTop
      (𝓝 (∫ u, cis (u φ) ∂κ r)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (measurable_cis_apply _).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun u => (norm_cis _).le) (ae_of_all _ fun u => ?_)
    exact (continuous_cis.tendsto _).comp ((u.continuous.tendsto φ).comp hcφ)
  have hR := (continuous_charGaussian.tendsto (N r φ, termCov r φ)).comp
    ((((N r).continuous.tendsto φ).comp hcφ).prodMk_nhds (tendsto_termCov hc.1 hg hcφ))
  exact tendsto_nhds_unique hL (hR.congr fun k => (hr (c k)).symm)

end IGBlueprint.Lib.N21_1RestartCore

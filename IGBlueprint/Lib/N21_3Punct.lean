import InteractingSLE.GFF.LocalSets.SubdomainCov
import LQGMetric.Field.MarkovGermVer3A

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal

/-! # Node 21.3: a point does not change the Green covariance

For an open `V ⊆ ℍ`, a point `z₀` and a test `φ` supported in `V \ {z₀}`,
`G_{V \ {z₀}}(φ, φ) = G_V(φ, φ)` (`zeroGFFTestCov_diff_singleton`): a point has zero capacity in
two dimensions. The exterior charts of 21.3 need it because the pole of the plane chart is not a
point of `ℂ`.

Proof by the variational formula `σ²_V(φ) = sup_f (∫ φ f)² / E(f)` (Leo's
`ofReal_zeroGFFTestCov_eq_iSup`). One inequality is monotonicity. For the other, cut a test function
`f ∈ C_c^∞(V)` by the logarithmic cutoff `χ` of `QuantumZipper.K3` around `z₀`: `χ f` is supported
in `V \ {z₀}`, has the same pairing with `φ` (`χ = 1` on `supp φ`), and energy at most
`(1+δ) E(f) + (1+δ⁻¹) ‖f‖²_∞ C² / log(R/2r)` (product rule `bubbleTransfer_fderiv_mul_sq_le`
and the cutoff energy `integral_norm_fderiv_logInf_sq_le`). Let `r → 0`, then `δ → 0`. -/

namespace IGBlueprint.Lib.N21_3

open QuantumZipper QuantumZipper.K3 InteractingSLE InteractingSLE.LocalSets LQGMetric

/-- The energy of the logarithmic cutoff around any point. -/
theorem integral_norm_fderiv_logCutoff_sq_le (p : ℂ) {r R : ℝ} (hr : 0 < r) (h2R : 2 * r < R) :
    ∫ x, ‖fderiv ℝ (logCutoff p r R) x‖ ^ 2 ≤
      2 * Real.pi * logCutoffConst ^ 2 / Real.log (R / (2 * r)) := by
  have e : logCutoff p r R = fun x => logCutoff 0 r R (x - p) := by
    funext x; simp only [logCutoff, sub_zero]
  have e2 : ∀ x, ‖fderiv ℝ (logCutoff p r R) x‖ ^ 2 =
      ‖fderiv ℝ (LQGMetric.MarkovGermVer.logInf r R) (x - p)‖ ^ 2 := by
    intro x
    rw [e, fderiv_comp_sub, LQGMetric.MarkovGermVer.norm_fderiv_logInf]
  simp_rw [e2]
  rw [integral_sub_right_eq_self (fun y => ‖fderiv ℝ (LQGMetric.MarkovGermVer.logInf r R) y‖ ^ 2) p]
  exact LQGMetric.MarkovGermVer.integral_norm_fderiv_logInf_sq_le hr h2R

theorem contDiff_logCutoff (p : ℂ) {r R : ℝ} (hr : 0 < r) (h : 2 * r < R) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logCutoff p r R) := by
  unfold logCutoff
  exact (bubbleCutoff_contDiff_logCutoffRadial hr h).comp
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))

/-- The derivative of the cutoff is supported in `B̄(p, R)`. -/
theorem fderiv_logCutoff_eq_zero_of_le (p : ℂ) {r R : ℝ} (hr : 0 < r) (h : 2 * r < R) {x : ℂ}
    (hx : R ≤ ‖x - p‖) : fderiv ℝ (logCutoff p r R) x = 0 :=
  bubbleTransfer_fderiv_logCutoff_eq_zero p hr h fun h' => absurd h'.2 (not_lt.2 hx)

theorem integrable_norm_fderiv_sq {g : ℂ → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    {K : Set ℂ} (hK : IsCompact K) (h0 : ∀ x ∉ K, fderiv ℝ g x = 0) :
    Integrable fun x => ‖fderiv ℝ g x‖ ^ 2 := by
  have hc : Continuous fun x => ‖fderiv ℝ g x‖ ^ 2 :=
    ((hg.continuous_fderiv (by simp)).norm).pow 2
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => ?_)
  simp [h0 x hx]

/-- **Energy of a cut test function.** -/
theorem energyC_mul_logCutoff_le {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (p : ℂ) {r R : ℝ} (hr : 0 < r)
    (h2R : 2 * r < R) {δ : ℝ} (hδ : 0 < δ) :
    energyC (fun x => logCutoff p r R x * f x) ≤
      (1 + δ) * energyC f + (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / Real.log (R / (2 * r))) := by
  have hχ := contDiff_logCutoff p hr h2R
  have hf1 : Integrable fun x => ‖fderiv ℝ f x‖ ^ 2 :=
    integrable_norm_fderiv_sq hf hfc fun x hx => fderiv_of_notMem_tsupport ℝ hx
  have hχ1 : Integrable fun x => ‖fderiv ℝ (logCutoff p r R) x‖ ^ 2 :=
    integrable_norm_fderiv_sq hχ (isCompact_closedBall p R) fun x hx =>
      fderiv_logCutoff_eq_zero_of_le p hr h2R (by
        rw [mem_closedBall, dist_eq_norm] at hx; exact (not_le.1 hx).le)
  have hprod : Integrable fun x => ‖fderiv ℝ (fun y => logCutoff p r R y * f y) x‖ ^ 2 :=
    integrable_norm_fderiv_sq (hχ.mul hf) hfc.mul_left fun x hx =>
      fderiv_of_notMem_tsupport ℝ hx
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hpt : ∀ x, ‖fderiv ℝ (fun y => logCutoff p r R y * f y) x‖ ^ 2 ≤
      (1 + δ) * ‖fderiv ℝ f x‖ ^ 2 + (1 + δ⁻¹) * (B ^ 2 * ‖fderiv ℝ (logCutoff p r R) x‖ ^ 2) :=
    fun x => (bubbleTransfer_fderiv_mul_sq_le hχ hf hδ
      (bubbleCutoff_logCutoff_mem_Icc p r R x)).trans (by
        have hsq : f x ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (by positivity)))
  have hint : ∫ x, ‖fderiv ℝ (fun y => logCutoff p r R y * f y) x‖ ^ 2 ≤
      ∫ x, ((1 + δ) * ‖fderiv ℝ f x‖ ^ 2 +
        (1 + δ⁻¹) * (B ^ 2 * ‖fderiv ℝ (logCutoff p r R) x‖ ^ 2)) :=
    integral_mono hprod ((hf1.const_mul _).add ((hχ1.const_mul _).const_mul _)) hpt
  rw [integral_add (hf1.const_mul _) ((hχ1.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hint
  have hE := integral_norm_fderiv_logCutoff_sq_le p hr h2R
  have hpi : 0 < 2 * Real.pi := by positivity
  unfold energyC
  have hδ' : 0 ≤ 1 + δ⁻¹ := by positivity
  set I1 := ∫ x, ‖fderiv ℝ f x‖ ^ 2
  set I2 := ∫ x, ‖fderiv ℝ (logCutoff p r R) x‖ ^ 2
  set L := Real.log (R / (2 * r))
  have hL : 0 < L := bubbleCutoff_log_pos hr h2R
  have h3 : (1 + δ⁻¹) * (B ^ 2 * I2) ≤
      (1 + δ⁻¹) * (B ^ 2 * (2 * Real.pi * logCutoffConst ^ 2 / L)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (sq_nonneg _)) hδ'
  have h4 : (2 * Real.pi)⁻¹ * ((1 + δ⁻¹) * (B ^ 2 * (2 * Real.pi * logCutoffConst ^ 2 / L))) =
      (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / L) := by
    field_simp
  calc (2 * Real.pi)⁻¹ * ∫ x, ‖fderiv ℝ (fun y => logCutoff p r R y * f y) x‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ * ((1 + δ) * I1 + (1 + δ⁻¹) * (B ^ 2 * I2)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((1 + δ) * I1 +
          (1 + δ⁻¹) * (B ^ 2 * (2 * Real.pi * logCutoffConst ^ 2 / L))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h3) (by positivity)
    _ = (1 + δ) * ((2 * Real.pi)⁻¹ * I1) + (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / L) := by
        rw [mul_add, h4]; ring

/-- **A point does not change the Green covariance.** -/
theorem zeroGFFTestCov_diff_singleton {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) (z₀ : ℂ)
    (φ : TestOn upperHalfPlaneOpens) (hφ : tsupport φ ⊆ V \ {z₀}) :
    zeroGFFTestCov (V \ {z₀}) φ φ = zeroGFFTestCov V φ φ := by
  have hV' : IsOpen (V \ {z₀}) := hV.sdiff isClosed_singleton
  have hV'H : V \ {z₀} ⊆ H := sdiff_subset.trans hVH
  set S := ⨆ f ∈ {f | f ∈ zeroSpace (V \ {z₀}) ∧ 0 < energyC f},
    ENNReal.ofReal ((∫ z, φ z * f z) ^ 2 / energyC f) with hS
  have hle : zeroGFFTestCov (V \ {z₀}) φ φ ≤ zeroGFFTestCov V φ φ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (zeroGFFTestCov_self_nonneg hV hVH φ),
      ofReal_zeroGFFTestCov_eq_iSup hV hVH, ofReal_zeroGFFTestCov_eq_iSup hV' hV'H]
    refine iSup₂_le fun f hf => ?_
    exact le_iSup₂ (f := fun g (_ : g ∈ {g | g ∈ zeroSpace V ∧ 0 < energyC g}) =>
      ENNReal.ofReal ((∫ z, φ z * g z) ^ 2 / energyC g)) f
      ⟨⟨hf.1.1, hf.1.2.1, hf.1.2.2.trans sdiff_subset⟩, hf.2⟩
  refine le_antisymm hle ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (zeroGFFTestCov_self_nonneg hV' hV'H φ),
    ofReal_zeroGFFTestCov_eq_iSup hV hVH, ofReal_zeroGFFTestCov_eq_iSup hV' hV'H, ← hS]
  refine iSup₂_le fun f hf => ?_
  set c := ∫ z, φ z * f z with hc
  by_cases hc0 : c = 0
  · rw [hc0]; simp
  -- a ball around `z₀` missing the support of `φ`
  have hz₀ : z₀ ∉ tsupport φ := fun h => (hφ h).2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport φ).isOpen_compl z₀ hz₀
  set R := ε / 2 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨B, hB⟩ := hf.1.2.1.exists_bound_of_continuous (hf.1.1.continuous)
  have hB' : ∀ x, |f x| ≤ B := fun x => by simpa [Real.norm_eq_abs] using hB x
  have hEf : 0 < energyC f := hf.2
  -- the cut functions
  set r : ℕ → ℝ := fun n => R * Real.exp (-((n : ℝ) + 1)) / 2 with hr
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have h2r : ∀ n, 2 * r n < R := fun n => by
    have : Real.exp (-((n : ℝ) + 1)) < 1 :=
      (Real.exp_lt_exp.2 (show -((n : ℝ) + 1) < 0 by linarith)).trans_eq Real.exp_zero
    simp only [hr]; nlinarith
  have hlog : ∀ n, Real.log (R / (2 * r n)) = (n : ℝ) + 1 := fun n => by
    have : R / (2 * r n) = Real.exp ((n : ℝ) + 1) := by
      simp only [hr]
      rw [show 2 * (R * Real.exp (-((n : ℝ) + 1)) / 2) = R * Real.exp (-((n : ℝ) + 1)) by ring,
        Real.exp_neg]
      field_simp
    rw [this, Real.log_exp]
  set g : ℕ → ℂ → ℝ := fun n x => logCutoff z₀ (r n) R x * f x with hg
  have hgφ : ∀ n, ∫ z, φ z * g n z = c := fun n => by
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · have hd : R ≤ ‖z - z₀‖ := by
        by_contra h
        push Not at h
        exact hball (by rw [mem_ball, dist_eq_norm]; linarith) hz
      simp only [hg, bubbleCutoff_logCutoff_eq_one z₀ (hr0 n) (h2r n) hd, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hgmem : ∀ n, g n ∈ zeroSpace (V \ {z₀}) := fun n => by
    refine ⟨(contDiff_logCutoff z₀ (hr0 n) (h2r n)).mul hf.1.1, hf.1.2.1.mul_left, ?_⟩
    intro z hz
    refine ⟨hf.1.2.2 (tsupport_mul_subset_right hz), ?_⟩
    · rintro rfl
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
      filter_upwards [ball_mem_nhds z (by positivity : 0 < 2 * r n)] with y hy
      rw [mem_ball, dist_eq_norm] at hy
      simp only [hg, bubbleCutoff_logCutoff_eq_zero z (hr0 n) (h2r n) hy.le, zero_mul, Pi.zero_apply]
  have hgpos : ∀ n, 0 < energyC (g n) := fun n => by
    by_contra h
    have hE0 : energyC (g n) = 0 := le_antisymm (not_lt.1 h) (by unfold energyC; positivity)
    have hz := zeroSpace_eq_zero_of_energy_zero hV' (hgmem n).1 (hgmem n).2.1 (hgmem n).2.2 (by
      rw [energy_eq_of_tsupport_subset (hgmem n).2.2]; exact hE0)
    refine hc0 ?_
    rw [← hgφ n]
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    by_cases hzV : z ∈ V \ {z₀}
    · simp [hz z hzV]
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hzV (hφ h))]
  -- for each `δ`, the bound with `(1 + δ) E(f)`
  have hδbound : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f)) ≤ S := by
    intro δ hδ
    have hterm : ∀ n : ℕ, ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f +
        (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1)))) ≤ S := fun n : ℕ => by
      refine le_trans ?_ (le_iSup₂ (f := fun g (_ : g ∈ {g | g ∈ zeroSpace (V \ {z₀}) ∧
        0 < energyC g}) => ENNReal.ofReal ((∫ z, φ z * g z) ^ 2 / energyC g)) (g n)
        ⟨hgmem n, hgpos n⟩)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hgφ n]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (hgpos n) ?_
      have := energyC_mul_logCutoff_le hf.1.1 hf.1.2.1 hB' z₀ (hr0 n) (h2r n) hδ
      rwa [hlog n] at this
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f +
        (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1))))) atTop
        (𝓝 (ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have h1 : Tendsto (fun n : ℕ => B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h2 := (tendsto_const_nhds (x := (1 + δ) * energyC f)).add (h1.const_mul (1 + δ⁻¹))
      rw [mul_zero, add_zero] at h2
      exact tendsto_const_nhds.div h2 (by positivity)
    exact le_of_tendsto' hlim hterm
  -- let `δ → 0`
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (c ^ 2 / energyC f))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h : Tendsto (fun δ : ℝ => (1 + δ) * energyC f) (𝓝[>] 0) (𝓝 ((1 + 0) * energyC f)) :=
      ((continuous_const.add continuous_id).mul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [add_zero, one_mul] at h
    exact tendsto_const_nhds.div h hEf.ne'
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hδbound δ hδ)

end IGBlueprint.Lib.N21_3

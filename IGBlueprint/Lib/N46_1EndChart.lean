import IGBlueprint.Geometry
import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.Foundations.Loewner.HullKernel
import QuantumZipper.Proofs.Complex.BasicsAutomorphisms

/-!
# A measurable chart of a domain with two marked ends

`exists_measurable_endChart`: for random simply connected plane domains with a measurable marked
point and two measurable end gauges, the chart from the half plane which puts the two ends at `0`, `∞`
and the marked point on the unit half circle has one measurable version.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N46_1

open IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (H)

/-! ### Conformal self-maps of the half plane which fix `0` and `∞` -/

private def cay (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

private def icay (v : ℂ) : ℂ := Complex.I * (1 + v) / (1 - v)

private theorem add_I_ne {z : ℂ} (hz : 0 < z.im) : z + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

private theorem one_sub_ne {v : ℂ} (hv : ‖v‖ < 1) : 1 - v ≠ 0 := by
  intro h
  rw [← sub_eq_zero.1 h] at hv
  simp at hv

private theorem cay_norm {z : ℂ} (hz : 0 < z.im) : ‖cay z‖ < 1 := by
  have h0 : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (add_I_ne hz)
  rw [cay, norm_div, div_lt_one h0]
  have : Complex.normSq (z - Complex.I) < Complex.normSq (z + Complex.I) := by
    simp [Complex.normSq_apply]
    nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

private theorem icay_im {v : ℂ} (hv : ‖v‖ < 1) : 0 < (icay v).im := by
  have h0 : 0 < Complex.normSq (1 - v) := Complex.normSq_pos.2 (one_sub_ne hv)
  have h1 : Complex.normSq v < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg v]
  have e : (icay v).im = (1 - Complex.normSq v) / Complex.normSq (1 - v) := by
    rw [icay, Complex.div_im]
    simp [Complex.normSq_apply]
    ring
  rw [e]
  exact div_pos (by linarith) h0

private theorem icay_cay {z : ℂ} (hz : 0 < z.im) : icay (cay z) = z := by
  have h := add_I_ne hz
  have e1 : 1 + cay z = 2 * z / (z + Complex.I) := by
    rw [cay]; field_simp; ring
  have e2 : 1 - cay z = 2 * Complex.I / (z + Complex.I) := by
    rw [cay]; field_simp; ring
  rw [icay, e1, e2]
  field_simp

private theorem cay_icay {v : ℂ} (hv : ‖v‖ < 1) : cay (icay v) = v := by
  have h := one_sub_ne hv
  have e1 : icay v - Complex.I = 2 * Complex.I * v / (1 - v) := by
    rw [icay]; field_simp; ring
  have e2 : icay v + Complex.I = 2 * Complex.I / (1 - v) := by
    rw [icay]; field_simp; ring
  rw [cay, e1, e2]
  field_simp

private theorem cay_bij : IsConformalBijection cay H (ball 0 1) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz w hw h => ?_, fun v hv => ?_⟩
  · show DifferentiableWithinAt ℂ (fun w : ℂ => (w - Complex.I) / (w + Complex.I)) H z
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w - Complex.I) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun w : ℂ => w + Complex.I) z := by fun_prop
    exact (h1.div h2 (add_I_ne hz)).differentiableWithinAt
  · exact mem_ball_zero_iff.2 (cay_norm hz)
  · rw [← icay_cay hz, h, icay_cay hw]
  · have hv' := mem_ball_zero_iff.1 hv
    exact ⟨icay v, icay_im hv', cay_icay hv'⟩

private theorem icay_bij : IsConformalBijection icay (ball 0 1) H := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv w hw h => ?_, fun z hz => ?_⟩
  · have hv' := mem_ball_zero_iff.1 hv
    exact (((differentiableAt_id.const_add 1).const_mul _).div
      (differentiableAt_id.const_sub 1) (one_sub_ne hv')).differentiableWithinAt
  · exact icay_im (mem_ball_zero_iff.1 hv)
  · rw [← cay_icay (mem_ball_zero_iff.1 hv), h, cay_icay (mem_ball_zero_iff.1 hw)]
  · exact ⟨cay z, mem_ball_zero_iff.2 (cay_norm hz), icay_cay hz⟩

private theorem conf_comp {f g : ℂ → ℂ} {U V W : Set ℂ} (hf : IsConformalBijection f U V)
    (hg : IsConformalBijection g V W) : IsConformalBijection (g ∘ f) U W :=
  ⟨hg.1.comp hf.1 hf.2.mapsTo, hg.2.comp hf.2⟩

/-- The disk automorphism which takes `0` to `α` after the rotation `u`. -/
private def blas (u α v : ℂ) : ℂ := (u * v + α) / (1 + conj α * u * v)

private theorem blas_den {u α v : ℂ} (hu : ‖u‖ = 1) (hα : ‖α‖ < 1) (hv : ‖v‖ ≤ 1) :
    1 + conj α * u * v ≠ 0 := by
  intro h
  have h1 : conj α * u * v = -1 := by linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, Complex.norm_conj, hu, mul_one, norm_neg, norm_one] at h2
  nlinarith [norm_nonneg α, norm_nonneg v]

private theorem blas_cont {u α v : ℂ} (hu : ‖u‖ = 1) (hα : ‖α‖ < 1) (hv : ‖v‖ ≤ 1) :
    ContinuousAt (blas u α) v := by
  have h := blas_den hu hα hv
  unfold blas
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h

/-- Every conformal self-map of the disk is a rotation followed by a Blaschke factor. -/
private theorem disk_auto {G : ℂ → ℂ} (hG : IsConformalBijection G (ball 0 1) (ball 0 1)) :
    ∃ u α : ℂ, ‖u‖ = 1 ∧ ‖α‖ < 1 ∧ EqOn G (blas u α) (ball 0 1) := by
  set α := G 0 with hαdef
  have hα : ‖α‖ < 1 := mem_ball_zero_iff.1 (hG.2.mapsTo (mem_ball_self one_pos))
  have key : ∀ (β v : ℂ), ‖β‖ < 1 → ‖v‖ < 1 → ‖(v - β) / (1 - conj β * v)‖ < 1 := by
    intro β v hβ hv
    have h0 : 1 - conj β * v ≠ 0 := by
      apply one_sub_ne
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg β, norm_nonneg v]
    rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
    have e : Complex.normSq (1 - conj β * v) - Complex.normSq (v - β)
        = (1 - Complex.normSq β) * (1 - Complex.normSq v) := by
      simp [Complex.normSq_apply]
      ring
    have h1 : Complex.normSq β < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg β]
    have h2 : Complex.normSq v < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg v]
    have h3 : Complex.normSq (v - β) < Complex.normSq (1 - conj β * v) := by
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h3
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3
  set B : ℂ → ℂ := fun v => (v - α) / (1 - conj α * v) with hB
  have hden : ∀ v : ℂ, ‖v‖ < 1 → 1 - conj α * v ≠ 0 := by
    intro v hv
    apply one_sub_ne
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg α, norm_nonneg v]
  have hinv : ∀ v : ℂ, ‖v‖ < 1 → blas 1 α (B v) = v := by
    intro v hv
    have h0 := hden v hv
    have h1 : 1 - conj α * α ≠ 0 := hden α hα
    have h2 : 1 + conj α * 1 * B v ≠ 0 := blas_den norm_one hα (key α v hα hv).le
    have h3 : (v - α) / (1 - conj α * v) * (1 - conj α * v) = v - α := div_mul_cancel₀ _ h0
    have hBv : B v = (v - α) / (1 - conj α * v) := rfl
    have e1 : 1 * B v + α = v * (1 - conj α * α) / (1 - conj α * v) := by
      rw [eq_div_iff h0, hBv]
      linear_combination h3
    have e2 : 1 + conj α * 1 * B v = (1 - conj α * α) / (1 - conj α * v) := by
      rw [eq_div_iff h0, hBv]
      linear_combination (conj α) * h3
    rw [blas, e1, e2, div_div_div_cancel_right₀ h0, mul_div_cancel_right₀ v h1]
  have hF : DifferentiableOn ℂ (B ∘ G) (ball 0 1) := by
    refine DifferentiableOn.comp (t := ball 0 1) (fun v hv => ?_) hG.1 hG.2.mapsTo
    have hv' := mem_ball_zero_iff.1 hv
    show DifferentiableWithinAt ℂ (fun w : ℂ => (w - α) / (1 - conj α * w)) (ball 0 1) v
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w - α) v := by fun_prop
    have h2 : DifferentiableAt ℂ (fun w : ℂ => 1 - conj α * w) v := by fun_prop
    exact (h1.div h2 (hden v hv')).differentiableWithinAt
  have hBbij : BijOn B (ball 0 1) (ball 0 1) := by
    refine ⟨fun v hv => mem_ball_zero_iff.2 (key α v hα (mem_ball_zero_iff.1 hv)),
      fun v hv w hw h => ?_, fun w hw => ?_⟩
    · rw [← hinv v (mem_ball_zero_iff.1 hv), h, hinv w (mem_ball_zero_iff.1 hw)]
    · have hw' := mem_ball_zero_iff.1 hw
      have hm : ‖blas 1 α w‖ < 1 := by
        have := key (-α) w (by rwa [norm_neg]) hw'
        simpa [blas, sub_neg_eq_add, map_neg, neg_mul] using this
      refine ⟨blas 1 α w, mem_ball_zero_iff.2 hm, ?_⟩
      have h0 : 1 + conj α * 1 * w ≠ 0 := blas_den norm_one hα hw'.le
      have h1 : 1 - conj α * α ≠ 0 := hden α hα
      have h3 : blas 1 α w * (1 + conj α * 1 * w) = 1 * w + α := by
        rw [blas]; exact div_mul_cancel₀ _ h0
      have e1 : blas 1 α w - α = w * (1 - conj α * α) / (1 + conj α * 1 * w) := by
        rw [eq_div_iff h0]
        linear_combination h3
      have e2 : 1 - conj α * blas 1 α w = (1 - conj α * α) / (1 + conj α * 1 * w) := by
        rw [eq_div_iff h0]
        linear_combination (-conj α) * h3
      show (blas 1 α w - α) / (1 - conj α * blas 1 α w) = w
      rw [e1, e2, div_div_div_cancel_right₀ h0, mul_div_cancel_right₀ w h1]
  obtain ⟨u, hu, hrot⟩ := QuantumZipper.CA.exists_rotation_of_bijOn_ball hF (hBbij.comp hG.2)
    (by simp [hB, ← hαdef])
  refine ⟨u, α, hu, hα, fun v hv => ?_⟩
  have h1 : B (G v) = u * v := hrot hv
  have h2 := hinv (G v) (mem_ball_zero_iff.1 (hG.2.mapsTo hv))
  rw [h1] at h2
  rw [← h2]
  simp [blas, mul_assoc]

private theorem icay_neg_one : icay (-1) = 0 := by simp [icay]

private theorem tendsto_icay_neg_one : Tendsto icay (𝓝[ball 0 1] (-1)) (𝓝[H] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : ContinuousAt icay (-1) := by
      unfold icay
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have := h.tendsto
    rw [icay_neg_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun v hv => icay_im (mem_ball_zero_iff.1 hv)

private theorem tendsto_icay_one :
    Tendsto icay (𝓝[ball 0 1] 1) (comap norm atTop ⊓ 𝓟 H) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2
    (eventually_nhdsWithin_of_forall fun v hv => icay_im (mem_ball_zero_iff.1 hv))⟩
  have h1 : Tendsto (fun v : ℂ => ‖1 - v‖) (𝓝[ball 0 1] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun v hv => ?_⟩
    · have : Continuous fun v : ℂ => ‖1 - v‖ := by fun_prop
      have h := this.tendsto 1
      simp only [sub_self, norm_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact norm_pos_iff.2 (one_sub_ne (mem_ball_zero_iff.1 hv))
  have h2 : Tendsto (fun v : ℂ => ‖Complex.I * (1 + v)‖) (𝓝[ball 0 1] 1) (𝓝 2) := by
    have : Continuous fun v : ℂ => ‖Complex.I * (1 + v)‖ := by fun_prop
    have h := this.tendsto 1
    have e : ‖Complex.I * (1 + 1)‖ = 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, one_add_one_eq_two, Complex.norm_two]
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 := h2.pos_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp h1)
  refine h3.congr fun v => ?_
  simp [icay, norm_div, div_eq_mul_inv]

private theorem tendsto_cay_infty : Tendsto cay (comap norm atTop ⊓ 𝓟 H) (𝓝 1) := by
  have h1 : Tendsto (fun z : ℂ => ‖z + Complex.I‖) (comap norm atTop ⊓ 𝓟 H) atTop := by
    have h0 : Tendsto (fun z : ℂ => ‖z‖ + -1) (comap norm atTop ⊓ 𝓟 H) atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_comap.mono_left inf_le_left)
    refine tendsto_atTop_mono (fun z => ?_) h0
    have := norm_sub_norm_le z (-Complex.I)
    rw [norm_neg, Complex.norm_I, sub_neg_eq_add] at this
    linarith
  have h2 : Tendsto (fun z : ℂ => 2 * Complex.I * (z + Complex.I)⁻¹) (comap norm atTop ⊓ 𝓟 H) (𝓝 0) := by
    have h3 : Tendsto (fun z : ℂ => (z + Complex.I)⁻¹) (comap norm atTop ⊓ 𝓟 H) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      refine (tendsto_inv_atTop_zero.comp h1).congr fun z => ?_
      simp
    simpa using h3.const_mul (2 * Complex.I)
  have h4 := h2.const_sub 1
  rw [sub_zero] at h4
  refine h4.congr' ?_
  refine Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
  have h := add_I_ne hz
  rw [cay]
  field_simp
  ring

private theorem neBot_ball_neg_one : (𝓝[ball (0 : ℂ) 1] (-1)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [closure_ball _ one_ne_zero]
  simp

private theorem neBot_ball_one : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [closure_ball _ one_ne_zero]
  simp

/-- A conformal self-map of the half plane which fixes `0` and `∞` is a scaling. -/
theorem eq_smul_of_ends {F : ℂ → ℂ} (hF : IsConformalBijection F H H)
    (h0 : Tendsto F (𝓝[H] 0) (𝓝 0))
    (hinf : Tendsto F (comap norm atTop ⊓ 𝓟 H) (comap norm atTop)) :
    ∃ t : ℝ, 0 < t ∧ EqOn F (fun z => (t : ℂ) * z) H := by
  have hG := conf_comp (conf_comp icay_bij hF) cay_bij
  obtain ⟨u, α, hu, hα, he⟩ := disk_auto hG
  have hcayc : ContinuousAt cay 0 := by
    unfold cay
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have hm1 : (-u + α) = -1 + conj α * u := by
    haveI := neBot_ball_neg_one
    have t1 : Tendsto (cay ∘ F ∘ icay) (𝓝[ball 0 1] (-1)) (𝓝 (-1)) := by
      have e : cay 0 = -1 := by
        rw [cay, zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]
      have := hcayc.tendsto.comp (h0.comp tendsto_icay_neg_one)
      rwa [e] at this
    have t2 : Tendsto (cay ∘ F ∘ icay) (𝓝[ball 0 1] (-1)) (𝓝 (blas u α (-1))) :=
      ((blas_cont hu hα (by simp)).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun v hv => (he hv).symm)
    have h := tendsto_nhds_unique t2 t1
    have hd : 1 + conj α * u * (-1) ≠ 0 := blas_den hu hα (by simp)
    rw [blas, div_eq_iff hd] at h
    linear_combination h
  have hp1 : u + α = 1 + conj α * u := by
    haveI := neBot_ball_one
    have t1 : Tendsto (cay ∘ F ∘ icay) (𝓝[ball 0 1] 1) (𝓝 1) := by
      refine tendsto_cay_infty.comp (tendsto_inf.2 ⟨hinf.comp tendsto_icay_one, ?_⟩)
      exact tendsto_principal.2 (eventually_nhdsWithin_of_forall fun v hv =>
        hF.2.mapsTo (icay_im (mem_ball_zero_iff.1 hv)))
    have t2 : Tendsto (cay ∘ F ∘ icay) (𝓝[ball 0 1] 1) (𝓝 (blas u α 1)) :=
      ((blas_cont hu hα (by simp)).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun v hv => (he hv).symm)
    have h := tendsto_nhds_unique t2 t1
    have hd : 1 + conj α * u * 1 ≠ 0 := blas_den hu hα (by simp)
    rw [blas, div_eq_iff hd] at h
    linear_combination h
  have hu1 : u = 1 := by linear_combination (hp1 - hm1) / 2
  subst hu1
  have hreal : conj α = α := by linear_combination -hp1
  have hre : α = (α.re : ℂ) := (Complex.conj_eq_iff_re.1 hreal).symm
  set a := α.re with ha
  have habs : |a| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm α) hα
  have ha1 := (abs_lt.1 habs).1
  have ha2 := (abs_lt.1 habs).2
  refine ⟨(1 + a) / (1 - a), div_pos (by linarith) (by linarith), fun z hz => ?_⟩
  set v := cay z with hv
  have hvn : ‖v‖ < 1 := cay_norm hz
  have h1 : cay (F (icay v)) = blas 1 α v := he (mem_ball_zero_iff.2 hvn)
  rw [hv, icay_cay hz] at h1
  have h2 : F z = icay (blas 1 α v) := by
    rw [hv, ← h1, icay_cay (hF.2.mapsTo hz)]
  have hd : 1 + conj α * 1 * v ≠ 0 := blas_den norm_one hα hvn.le
  have hd' : 1 + (a : ℂ) * v ≠ 0 := by
    rw [hreal, mul_one, hre] at hd
    exact hd
  have hb : blas 1 α v = (v + a) / (1 + a * v) := by
    rw [blas, hreal, one_mul, mul_one]
    conv_lhs => rw [hre]
  have hsub : (1 : ℂ) - a ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - a ≠ 0 by linarith)
  have h1v := one_sub_ne hvn
  have h3 : (v + a) / (1 + a * v) * (1 + a * v) = v + a := div_mul_cancel₀ _ hd'
  have e1 : 1 + blas 1 α v = (1 + a) * (1 + v) / (1 + a * v) := by
    rw [eq_div_iff hd', hb]
    linear_combination h3
  have e2 : 1 - blas 1 α v = (1 - a) * (1 - v) / (1 + a * v) := by
    rw [eq_div_iff hd', hb]
    linear_combination -h3
  have e3 : z = icay v := by rw [hv, icay_cay hz]
  show F z = (((1 + a) / (1 - a) : ℝ) : ℂ) * z
  rw [h2]
  conv_rhs => rw [e3]
  rw [icay, icay, e1, e2]
  push_cast
  field_simp

/-! ### The chart with prescribed boundary values -/

/-- The square root of `b / a` in the upper half plane, for unit `a ≠ b`. -/
private def kap (a b : ℂ) : ℂ :=
  if 0 < (b / a).arg then cis ((b / a).arg / 2) else -cis ((b / a).arg / 2)

private theorem kap_spec {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ‖kap a b‖ = 1 ∧ 0 < (kap a b).im ∧ b = kap a b ^ 2 * a := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by rw [ha]; exact one_pos)
  have hq : ‖b / a‖ = 1 := by rw [norm_div, ha, hb, div_one]
  set θ := (b / a).arg with hθ
  have he : Complex.exp ((θ : ℂ) * Complex.I) = b / a := by
    have := Complex.norm_mul_exp_arg_mul_I (b / a)
    rwa [hq, Complex.ofReal_one, one_mul] at this
  have h0 : θ ≠ 0 := by
    intro h
    rw [h, Complex.ofReal_zero, zero_mul, Complex.exp_zero, eq_comm, div_eq_one_iff_eq ha0] at he
    exact hab he.symm
  have hsq : cis (θ / 2) ^ 2 = b / a := by
    rw [cis, sq, ← Complex.exp_add, ← he]
    congr 1
    push_cast
    ring
  have hn : ‖cis (θ / 2)‖ = 1 := by rw [cis, Complex.norm_exp_ofReal_mul_I]
  have him : (cis (θ / 2)).im = Real.sin (θ / 2) := by rw [cis, Complex.exp_ofReal_mul_I_im]
  have hsq' : ∀ k : ℂ, k ^ 2 = b / a → b = k ^ 2 * a := fun k hk => by
    rw [hk, div_mul_cancel₀ b ha0]
  have hπ1 := Complex.neg_pi_lt_arg (b / a)
  have hπ2 := Complex.arg_le_pi (b / a)
  rw [← hθ] at hπ1 hπ2
  by_cases hpos : 0 < θ
  · have e : kap a b = cis (θ / 2) := by rw [kap, ← hθ, if_pos hpos]
    refine e ▸ ⟨hn, ?_, hsq' _ hsq⟩
    rw [him]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  · have e : kap a b = -cis (θ / 2) := by rw [kap, ← hθ, if_neg hpos]
    have hneg : θ < 0 := lt_of_le_of_ne (not_lt.1 hpos) h0
    refine e ▸ ⟨by rwa [norm_neg], ?_, hsq' _ (by rwa [neg_sq])⟩
    rw [Complex.neg_im, him, neg_pos]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])

/-- The disk to half plane map with `a ↦ 0`, `b ↦ ∞`, `0 ↦ -conj (kap a b)`. -/
private def smap (a b w : ℂ) : ℂ := kap a b * (w - a) / (b - w)

/-- Its inverse. -/
def endMob (a b z : ℂ) : ℂ := (kap a b * a + z * b) / (kap a b + z)

private theorem smap_bij {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    IsConformalBijection (smap a b) (ball 0 1) H ∧ (∀ w ∈ ball (0 : ℂ) 1, endMob a b (smap a b w) = w) := by
  obtain ⟨hk, hki, hbk⟩ := kap_spec ha hb hab
  set κ := kap a b with hκ
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by rw [ha]; exact one_pos)
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (by rw [hk]; exact one_pos)
  have hbw : ∀ w : ℂ, ‖w‖ < 1 → b - w ≠ 0 := by
    intro w hw h
    rw [sub_eq_zero] at h
    rw [← h, hb] at hw
    exact lt_irrefl _ hw
  have hκz : ∀ z : ℂ, 0 < z.im → κ + z ≠ 0 := by
    intro z hz h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hsum : κ * a - a * -(κ) + 0 = 2 * κ * a := by ring
  have hba : b + κ * a ≠ 0 := by
    have e : b + κ * a = κ * a * (κ + 1) := by rw [hbk]; ring
    rw [e]
    refine mul_ne_zero (mul_ne_zero hκ0 ha0) fun h => ?_
    have := congrArg Complex.im h
    simp at this
    linarith
  have hmaps : ∀ w : ℂ, ‖w‖ < 1 → 0 < (smap a b w).im := by
    intro w hw
    set x := w * conj (κ * a) with hx
    have hcc : (κ * a) * conj (κ * a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, hk, ha]; norm_num
    have hκc : κ * conj κ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hk]; norm_num
    have hwx : w = κ * a * x := by
      rw [hx]; linear_combination -w * hcc
    have hxn : ‖x‖ = ‖w‖ := by rw [hx, norm_mul, Complex.norm_conj, norm_mul, hk, ha, mul_one, mul_one]
    have e1 : w - a = κ * a * (x - conj κ) := by
      rw [hwx]; linear_combination a * hκc
    have e2 : b - w = κ * a * (κ - x) := by rw [hbk, hwx]; ring
    have hkx : κ - x ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← hxn, ← h, hk] at hw
      exact lt_irrefl _ hw
    have e3 : smap a b w = κ * (x - conj κ) / (κ - x) := by
      show κ * (w - a) / (b - w) = _
      rw [e1, e2]
      field_simp
    have hn : 0 < Complex.normSq (κ - x) := Complex.normSq_pos.2 hkx
    have hκn : κ.re * κ.re + κ.im * κ.im = 1 := by
      have := Complex.normSq_eq_norm_sq κ
      rw [hk, Complex.normSq_apply] at this
      linarith
    have hxx : x.re * x.re + x.im * x.im < 1 := by
      have := Complex.normSq_eq_norm_sq x
      rw [hxn, Complex.normSq_apply] at this
      nlinarith [norm_nonneg w]
    have e4 : (smap a b w).im = κ.im * (1 - (x.re * x.re + x.im * x.im)) / Complex.normSq (κ - x) := by
      rw [e3, Complex.div_im, ← sub_div]
      congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im]
      linear_combination (κ.im) * hκn - 0 * hκn
    rw [e4]
    exact div_pos (mul_pos hki (by linarith)) hn
  have hinv : ∀ w ∈ ball (0 : ℂ) 1, endMob a b (smap a b w) = w := by
    intro w hw
    have hw' := mem_ball_zero_iff.1 hw
    have h1 := hbw w hw'
    have e1 : κ * a + smap a b w * b = κ * w * (b - a) / (b - w) := by
      rw [smap, ← hκ]; field_simp; ring
    have e2 : κ + smap a b w = κ * (b - a) / (b - w) := by
      rw [smap, ← hκ]; field_simp; ring
    have hba' : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    rw [endMob, ← hκ, e1, e2]
    field_simp
  have hmb : ∀ z : ℂ, 0 < z.im → ‖endMob a b z‖ < 1 := by
    intro z hz
    have h0 := hκz z hz
    rw [endMob, ← hκ, norm_div, div_lt_one (norm_pos_iff.2 h0)]
    have e : κ * a + z * b = a * κ * (1 + z * κ) := by rw [hbk]; ring
    rw [e, norm_mul, norm_mul, ha, hk, one_mul, one_mul]
    have hκn : κ.re * κ.re + κ.im * κ.im = 1 := by
      have := Complex.normSq_eq_norm_sq κ
      rw [hk, Complex.normSq_apply] at this
      linarith
    have h3 : Complex.normSq (1 + z * κ) < Complex.normSq (κ + z) := by
      have e5 : Complex.normSq (κ + z) - Complex.normSq (1 + z * κ) = 4 * z.im * κ.im := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.one_re, Complex.one_im]
        linear_combination (1 - (z.re * z.re + z.im * z.im)) * hκn
      have := mul_pos hz hki
      nlinarith
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h3
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3
  have hsm : ∀ z : ℂ, 0 < z.im → smap a b (endMob a b z) = z := by
    intro z hz
    have h0 := hκz z hz
    have hba' : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have e1 : endMob a b z - a = z * (b - a) / (κ + z) := by
      rw [endMob, ← hκ]; field_simp; ring
    have e2 : b - endMob a b z = κ * (b - a) / (κ + z) := by
      rw [endMob, ← hκ]; field_simp; ring
    rw [smap, ← hκ, e1, e2]
    field_simp
  refine ⟨⟨fun w hw => ?_, fun w hw => hmaps w (mem_ball_zero_iff.1 hw), fun v hv w hw h => ?_,
    fun z hz => ?_⟩, hinv⟩
  · have h1 := hbw w (mem_ball_zero_iff.1 hw)
    unfold smap
    exact (((differentiableAt_id.sub_const _).const_mul _).div
      (differentiableAt_id.const_sub _) h1).differentiableWithinAt
  · rw [← hinv v hv, h, hinv w hw]
  · exact ⟨endMob a b z, mem_ball_zero_iff.2 (hmb z hz), hsm z hz⟩

/-! ### Strip charts -/

/-- `h` is a conformal chart of `U` with the marked point `w₀` on the unit half circle, whose two
ends `0` and `∞` are where the gauges `δ₀` and `δ₁` tend to zero. -/
structure EndChart (U : Set ℂ) (w₀ : ℂ) (δ₀ δ₁ : ℂ → ℝ) (h : ℂ → ℂ) : Prop where
  conf : IsConformalBijection h H U
  mark : ∃ z ∈ H, ‖z‖ = 1 ∧ h z = w₀
  memlo : ∀ ε > 0, ∃ w ∈ U, δ₀ w < ε
  memhi : ∀ ε > 0, ∃ w ∈ U, δ₁ w < ε
  lo : ∀ q : ℕ → ℂ, (∀ n, q n ∈ U) → Tendsto (fun n => δ₀ (q n)) atTop (𝓝 0) →
    Tendsto (fun n => Function.invFunOn h H (q n)) atTop (𝓝 0)
  hi : ∀ q : ℕ → ℂ, (∀ n, q n ∈ U) → Tendsto (fun n => δ₁ (q n)) atTop (𝓝 0) →
    Tendsto (fun n => ‖Function.invFunOn h H (q n)‖) atTop atTop

/-! ### Measurable choices -/

private theorem measurable_first {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℕ → Prop}
    (hP : ∀ k, MeasurableSet {ω | P ω k}) : Measurable fun ω => sInf {k | P ω k} := by
  refine measurable_to_countable' fun j => ?_
  have e : (fun ω => sInf {k | P ω k}) ⁻¹' {j}
      = ({ω | P ω j} ∩ ⋂ i, ⋂ (_ : i < j), {ω | P ω i}ᶜ) ∪ ({_ω | j = 0} ∩ ⋂ i, {ω | P ω i}ᶜ) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff,
      mem_ofPred_eq]
    constructor
    · intro h
      by_cases hne : {k | P ω k}.Nonempty
      · left
        refine ⟨?_, fun i hi hPi => ?_⟩
        · have := Nat.sInf_mem hne
          rwa [h] at this
        · exact Nat.notMem_of_lt_sInf (h ▸ hi) hPi
      · right
        rw [not_nonempty_iff_eq_empty] at hne
        rw [hne, Nat.sInf_empty] at h
        exact ⟨h.symm, fun i hi => by
          have : i ∈ {k | P ω k} := hi
          rw [hne] at this
          exact this⟩
    · rintro (⟨hj, hmin⟩ | ⟨hj, hnone⟩)
      · exact le_antisymm (Nat.sInf_le hj) (le_csInf ⟨j, hj⟩ fun k hk =>
          not_lt.1 fun hlt => hmin k hlt hk)
      · have : {k | P ω k} = ∅ := eq_empty_iff_forall_notMem.2 fun i => hnone i
        rw [this, Nat.sInf_empty, hj]
  rw [e]
  refine MeasurableSet.union ((hP j).inter ?_) ((MeasurableSet.const _).inter ?_)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hP i).compl
  · exact MeasurableSet.iInter fun i => (hP i).compl

private theorem measurable_at_choice {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {f : ℕ → Ω → E} (hf : ∀ k, Measurable (f k)) {N : Ω → ℕ} (hN : Measurable N) :
    Measurable fun ω => f (N ω) ω :=
  (measurable_from_prod_countable_right (f := fun x : ℕ × Ω => f x.1 x.2) hf).comp
    (hN.prodMk measurable_id)

/-- **A measurable chart of a domain with two marked ends.** -/
theorem exists_measurable_endChart {Ω : Type*} [MeasurableSpace Ω] (U : Ω → Set ℂ) (w₀ : Ω → ℂ)
    (hUo : ∀ ω, IsOpen (U ω)) (hUc : ∀ ω, IsConnected (U ω)) (hsc : ∀ ω, IsSimplyConnected (U ω))
    (hne : ∀ ω, U ω ≠ univ) (hw₀ : Measurable w₀) (hw₀U : ∀ ω, w₀ ω ∈ U ω)
    (hmeas : ∀ (c : ℂ) (r : ℝ), MeasurableSet {ω | closedBall c r ⊆ U ω})
    (δ₀ δ₁ : Ω → ℂ → ℝ) (hm₀ : ∀ w, Measurable fun ω => δ₀ ω w) (hm₁ : ∀ w, Measurable fun ω => δ₁ ω w)
    (hc₀ : ∀ ω, Continuous (δ₀ ω)) (hc₁ : ∀ ω, Continuous (δ₁ ω))
    (hp₀ : ∀ ω w, 0 ≤ δ₀ ω w) (hp₁ : ∀ ω w, 0 ≤ δ₁ ω w) :
    ∃ g : Ω → ℂ → ℂ, (∀ z, Measurable fun ω => g ω z) ∧
      ∀ ω h, EndChart (U ω) (w₀ ω) (δ₀ ω) (δ₁ ω) h → EqOn h (g ω) H := by
  classical
  -- the domains with the marked point moved to `0`
  set V : Ω → Set ℂ := fun ω => Homeomorph.subRight (w₀ ω) '' U ω with hV
  have hmemV : ∀ ω z, z ∈ V ω ↔ z + w₀ ω ∈ U ω := by
    intro ω z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨z + w₀ ω, h, by simp⟩
  have hVmeas : ∀ (c : ℂ) (r : ℝ), MeasurableSet {ω | closedBall c r ⊆ V ω} := by
    intro c r
    rcases lt_or_ge r 0 with hr | hr
    · have : {ω | closedBall c r ⊆ V ω} = univ := by
        ext ω; simp [closedBall_eq_empty.2 hr]
      rw [this]; exact MeasurableSet.univ
    have hsh : ∀ ω, closedBall c r ⊆ V ω ↔ closedBall (c + w₀ ω) r ⊆ U ω := by
      intro ω
      constructor
      · intro h x hx
        have h1 : x - w₀ ω ∈ closedBall c r := by
          rw [mem_closedBall, dist_eq_norm] at hx ⊢
          convert hx using 2
          ring
        simpa using (hmemV ω _).1 (h h1)
      · intro h x hx
        refine (hmemV ω x).2 (h ?_)
        rw [mem_closedBall, dist_eq_norm] at hx ⊢
        convert hx using 2
        ring
    have e : {ω | closedBall c r ⊆ V ω} = ⋃ m : ℕ, ⋃ k : ℕ,
        ({ω | dist (TopologicalSpace.denseSeq ℂ k) (c + w₀ ω) < 1 / (m + 1)} ∩
          {ω | closedBall (TopologicalSpace.denseSeq ℂ k) (r + 1 / (m + 1)) ⊆ U ω}) := by
      ext ω
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, hsh]
      constructor
      · intro h
        obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (c + w₀ ω) r).exists_cthickening_subset_open
          (hUo ω) h
        rw [cthickening_closedBall hδ.le hr] at hsub
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
        have hm0 : (0 : ℝ) < 1 / (m + 1) := by positivity
        obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt (c + w₀ ω) hm0
        rw [dist_comm] at hk
        refine ⟨m, k, hk, fun x hx => hsub ?_⟩
        rw [mem_closedBall] at hx ⊢
        have := dist_triangle x (TopologicalSpace.denseSeq ℂ k) (c + w₀ ω)
        linarith
      · rintro ⟨m, k, hk, h⟩ x hx
        refine h ?_
        rw [mem_closedBall] at hx ⊢
        have := dist_triangle x (c + w₀ ω) (TopologicalSpace.denseSeq ℂ k)
        rw [dist_comm (c + w₀ ω)] at this
        linarith
    rw [e]
    refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ (hmeas _ _)
    exact measurableSet_lt (measurable_const.dist (measurable_const.add hw₀)) measurable_const
  obtain ⟨Φ, hΦ, -, hΦm⟩ := InteractingSLE.exists_measurable_normalizedChart (U := V) (a := 0)
    (fun ω => (Homeomorph.subRight (w₀ ω)).isOpenMap _ (hUo ω))
    (fun ω => (hUc ω).image _ (Homeomorph.subRight (w₀ ω)).continuous.continuousOn)
    (fun ω => (Homeomorph.subRight (w₀ ω)).isSimplyConnected_image.2 (hsc ω))
    (fun ω h => by
      refine hne ω (eq_univ_of_forall fun x => ?_)
      have : x - w₀ ω ∈ V ω := h ▸ mem_univ _
      simpa using (hmemV ω _).1 this)
    (fun ω => (hmemV ω 0).2 (by simpa using hw₀U ω)) hVmeas
  set d : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with hd
  have hdense : DenseRange d := TopologicalSpace.denseRange_denseSeq ℂ
  set F : Ω → ℂ → ℂ := fun ω w => Φ ω (w - w₀ ω) with hF
  have hFbij : ∀ ω, IsConformalBijection (F ω) (U ω) (ball 0 1) := by
    intro ω
    have hsub : IsConformalBijection (fun w => w - w₀ ω) (U ω) (V ω) :=
      ⟨(differentiable_id.sub_const _).differentiableOn,
        ⟨fun w hw => (hmemV ω _).2 (by simpa using hw), fun _ _ _ _ h => sub_left_inj.1 h,
          fun w hw => ⟨w + w₀ ω, (hmemV ω w).1 hw, by simp⟩⟩⟩
    exact conf_comp hsub (hΦ ω).1
  have hF0 : ∀ ω, F ω (w₀ ω) = 0 := fun ω => by
    simp only [hF, sub_self]
    exact (hΦ ω).2.1
  have hmemU : ∀ k, MeasurableSet {ω | d k ∈ U ω} := by
    intro k
    have e : {ω | d k ∈ U ω} = {ω | closedBall (d k) 0 ⊆ U ω} := by
      ext ω; simp
    rw [e]; exact hmeas _ _
  -- the values of the chart at the points of the dense sequence
  have hFd : ∀ k, Measurable fun ω => if d k ∈ U ω then F ω (d k) else 0 := by
    intro k
    set e : ℕ → Ω → ℂ := fun m ω => d (sInf {j | dist (d j) (d k - w₀ ω) < 1 / (m + 1)}) with he
    have hem : ∀ m, Measurable (e m) := fun m =>
      (measurable_from_nat (f := d)).comp (measurable_first fun j =>
        measurableSet_lt (measurable_const.dist (measurable_const.sub hw₀)) measurable_const)
    have het : ∀ ω, Tendsto (fun m => e m ω) atTop (𝓝 (d k - w₀ ω)) := by
      intro ω
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat)
      have hne' : {j | dist (d j) (d k - w₀ ω) < 1 / (m + 1)}.Nonempty := by
        have hm0 : (0 : ℝ) < 1 / (m + 1) := by positivity
        obtain ⟨j, hj⟩ := hdense.exists_dist_lt (d k - w₀ ω) hm0
        exact ⟨j, by rwa [mem_ofPred_eq, dist_comm]⟩
      exact (Nat.sInf_mem hne').le
    have hlim : ∀ ω, d k ∈ U ω → Tendsto (fun m => Φ ω (e m ω)) atTop (𝓝 (F ω (d k))) := by
      intro ω h
      have hV' : d k - w₀ ω ∈ V ω := (hmemV ω _).2 (by simpa using h)
      have hVo : IsOpen (V ω) := (Homeomorph.subRight (w₀ ω)).isOpenMap _ (hUo ω)
      exact ((hΦ ω).1.1.continuousOn.continuousAt (hVo.mem_nhds hV')).tendsto.comp (het ω)
    have hmk : ∀ m, Measurable fun ω => Φ ω (e m ω) := fun m =>
      measurable_at_choice (f := fun j ω => Φ ω (d j)) (fun j => hΦm (d j))
        (measurable_first fun j => measurableSet_lt
          (measurable_const.dist (measurable_const.sub hw₀)) measurable_const)
    refine measurable_of_tendsto_metrizable
      (f := fun m ω => if d k ∈ U ω then Φ ω (e m ω) else 0)
      (fun m => Measurable.ite (hmemU k) (hmk m) measurable_const) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases h : d k ∈ U ω
    · simpa only [if_pos h] using hlim ω h
    · simp only [if_neg h]
      exact tendsto_const_nhds
  -- the two end values
  set qI : (Ω → ℂ → ℝ) → ℕ → Ω → ℕ := fun δ n ω =>
    sInf {k | d k ∈ U ω ∧ δ ω (d k) < 1 / (n + 1)} with hqI
  have hqm : ∀ δ : Ω → ℂ → ℝ, (∀ w, Measurable fun ω => δ ω w) → ∀ n, Measurable (qI δ n) :=
    fun δ hδ n => measurable_first fun k => (hmemU k).inter
      (measurableSet_lt (hδ _) measurable_const)
  have hqs : ∀ (δ : Ω → ℂ → ℝ) ω, Continuous (δ ω) → (∀ ε > 0, ∃ w ∈ U ω, δ ω w < ε) → ∀ n,
      d (qI δ n ω) ∈ U ω ∧ δ ω (d (qI δ n ω)) < 1 / (n + 1) := by
    intro δ ω hδ hmem n
    have hm0 : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hne' : {k | d k ∈ U ω ∧ δ ω (d k) < 1 / (n + 1)}.Nonempty := by
      obtain ⟨x, hx, hxp⟩ := hmem _ hm0
      have ho : IsOpen (U ω ∩ δ ω ⁻¹' Iio (1 / (n + 1))) := (hUo ω).inter (isOpen_Iio.preimage hδ)
      obtain ⟨k, hk⟩ := hdense.exists_mem_open ho ⟨x, hx, hxp⟩
      exact ⟨k, hk.1, hk.2⟩
    exact Nat.sInf_mem hne'
  set endv : (Ω → ℂ → ℝ) → Ω → ℂ := fun δ ω =>
    limUnder atTop (fun n => if d (qI δ n ω) ∈ U ω then F ω (d (qI δ n ω)) else 0) with hendv
  have hendm : ∀ δ : Ω → ℂ → ℝ, (∀ w, Measurable fun ω => δ ω w) → Measurable (endv δ) := by
    intro δ hδ
    have hm : ∀ n, Measurable fun ω => if d (qI δ n ω) ∈ U ω then F ω (d (qI δ n ω)) else 0 :=
      fun n => measurable_at_choice (f := fun k ω => if d k ∈ U ω then F ω (d k) else 0) hFd
        (hqm δ hδ n)
    exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hm n).stronglyMeasurable).measurable
  -- the Möbius map and the inverse chart
  set M : Ω → ℂ → ℂ := fun ω z => endMob (endv δ₀ ω) (endv δ₁ ω) z with hM
  have hMm : ∀ z, Measurable fun ω => M ω z := by
    intro z
    have hk : Measurable fun ω => kap (endv δ₀ ω) (endv δ₁ ω) := by
      have harg : Measurable fun ω => (endv δ₁ ω / endv δ₀ ω).arg :=
        Complex.measurable_arg.comp ((hendm δ₁ hm₁).div (hendm δ₀ hm₀))
      have hcis : Measurable fun ω => cis ((endv δ₁ ω / endv δ₀ ω).arg / 2) := by
        have : Continuous fun u : ℝ => cis u := by unfold cis; fun_prop
        exact this.measurable.comp (harg.div_const 2)
      unfold kap
      exact Measurable.ite (measurableSet_lt measurable_const harg) hcis hcis.neg
    simp only [hM, endMob]
    exact ((hk.mul (hendm δ₀ hm₀)).add ((hendm δ₁ hm₁).const_mul z)).div (hk.add_const z)
  set rI : ℂ → ℕ → Ω → ℕ := fun z m ω =>
    sInf {k | d k ∈ U ω ∧ dist (if d k ∈ U ω then F ω (d k) else 0) (M ω z) < 1 / (m + 1)} with hrI
  set g : Ω → ℂ → ℂ := fun ω z => limUnder atTop (fun m => d (rI z m ω)) with hg
  have hgm : ∀ z, Measurable fun ω => g ω z := by
    intro z
    have hm : ∀ m, Measurable fun ω => d (rI z m ω) := fun m =>
      (measurable_from_nat (f := d)).comp (measurable_first fun k => (hmemU k).inter
        (measurableSet_lt ((hFd k).dist (hMm z)) measurable_const))
    exact (StronglyMeasurable.limUnder (l := atTop) fun m => (hm m).stronglyMeasurable).measurable
  refine ⟨g, hgm, fun ω h hh z hz => ?_⟩
  -- the chart `h` seen in the disk
  have hM2 := conf_comp hh.conf (hFbij ω)
  obtain ⟨u, α, hu, hα, he⟩ := disk_auto (conf_comp icay_bij hM2)
  have hM2eq : ∀ x ∈ H, F ω (h x) = blas u α (cay x) := by
    intro x hx
    have h1 := he (mem_ball_zero_iff.2 (cay_norm hx))
    simp only [Function.comp_apply, icay_cay hx] at h1
    exact h1
  set a : ℂ := blas u α (-1) with ha
  set b : ℂ := blas u α 1 with hb
  have hunit : ∀ v : ℂ, ‖v‖ = 1 → ‖blas u α v‖ = 1 := by
    intro v hv
    have h0 := blas_den hu hα hv.le
    have e : ‖u * v + α‖ = ‖1 + conj α * u * v‖ := by
      have h1 : Complex.normSq (u * v + α) = Complex.normSq (1 + conj α * u * v) := by
        have hx : Complex.normSq (u * v) = 1 := by
          rw [Complex.normSq_eq_norm_sq, norm_mul, hu, hv]; norm_num
        set x := u * v with hx'
        have e1 : conj α * u * v = conj α * x := by rw [hx', mul_assoc]
        rw [e1]
        rw [Complex.normSq_apply] at hx
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
        linear_combination (1 - (α.re * α.re + α.im * α.im)) * hx
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
    rw [blas, norm_div, e, div_self (norm_ne_zero_iff.2 h0)]
  have han : ‖a‖ = 1 := hunit _ (by simp)
  have hbn : ‖b‖ = 1 := hunit _ (by simp)
  have hab : a ≠ b := by
    intro e
    rw [ha, hb, blas, blas, div_eq_div_iff (blas_den hu hα (by simp)) (blas_den hu hα (by simp))] at e
    have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
    have h1 : 1 - conj α * α ≠ 0 := by
      apply one_sub_ne
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg α]
    have h2 : (2 : ℂ) * u * (1 - conj α * α) = 0 := by linear_combination -e
    exact h1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hu0))
  have hcont : ∀ v : ℂ, ‖v‖ ≤ 1 → Tendsto (blas u α) (𝓝 v) (𝓝 (blas u α v)) := fun v hv =>
    (blas_cont hu hα hv).tendsto
  have hcayc : Tendsto cay (𝓝 0) (𝓝 (-1)) := by
    have h0 : ContinuousAt cay 0 := by
      unfold cay
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have e : cay 0 = -1 := by rw [cay, zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]
    have := h0.tendsto
    rwa [e] at this
  have hinvH : ∀ x ∈ U ω, Function.invFunOn h H x ∈ H ∧ h (Function.invFunOn h H x) = x := by
    intro x hx
    have := hh.conf.2.surjOn hx
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hendlo : endv δ₀ ω = a := by
    have hq := hqs δ₀ ω (hc₀ ω) hh.memlo
    have ht : Tendsto (fun n => δ₀ ω (d (qI δ₀ n ω))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => hp₀ _ _) (fun n => (hq n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := hh.lo _ (fun n => (hq n).1) ht
    have h2 := (hcont (-1) (by simp)).comp (hcayc.comp h1)
    refine Tendsto.limUnder_eq (h2.congr fun n => ?_)
    obtain ⟨hm, he'⟩ := hinvH _ (hq n).1
    simp only [Function.comp_apply, if_pos (hq n).1]
    rw [← hM2eq _ hm, he']
  have hendhi : endv δ₁ ω = b := by
    have hq := hqs δ₁ ω (hc₁ ω) hh.memhi
    have ht : Tendsto (fun n => δ₁ ω (d (qI δ₁ n ω))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => hp₁ _ _) (fun n => (hq n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := hh.hi _ (fun n => (hq n).1) ht
    have h1' : Tendsto (fun n => Function.invFunOn h H (d (qI δ₁ n ω))) atTop
        (comap norm atTop ⊓ 𝓟 H) :=
      tendsto_inf.2 ⟨tendsto_comap_iff.2 h1, tendsto_principal.2
        (Eventually.of_forall fun n => (hinvH _ (hq n).1).1)⟩
    have h2 := (hcont 1 (by simp)).comp (tendsto_cay_infty.comp h1')
    refine Tendsto.limUnder_eq (h2.congr fun n => ?_)
    obtain ⟨hm, he'⟩ := hinvH _ (hq n).1
    simp only [Function.comp_apply, if_pos (hq n).1]
    rw [← hM2eq _ hm, he']
  -- the chart in the disk is the Möbius map
  have hsm := smap_bij han hbn hab
  have hQ := conf_comp hM2 hsm.1
  have hQ0 : Tendsto (smap a b ∘ F ω ∘ h) (𝓝[H] 0) (𝓝 0) := by
    have h1 : Tendsto (F ω ∘ h) (𝓝[H] 0) (𝓝 a) := by
      refine ((hcont (-1) (by simp)).comp (hcayc.mono_left nhdsWithin_le_nhds)).congr'
        (eventually_nhdsWithin_of_forall fun x hx => ?_)
      exact (hM2eq x hx).symm
    have h2 : ContinuousAt (smap a b) a := by
      unfold smap
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 (Ne.symm hab))
    have e : smap a b a = 0 := by simp [smap]
    have := h2.tendsto.comp h1
    rwa [e] at this
  have hQinf : Tendsto (smap a b ∘ F ω ∘ h) (comap norm atTop ⊓ 𝓟 H) (comap norm atTop) := by
    have h1 : Tendsto (F ω ∘ h) (comap norm atTop ⊓ 𝓟 H) (𝓝[ball 0 1] b) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.eventually_inf_principal.2
        (Eventually.of_forall fun x hx => hM2.2.mapsTo hx)⟩
      refine ((hcont 1 (by simp)).comp tendsto_cay_infty).congr'
        (Filter.eventually_inf_principal.2 (Eventually.of_forall fun x hx => (hM2eq x hx).symm))
    refine tendsto_comap_iff.2 ?_
    have h3 : Tendsto (fun w : ℂ => ‖b - w‖) (𝓝[ball 0 1] b) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
      · have : Continuous fun w : ℂ => ‖b - w‖ := by fun_prop
        have h := this.tendsto b
        simp only [sub_self, norm_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · refine norm_pos_iff.2 fun e => ?_
        rw [sub_eq_zero] at e
        rw [mem_ball_zero_iff, ← e, hbn] at hw
        exact lt_irrefl _ hw
    have h4 : Tendsto (fun w : ℂ => ‖kap a b * (w - a)‖) (𝓝[ball 0 1] b) (𝓝 ‖kap a b * (b - a)‖) := by
      have : Continuous fun w : ℂ => ‖kap a b * (w - a)‖ := by fun_prop
      exact (this.tendsto b).mono_left nhdsWithin_le_nhds
    have h5 : 0 < ‖kap a b * (b - a)‖ := by
      rw [norm_mul, (kap_spec han hbn hab).1, one_mul]
      exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hab))
    have h6 := h4.pos_mul_atTop h5 (tendsto_inv_nhdsGT_zero.comp h3)
    refine (h6.comp h1).congr fun x => ?_
    simp [smap, norm_div, div_eq_mul_inv]
  obtain ⟨t, ht, hQt⟩ := eq_smul_of_ends hQ hQ0 hQinf
  obtain ⟨z₁, hz₁, hn₁, hw₁⟩ := hh.mark
  have ht1 : t = 1 := by
    have h1 := hQt hz₁
    simp only [Function.comp_apply, hw₁, hF0] at h1
    have h2 := congrArg norm h1
    obtain ⟨hk, -, hbk⟩ := kap_spec han hbn hab
    have e : ‖smap a b 0‖ = 1 := by
      rw [smap, norm_div, norm_mul, hk, one_mul, zero_sub, norm_neg, han, sub_zero, hbn, div_one]
    rw [e, norm_mul, hn₁, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le] at h2
    exact h2.symm
  have hmain : ∀ x ∈ H, F ω (h x) = M ω x := by
    intro x hx
    have h1 := hQt hx
    simp only [Function.comp_apply, ht1, Complex.ofReal_one, one_mul] at h1
    have h2 := hsm.2 _ (hM2.2.mapsTo hx)
    simp only [Function.comp_apply] at h2
    rw [h1] at h2
    simp only [hM, hendlo, hendhi]
    exact h2.symm
  -- the limit of the chosen points
  have hzU : h z ∈ U ω := hh.conf.2.mapsTo hz
  have hMz : M ω z = F ω (h z) := (hmain z hz).symm
  have hFo : ContinuousOn (F ω) (U ω) := (hFbij ω).1.continuousOn
  have hr : ∀ m, d (rI z m ω) ∈ U ω ∧ dist (F ω (d (rI z m ω))) (M ω z) < 1 / (m + 1) := by
    intro m
    have hm0 : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hne' : {k | d k ∈ U ω ∧
        dist (if d k ∈ U ω then F ω (d k) else 0) (M ω z) < 1 / (m + 1)}.Nonempty := by
      have ho := hFo.isOpen_inter_preimage (hUo ω) (Metric.isOpen_ball (x := M ω z) (ε := 1 / (m + 1)))
      obtain ⟨k, hk⟩ := hdense.exists_mem_open ho ⟨h z, hzU, by
        rw [mem_preimage, hMz]; exact mem_ball_self hm0⟩
      refine ⟨k, hk.1, ?_⟩
      rw [if_pos hk.1]; exact hk.2
    have := Nat.sInf_mem hne'
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    rwa [if_pos this.1] at h2
  have hinvF := InteractingSLE.isConformalBijection_invFunOn (hUo ω) (hFbij ω)
  have hlim : Tendsto (fun m => d (rI z m ω)) atTop (𝓝 (h z)) := by
    have h1 : Tendsto (fun m => F ω (d (rI z m ω))) atTop (𝓝 (M ω z)) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => (hr m).2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
    have hMb : M ω z ∈ ball (0 : ℂ) 1 := hMz ▸ (hFbij ω).2.mapsTo hzU
    have h2 := (hinvF.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hMb)).tendsto.comp h1
    have e : Function.invFunOn (F ω) (U ω) (M ω z) = h z := by
      rw [hMz]
      exact (hFbij ω).2.invOn_invFunOn.1 hzU
    rw [e] at h2
    exact h2.congr fun m => (hFbij ω).2.invOn_invFunOn.1 (hr m).1
  exact (hlim.limUnder_eq).symm

end IGBlueprint.Lib.N46_1

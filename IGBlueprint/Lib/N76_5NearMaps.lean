import IGBlueprint.Lib.N76_5Radial
import IGBlueprint.Lib.N8_2ArcFarChart
import IGBlueprint.Lib.KoebeArea
import IGBlueprint.Lib.N76_5SeamGeom
import IGBlueprint.Lib.N79_1RingUnique

/-!
Lemma 76.5, the deterministic part of the near field bound.  If the plane field `k` of a cone
sample pulled back by a map which is univalent on a large disc is a fixed field `h`, and `k` reads
the smoothed axis on the radial tests, then the smoothed axis is bounded near the image of `1`, by
a constant which depends only on `h`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.N765

open IGBlueprint LQGMetric IGBlueprint.Lib.N76_4Cone
open QuantumZipper.CA.Koebe (koebeGrowthConst koebeGrowthConst_pos)

/-- A map univalent on a large disc, fixing `0` and `1`, is near the identity on a smaller one. -/
lemma near_id {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 16 ≤ R ∧ ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) → InjOn G (ball 0 R) →
      G 0 = 0 → G 1 = 1 → ∀ w : ℂ, ‖w‖ ≤ 8 → ‖G w - w‖ ≤ η := by
  set c : ℝ := 2 * koebeGrowthConst + 2 with hc
  have hc0 : 0 < c := by have := koebeGrowthConst_pos; rw [hc]; linarith
  set R : ℝ := max (max 16 (2 * c)) (144 * c / η) with hR
  have h16 : (16:ℝ) ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2c : 2 * c ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have h144 : 144 * c / η ≤ R := le_max_right _ _
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) h16
  refine ⟨R, h16, fun G hd hi h0 h1 w hw => ?_⟩
  set a := deriv G 0 with ha
  have hbound : ∀ w : ℂ, ‖w‖ ≤ 8 → ‖G w - a * w‖ ≤ c * ‖a‖ * ‖w‖ ^ 2 / R := fun w hw =>
    IGBlueprint.Lib.N8_2Arc.koebe_near hR0 hd hi h0 (le_trans hw (by linarith))
  have hcR : c / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR0]; linarith
  have h1' := hbound 1 (by rw [norm_one]; norm_num)
  rw [h1, mul_one, norm_one, one_pow, mul_one] at h1'
  have ha1 : ‖1 - a‖ ≤ c / R * ‖a‖ := h1'.trans_eq (by ring)
  have ha2 : ‖a‖ ≤ 2 := by
    have h2 : ‖a‖ - 1 ≤ ‖1 - a‖ := by
      rw [norm_sub_rev, ← norm_one (α := ℂ)]; exact norm_sub_norm_le _ _
    nlinarith [norm_nonneg a, mul_le_mul_of_nonneg_right hcR (norm_nonneg a)]
  have ha3 : ‖a - 1‖ ≤ c / R * 2 := by
    rw [norm_sub_rev]
    exact ha1.trans (mul_le_mul_of_nonneg_left ha2 (div_nonneg hc0.le hR0.le))
  have e : G w - w = (G w - a * w) + (a - 1) * w := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have t1 : ‖G w - a * w‖ ≤ c * 2 * 8 ^ 2 / R := by
    refine (hbound w hw).trans (div_le_div_of_nonneg_right ?_ hR0.le)
    gcongr
  have t2 : ‖a - 1‖ * ‖w‖ ≤ c / R * 2 * 8 :=
    mul_le_mul ha3 hw (norm_nonneg _) (by positivity)
  refine (add_le_add t1 t2).trans ?_
  have e2 : c * 2 * 8 ^ 2 / R + c / R * 2 * 8 = 144 * c / R := by ring
  rw [e2, div_le_iff₀ hR0]
  rw [div_le_iff₀ hη] at h144
  linarith

/-- Near the identity on the disc of radius `8`: the derivatives, and the image of the disc of
radius `3`. -/
lemma near_id_facts {G : ℂ → ℂ} {R η : ℝ} (hR : 16 ≤ R) (hd : DifferentiableOn ℂ G (ball 0 R))
    (hi : InjOn G (ball 0 R)) (h0 : G 0 = 0) (hη : 0 ≤ η) (hη1 : η ≤ 1/14)
    (hclose : ∀ w : ℂ, ‖w‖ ≤ 8 → ‖G w - w‖ ≤ η) :
    (∀ z : ℂ, ‖z‖ < 4 → ‖deriv G z - 1‖ ≤ 1/8) ∧
    (∀ z : ℂ, ‖z‖ < 3 → ‖deriv (deriv G) z‖ ≤ 1) ∧
    ball (0:ℂ) (3 - η) ⊆ G '' ball 0 3 := by
  have h8R : ball (0:ℂ) 16 ⊆ ball 0 R := ball_subset_ball hR
  have hG' : DifferentiableOn ℂ (fun z => G z - z) (ball 0 R) := hd.sub differentiableOn_id
  have h1 : ∀ z : ℂ, ‖z‖ < 4 → ‖deriv G z - 1‖ ≤ 1/8 := by
    intro z hz
    have hsub : closedBall z 4 ⊆ ball (0:ℂ) R := by
      refine subset_trans (fun w hw => ?_) h8R
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w z
      linarith
    have hda : DiffContOnCl ℂ (fun z => G z - z) (ball z 4) :=
      DifferentiableOn.diffContOnCl_ball hG' hsub
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 4) hda
      (C := η) (fun w hw => hclose w (by
        rw [mem_sphere, dist_eq_norm] at hw
        have := norm_le_insert' w z
        linarith))
    have hzR : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.2 (by linarith)
    have hdz : DifferentiableAt ℂ G z := hd.differentiableAt (isOpen_ball.mem_nhds hzR)
    have e : deriv (fun z => G z - z) z = deriv G z - 1 :=
      (hdz.hasDerivAt.sub (hasDerivAt_id z)).deriv
    rw [e] at h
    exact h.trans (by linarith)
  refine ⟨h1, fun z hz => ?_, ?_⟩
  · have hsub : closedBall z (1/2) ⊆ ball (0:ℂ) R := by
      refine subset_trans (fun w hw => ?_) h8R
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w z
      linarith
    have hDd : DifferentiableOn ℂ (fun z => deriv G z - 1) (ball 0 R) :=
      ((hd.analyticOnNhd isOpen_ball).deriv.differentiableOn).sub (differentiableOn_const _)
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/2)
      (DifferentiableOn.diffContOnCl_ball hDd hsub) (C := 1/8) (fun w hw => h1 w (by
        rw [mem_sphere, dist_eq_norm] at hw
        have := norm_le_insert' w z
        linarith))
    rw [deriv_sub_const] at h
    exact h.trans (by norm_num)
  · exact IGBlueprint.Lib.N76_5Seam.ball_subset_image (ρ := 3) (R := 8) (by norm_num) hη
      (by linarith) (hd.mono (ball_subset_ball (by linarith)))
      (hi.mono (ball_subset_ball (by linarith))) h0 fun w hw => hclose w (by linarith)

/-- The radial test at height `t` is a dilate of the one at height `0`. -/
lemma radTest_dilate (φ : ℝ → ℝ) (t : ℝ) (w : ℂ) :
    radTest φ t w = Real.exp (2*t) * radTest φ 0 ((Real.exp t : ℂ) * w) := by
  by_cases hw : w = 0
  · simp [hw, radTest]
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hn : ‖(Real.exp t : ℂ) * w‖ = Real.exp t * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  unfold radTest
  rw [hn, Real.log_mul (Real.exp_ne_zero _) h0.ne', Real.log_exp,
    show -(t + Real.log ‖w‖) - 0 = -Real.log ‖w‖ - t by ring,
    show Real.exp (2*t) = Real.exp t ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
  have := Real.exp_ne_zero t
  field_simp

/-- Bounds on the radial tests at heights in `[-1,1]`. -/
lemma radTest_bounds {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo (0:ℝ) 1) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ ∀ t ∈ Icc (-1:ℝ) 1,
      (∀ w, |radTest φ t w| ≤ M) ∧ (∀ w, ‖fderiv ℝ (radTest φ t) w‖ ≤ D) ∧
      ∀ w, radTest φ t w ≠ 0 → Real.exp (-2) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp 1 := by
  have hc := radTest_contDiff hφ hφs 0
  have hcs : HasCompactSupport (radTest φ 0) := (radT hφ hφs 0).hasCompactSupport
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hc.continuous
  obtain ⟨D, hD⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨Real.exp 2 * M, Real.exp 2 * D * Real.exp 1, by positivity, by positivity,
    fun t ht => ⟨fun w => ?_, fun w => ?_, fun w hw => ?_⟩⟩
  · rw [radTest_dilate, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith [ht.2])) (hM _) (abs_nonneg _)
      (Real.exp_nonneg _)
  · set L : ℂ →L[ℝ] ℂ := (Real.exp t) • ContinuousLinearMap.id ℝ ℂ with hL
    have e : radTest φ t = fun w => Real.exp (2*t) * radTest φ 0 (L w) := by
      funext z
      rw [radTest_dilate]
      simp [hL, Complex.real_smul]
    have h : HasFDerivAt (radTest φ t)
        (Real.exp (2*t) • (fderiv ℝ (radTest φ 0) (L w)).comp L) w := by
      rw [e]
      exact (((hc.differentiable (by simp)) (L w)).hasFDerivAt.comp w L.hasFDerivAt).const_mul _
    rw [h.fderiv, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_assoc (Real.exp 2)]
    refine mul_le_mul (Real.exp_le_exp.2 (by linarith [ht.2])) ?_ (norm_nonneg _)
      (Real.exp_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hD _) ?_ (norm_nonneg _) hD0)
    rw [hL, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (Real.exp_le_exp.2 ht.2)
  · have h := radTest_mem hφs hw
    refine ⟨(Real.exp_le_exp.2 (by linarith [ht.2])).trans (norm_pos_of_mem h), ?_⟩
    have h1 : ‖w‖ ≤ Real.exp (-t) := by simpa [annulus, dist_zero_right] using h.1
    exact h1.trans (Real.exp_le_exp.2 (by linarith [ht.1]))

/-- Change of variables by a univalent map, with the Jacobian `|G'|²`. -/
lemma integral_conf {G : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hd : DifferentiableOn ℂ G S)
    (hi : InjOn G S) (g : ℂ → ℝ) :
    ∫ w in G '' S, g w = ∫ z in S, ‖deriv G z‖ ^ 2 * g (G z) := by
  let L : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    LinearMap.toContinuousLinearMap (Algebra.lmul ℝ ℂ (deriv G z) : ℂ →ₗ[ℝ] ℂ)
  have hder : ∀ z ∈ S, HasFDerivWithinAt G (L z) S z := by
    intro z hz
    have h := ((hd.differentiableAt (hS.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    refine (h.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [L, mul_comm]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet hder hi g]
  refine setIntegral_congr_fun hS.measurableSet fun z _ => ?_
  have e : (L z).det = ‖deriv G z‖ ^ 2 := by
    change LinearMap.det (Algebra.lmul ℝ ℂ (deriv G z) : ℂ →ₗ[ℝ] ℂ) = _
    exact IGBlueprint.Lib.KoebeArea.det_complex_lmul _
  simp only [e, abs_pow, abs_norm, smul_eq_mul]

set_option maxHeartbeats 1600000 in
/-- **The deterministic bound.**  The constants depend on the fixed field `h` and the point `z1`
only.  `B` collects the points outside the disc where `F` may fail to be differentiable. -/
theorem smoothedAxis_bound_of_univalent {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ Ioo (0:ℝ) 1) (hφ0 : ∀ v, 0 ≤ φ v) (hint : ∫ v, φ v = 1) (Q : ℝ)
    (h : PlaneField)
    (hh : NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) h)) (z1 : ℂ) (hz1 : z1 ≠ 0) :
    ∃ R C : ℝ, ‖z1‖ < R ∧ 0 < C ∧ ∀ (F : ℂ → ℂ) (V : Window) (k : PlaneField) (a : C(ℝ, ℝ))
      (B : Set ℂ), B.Finite → Disjoint B (ball 0 R) →
      points V ⊆ {z : ℂ | z ≠ 0} → ball 0 R \ {0} ⊆ points V →
      DifferentiableOn ℂ F (ball 0 R) → InjOn F (ball 0 R) →
      DifferentiableOn ℂ F (points V \ B) → InjOn F (points V \ B) → F 0 = 0 →
      PullAdd (V := V) F (fun z => Q * Real.log ‖deriv F z‖) k (restrictField V h) →
      (∀ y : ℚ, k (radT hφ hφs y)
          = smoothedAxis φ a y + Q * (y + ∫ v, v * φ v)) →
      ∀ y ∈ Icc (-Real.log ‖F z1‖ - 1) (-Real.log ‖F z1‖ + 1), |smoothedAxis φ a y| ≤ C := by
  set ρ : ℝ := ‖z1‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hz1
  have hz1' : z1⁻¹ ≠ 0 := inv_ne_zero hz1
  have hρn : ‖z1⁻¹‖ = ρ⁻¹ := norm_inv z1
  set η : ℝ := Real.exp (-2) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have he2 : Real.exp (-2) ≤ 1/7 := by
    have h1 : (7:ℝ) ≤ Real.exp 2 := by
      have h2 := Real.exp_one_gt_d9
      have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [h3]; nlinarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hη1 : η ≤ 1/14 := by rw [hη]; linarith
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  obtain ⟨R0, hR16, hnear⟩ := near_id hη0
  obtain ⟨M, D, hM0, hD0, hb⟩ := radTest_bounds hφ hφs
  set K1 : Set ℂ := closedBall 0 3 ∩ (ball 0 (Real.exp (-2) / 2))ᶜ with hK1
  have hK1k : IsCompact K1 :=
    (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have hK1ne : ∀ z ∈ K1, z ≠ 0 := by
    intro z hz e
    refine hz.2 (mem_ball_zero_iff.2 ?_)
    rw [e, norm_zero]; positivity
  set K : Set ℂ := (fun w => z1 * w) '' K1 with hK
  have hKk : IsCompact K := hK1k.image (continuous_const.mul continuous_id)
  have hKne : ∀ z ∈ K, z ≠ 0 := by
    rintro _ ⟨w, hw, rfl⟩
    exact mul_ne_zero hz1 (hK1ne w hw)
  have hKU : K ⊆ points (win {z : ℂ | z ≠ 0}) := by
    show K ⊆ interior {z : ℂ | z ≠ 0}
    rw [isOpen_ne.interior_eq]
    exact hKne
  obtain ⟨Ch, hCh, hbound⟩ := hh K hKU hKk
  set Mu : ℝ := 4 * M with hMu
  set Du : ℝ := 8 * D + 4 * M with hDu
  have hMu0 : 0 ≤ Mu := by positivity
  have hDu0 : 0 ≤ Du := by positivity
  set k0 : ℝ≥0∞ := ENNReal.ofReal ((2 * π) ^ 2 * (4 * π ^ 2) ^ (1/8 : ℝ)) with hk0
  set I : ℝ≥0∞ := ENNReal.ofReal ((Mu / ρ ^ 2) ^ 2) * volume (ball (0:ℂ) (3 * ρ)) with hI
  set J : ℝ≥0∞ := ENNReal.ofReal ((Du / ρ ^ 3) ^ 2) * volume (ball (0:ℂ) (3 * ρ)) with hJ
  have hIf : I ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hJf : J ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  set S : ℝ := (k0 * (I + (I + J + J))).toReal with hS
  have hSf : k0 * (I + (I + J + J)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hIf, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hIf, hJf⟩, hJf⟩⟩)
  set μ1 : ℝ := ∫ v, v * φ v with hμ1
  set C : ℝ := Real.sqrt (Ch * S) + |Q| * (1 + |μ1| + 1 + |Real.log ρ|) + 1 with hC
  have hC0 : 0 < C := by
    have h1 := Real.sqrt_nonneg (Ch * S)
    have h2 : 0 ≤ |Q| * (1 + |μ1| + 1 + |Real.log ρ|) := by positivity
    rw [hC]; linarith
  set R : ℝ := R0 * ρ with hR
  have hρR : 3 * ρ < R := by
    rw [hR]; exact mul_lt_mul_of_pos_right (by linarith) hρ0
  have hz1R : ‖z1‖ < R := by rw [← hρ]; linarith
  refine ⟨R, C, hz1R, hC0, fun F V k a B hB hBR hV0 hVb hFd hFi hFVd hFV hF0 hpull hrad => ?_⟩
  have hR0 : 0 < R := lt_trans (by positivity) hρR
  have h1R : z1 ∈ ball (0:ℂ) R := mem_ball_zero_iff.2 hz1R
  set v : ℂ := F z1 with hv
  have hv0 : v ≠ 0 := by
    intro e
    have := hFi h1R (mem_ball_self hR0) (by rw [← hv, e, hF0])
    exact hz1 this
  set G : ℂ → ℂ := fun w => F (z1 * w) / v with hG
  have hmapR : ∀ w ∈ ball (0:ℂ) R0, z1 * w ∈ ball (0:ℂ) R := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, ← hρ, hR, mul_comm R0]
    exact mul_lt_mul_of_pos_left hw hρ0
  have hGd : DifferentiableOn ℂ G (ball 0 R0) :=
    (hFd.comp (differentiableOn_id.const_mul z1) hmapR).div_const v
  have hGi : InjOn G (ball 0 R0) := fun x hx y hy e =>
    mul_left_cancel₀ hz1 (hFi (hmapR x hx) (hmapR y hy) ((div_left_inj' hv0).1 e))
  have hG0 : G 0 = 0 := by simp [hG, hF0]
  have hG1 : G 1 = 1 := by simp [hG, ← hv, hv0]
  have hclose := hnear G hGd hGi hG0 hG1
  obtain ⟨hd1, hd2, hcover⟩ := near_id_facts hR16 hGd hGi hG0 hη0.le hη1 hclose
  have hGF : ∀ z, G (z1⁻¹ * z) = F z / v := by
    intro z
    simp only [hG, mul_inv_cancel_left₀ hz1]
  have hd1' : ∀ z : ℂ, ‖z‖ < 4 → 7/8 ≤ ‖deriv G z‖ ∧ ‖deriv G z‖ ≤ 9/8 := by
    intro z hz
    have h1 := hd1 z hz
    have h2 := norm_sub_norm_le (deriv G z) 1
    have h3 := norm_sub_norm_le 1 (deriv G z)
    rw [norm_sub_rev] at h3
    rw [norm_one] at h2 h3
    exact ⟨by linarith, by linarith⟩
  set m : ℝ := -Real.log ‖v‖ with hm
  have hvm : ‖v‖ = Real.exp (-m) := by
    rw [hm, neg_neg, Real.exp_log (norm_pos_iff.2 hv0)]
  -- the bound at rational heights
  have hrat : ∀ q : ℚ, (q:ℝ) ∈ Icc (m-1) (m+1) → |smoothedAxis φ a q| ≤ C - 1 := by
    intro q hq
    set t : ℝ := q - m with ht
    have htm : t ∈ Icc (-1:ℝ) 1 := ⟨by rw [ht]; linarith [hq.1], by rw [ht]; linarith [hq.2]⟩
    obtain ⟨hbM, hbD, hbS⟩ := hb t htm
    set χ := radTest φ t with hχ
    have hχd : ContDiff ℝ ∞ χ := radTest_contDiff hφ hφs t
    set ut : ℂ → ℝ := fun z => if ‖z‖ < 3 then χ (G z) * ‖deriv G z‖ ^ 2 else 0 with hut
    -- the support of the pulled test
    have hsupp3 : ∀ z : ℂ, ‖z‖ < 4 → χ (G z) ≠ 0 →
        Real.exp (-2) - η ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 1 + η := by
      intro z hz hne
      have h1 := hbS (G z) hne
      have h2 := hclose z (by linarith)
      have h3 := norm_sub_norm_le (G z) z
      have h4 := norm_sub_norm_le z (G z)
      rw [norm_sub_rev] at h4
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    set K0 : Set ℂ := closedBall 0 (Real.exp 1 + η) ∩ (ball 0 (Real.exp (-2) - η))ᶜ with hK0
    have hK0c : IsClosed K0 := isClosed_closedBall.inter isOpen_ball.isClosed_compl
    have hρ3 : Real.exp 1 + η < 3 := by linarith
    have hK0K : K0 ⊆ K1 := by
      intro z hz
      refine ⟨closedBall_subset_closedBall hρ3.le hz.1, fun h => hz.2 ?_⟩
      refine ball_subset_ball (le_of_eq ?_) h
      rw [hη]; ring
    have hK0k : IsCompact K0 := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
    have huts : tsupport ut ⊆ K0 := by
      refine closure_minimal (fun z hz => ?_) hK0c
      have h3 : ‖z‖ < 3 := by
        by_contra c
        exact hz (if_neg c)
      have hne : χ (G z) ≠ 0 := fun e => hz (by simp [hut, e])
      have h := hsupp3 z (by linarith) hne
      refine ⟨mem_closedBall_zero_iff.2 h.2, fun c => ?_⟩
      exact absurd (mem_ball_zero_iff.1 c) (not_lt.2 h.1)
    -- smoothness
    have h3R : ∀ z : ℂ, ‖z‖ < 4 → z ∈ ball (0:ℂ) R0 := fun z hz =>
      mem_ball_zero_iff.2 (by linarith)
    have hGan : AnalyticOnNhd ℂ G (ball 0 R0) := hGd.analyticOnNhd isOpen_ball
    have hsmooth : ∀ z : ℂ, ‖z‖ < 4 →
        ContDiffAt ℝ ∞ (fun z => χ (G z) * ‖deriv G z‖ ^ 2) z := by
      intro z hz
      have h1 : ContDiffAt ℝ ∞ G z := ((hGan z (h3R z hz)).contDiffAt (n := ∞)).restrict_scalars ℝ
      have h2 : ContDiffAt ℝ ∞ (deriv G) z :=
        ((hGan.deriv z (h3R z hz)).contDiffAt (n := ∞)).restrict_scalars ℝ
      exact (hχd.contDiffAt.comp z h1).mul (h2.norm_sq ℝ)
    have hutcd : ContDiff ℝ ∞ ut := by
      refine contDiff_iff_contDiffAt.2 fun z => ?_
      by_cases hz : ‖z‖ < 3
      · refine (hsmooth z (by linarith)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
        exact if_pos hw
      · have h1 : z ∈ (closedBall (0:ℂ) (Real.exp 1 + η))ᶜ := by
          intro c
          exact hz (lt_of_le_of_lt (mem_closedBall_zero_iff.1 c) hρ3)
        refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h1] with w hw
        exact image_eq_zero_of_notMem_tsupport fun c => hw (huts c).1
    -- the test on the original scale
    set u : ℂ → ℝ := fun z => ut (z1⁻¹ * z) / ρ ^ 2 with hu
    have hucd : ContDiff ℝ ∞ u := (hutcd.comp (contDiff_const.mul contDiff_id)).div_const _
    set Ku : Set ℂ := (fun w => z1 * w) '' K0 with hKu
    have hKuk : IsCompact Ku := hK0k.image (continuous_const.mul continuous_id)
    have hmemKu : ∀ z, z1⁻¹ * z ∈ K0 → z ∈ Ku := fun z hz =>
      ⟨_, hz, mul_inv_cancel_left₀ hz1 z⟩
    have huuts : tsupport u ⊆ Ku := by
      refine closure_minimal (fun z hz => hmemKu z (huts (subset_tsupport _ fun e => ?_)))
        hKuk.isClosed
      exact hz (by simp [hu, e])
    have hucs : HasCompactSupport u := hKuk.of_isClosed_subset (isClosed_tsupport _) huuts
    have hKuK : Ku ⊆ K := image_mono hK0K
    have hKun : ∀ z ∈ Ku, ‖z‖ < 3 * ρ := by
      rintro _ ⟨w, hw, rfl⟩
      rw [norm_mul, ← hρ, mul_comm 3]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw.1) hρ3) hρ0
    have hKuV : Ku ⊆ points V := by
      intro z hz
      refine hVb ⟨mem_ball_zero_iff.2 ?_, fun e => hKne z (hKuK hz) e⟩
      linarith [hKun z hz]
    set uV : Test V := ⟨u, hucd, hucs, huuts.trans hKuV⟩ with huV
    set uT : TestC := ⟨u, hucd, hucs, subset_univ _⟩ with huT
    set u0 : Test (win {z : ℂ | z ≠ 0}) :=
      ⟨u, hucd, hucs, huuts.trans (hKuK.trans hKU)⟩ with hu0
    obtain ⟨ψ, hψs, hψv, hψ⟩ := hpull uV
    -- the pushed test is the radial test at height `q`
    have hmq : ∀ w : ℂ, radTest φ q w = χ (w / v) / ‖v‖ ^ 2 := by
      intro w
      by_cases hw : w = 0
      · simp [hw, hχ, radTest]
      have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
      have h1 : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have e : -Real.log (‖w‖ / ‖v‖) - t = -Real.log ‖w‖ - q := by
        rw [Real.log_div h0.ne' h1.ne', ht, hm]; ring
      rw [hχ]
      unfold radTest
      rw [norm_div, e]
      field_simp
    have hFG : F = fun z => v * G (z1⁻¹ * z) := by
      funext z
      rw [hGF]
      field_simp
    have hdF : ∀ z : ℂ, deriv F z = v * (z1⁻¹ * deriv G (z1⁻¹ * z)) := by
      intro z
      conv_lhs => rw [hFG]
      rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
    have hdFn : ∀ z : ℂ, ‖deriv F z‖ = ‖v‖ * (ρ⁻¹ * ‖deriv G (z1⁻¹ * z)‖) := by
      intro z
      rw [hdF, norm_mul, norm_mul, hρn]
    have hin : ∀ z, ‖z‖ < 3 * ρ → ‖z1⁻¹ * z‖ < 3 := by
      intro z hz
      rw [norm_mul, hρn, inv_mul_lt_iff₀ hρ0, mul_comm]
      exact hz
    have hcov : ∀ w, χ (w / v) ≠ 0 → ∃ z, ‖z‖ < 3 * ρ ∧ F z = w ∧ z ≠ 0 := by
      intro w hw
      have hb1 := hbS _ hw
      have hmem : w / v ∈ ball (0:ℂ) (3 - η) := by
        rw [mem_ball_zero_iff]; linarith [hb1.2]
      obtain ⟨z, hz, e⟩ := hcover hmem
      have hz3 : ‖z‖ < 3 := mem_ball_zero_iff.1 hz
      have hFz : F (z1 * z) = w := (div_left_inj' hv0).1 e
      refine ⟨z1 * z, ?_, hFz, fun e0 => ?_⟩
      · rw [norm_mul, ← hρ, mul_comm 3]
        exact mul_lt_mul_of_pos_left hz3 hρ0
      · have h4 : w = 0 := by rw [← hFz, e0, hF0]
        have h5 := hb1.1
        rw [h4, zero_div, norm_zero] at h5
        exact absurd h5 (not_le.2 (Real.exp_pos _))
    have hVB : ∀ z, ‖z‖ < 3 * ρ → z ≠ 0 → z ∈ points V \ B := by
      intro z hz hz0
      have hzR : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.2 (hz.trans hρR)
      exact ⟨hVb ⟨hzR, hz0⟩, fun c => disjoint_left.1 hBR c hzR⟩
    have hpt : ∀ w, w ∉ F '' B → ψ w = radTest φ q w := by
      intro w hwB
      by_cases hw : w ∈ F '' points V
      · obtain ⟨z, hz, rfl⟩ := hw
        have hzB : z ∈ points V \ B := ⟨hz, fun c => hwB ⟨z, c, rfl⟩⟩
        have h1 := hψv z hz
        change ψ (F z) * ‖deriv F z‖ ^ 2 = u z at h1
        have hdF0 : ‖deriv F z‖ ≠ 0 :=
          norm_ne_zero_iff.2 (IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn
            (V.isOpen.sdiff hB.isClosed) hFVd hFV hzB)
        have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
        rw [hmq]
        by_cases h3 : ‖z1⁻¹ * z‖ < 3
        · have e : u z = χ (F z / v) * ‖deriv G (z1⁻¹ * z)‖ ^ 2 / ρ ^ 2 := by
            simp only [hu, hut, if_pos h3, hGF]
          have e2 : u z = χ (F z / v) / ‖v‖ ^ 2 * ‖deriv F z‖ ^ 2 := by
            rw [e, hdFn]
            field_simp
          exact mul_right_cancel₀ (pow_ne_zero 2 hdF0) (h1.trans e2)
        · have hu0' : u z = 0 := by simp only [hu, hut, if_neg h3, zero_div]
          have hχ0 : χ (F z / v) = 0 := by
            by_contra c
            obtain ⟨z', hz', hFz, hz'0⟩ := hcov (F z) c
            have := hFV (hVB z' hz' hz'0) hzB hFz
            rw [this] at hz'
            exact h3 (hin z hz')
          rw [hu0'] at h1
          have h6 : ψ (F z) = 0 :=
            (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 hdF0)
          rw [h6, hχ0, zero_div]
      · have h1 : ψ w = 0 := image_eq_zero_of_notMem_tsupport fun c => hw (hψs c)
        rw [h1]
        by_contra c
        refine hw ?_
        rw [hmq] at c
        have hχne : χ (w / v) ≠ 0 := fun e => c (by rw [e, zero_div])
        obtain ⟨z, hz, hFz, hz0⟩ := hcov w hχne
        exact ⟨z, (hVB z hz hz0).1, hFz⟩
    have hψr : ψ = radT hφ hφs q := by
      refine TestFunction.ext fun w => ?_
      have h := Continuous.ext_on (dense_univ.diff_finite (hB.image F)) ψ.contDiff.continuous
        (radT hφ hφs q).contDiff.continuous fun w hw => hpt w hw.2
      exact congrFun h w
    -- the integral of the pulled test
    have hutInt : ∫ z, ut z = 1 := by
      have e1 : ∫ z, ut z = ∫ z in ball (0:ℂ) 3, ‖deriv G z‖ ^ 2 * χ (G z) := by
        rw [← integral_indicator isOpen_ball.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : ‖z‖ < 3
        · rw [indicator_of_mem (mem_ball_zero_iff.2 hz)]
          simp only [hut, if_pos hz, mul_comm]
        · rw [indicator_of_notMem (fun c => hz (mem_ball_zero_iff.1 c))]
          exact if_neg hz
      have e2 : ∫ w in G '' ball 0 3, χ w = ∫ w, χ w := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
        by_contra c
        refine hw (hcover (mem_ball_zero_iff.2 ?_))
        linarith [(hbS w c).2]
      have e3 : ∫ w, χ w = 1 := by
        have h1 := integral_fa hφ hφs 0 (ContinuousMap.const ℝ 1) t hint
        have h2 : smoothedAxis φ (ContinuousMap.const ℝ 1) t = 1 := by
          unfold smoothedAxis
          simp only [ContinuousMap.const_apply, mul_one]
          rw [intervalIntegral.integral_of_le zero_le_one,
            setIntegral_eq_integral_of_forall_compl_eq_zero, hint]
          intro x hx
          exact phi_zero hφs fun c => hx (Ioo_subset_Ioc_self c)
        rw [h2, zero_mul, add_zero] at h1
        rw [← h1]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp [fa, hχ]
      rw [e1, ← integral_conf isOpen_ball (hGd.mono (ball_subset_ball (by linarith)))
        (hGi.mono (ball_subset_ball (by linarith))) χ, e2, e3]
    have hut_le : ∀ z, |ut z| ≤ Mu := by
      intro z
      by_cases hz : ‖z‖ < 3
      · simp only [hut, if_pos hz]
        rw [abs_mul, abs_pow, abs_norm]
        have h1 := (hd1' z (by linarith)).2
        have h2 : ‖deriv G z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (deriv G z)]
        rw [hMu, mul_comm 4 M]
        exact mul_le_mul (hbM _) h2 (sq_nonneg _) hM0
      · simp only [hut, if_neg hz, abs_zero]
        exact hMu0
    have huInt : ∫ z, u z = 1 := by
      have h := integral_conf (G := fun z => z1⁻¹ * z) isOpen_univ
        (differentiableOn_id.const_mul z1⁻¹)
        (fun x _ y _ e => mul_left_cancel₀ hz1' e) ut
      have himg : (fun z => z1⁻¹ * z) '' univ = univ :=
        image_univ_of_surjective fun w => ⟨z1 * w, inv_mul_cancel_left₀ hz1 w⟩
      rw [himg, setIntegral_univ, setIntegral_univ, hutInt] at h
      rw [h]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have e : deriv (fun z => z1⁻¹ * z) z = z1⁻¹ := by
        rw [deriv_const_mul_field]; simp
      simp only [hu, e, hρn]
      ring
    have hu_le : ∀ z, |u z| ≤ Mu / ρ ^ 2 := by
      intro z
      simp only [hu]
      rw [abs_div, abs_of_pos (pow_pos hρ0 2)]
      exact div_le_div_of_nonneg_right (hut_le _) (pow_nonneg hρ0.le 2)
    -- the logarithm of the derivative
    have huc : Continuous u := hucd.continuous
    have hui : Integrable u := huc.integrable_of_hasCompactSupport hucs
    set E : ℝ := ∫ z, Real.log ‖deriv G (z1⁻¹ * z)‖ * u z with hE
    have hsmall : ∀ z, u z ≠ 0 → ‖z1⁻¹ * z‖ < 3 := by
      intro z hz
      by_contra c
      exact hz (by simp only [hu, hut, if_neg c, zero_div])
    have hlogb : ∀ z, |Real.log ‖deriv G (z1⁻¹ * z)‖ * u z| ≤ |u z| := by
      intro z
      by_cases hz : u z = 0
      · simp [hz]
      have h := hd1' (z1⁻¹ * z) (by linarith [hsmall z hz])
      have h0 : 0 < ‖deriv G (z1⁻¹ * z)‖ := by linarith [h.1]
      have h1 : |Real.log ‖deriv G (z1⁻¹ * z)‖| ≤ 1 := by
        have hu1 := Real.log_le_sub_one_of_pos h0
        have hl1 := Real.one_sub_inv_le_log_of_pos h0
        have hinv : ‖deriv G (z1⁻¹ * z)‖⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ h0 (by norm_num)]; linarith [h.1]
        rw [abs_le]
        exact ⟨by linarith, by linarith [h.2]⟩
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) h1
    have hunn : ∀ z, 0 ≤ u z := by
      intro z
      simp only [hu]
      refine div_nonneg ?_ (pow_nonneg hρ0.le 2)
      by_cases hz : ‖z1⁻¹ * z‖ < 3
      · simp only [hut, if_pos hz]
        refine mul_nonneg ?_ (sq_nonneg _)
        rw [hχ]
        unfold radTest
        exact div_nonneg (hφ0 _) (by positivity)
      · simp only [hut, if_neg hz, le_refl]
    have hEb : |E| ≤ 1 := by
      rw [hE, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hui (Eventually.of_forall fun z => ?_)).trans huInt.le
      rw [Real.norm_eq_abs]
      exact (hlogb z).trans (abs_of_nonneg (hunn z)).le
    have hlogF : ∫ z, (Q * Real.log ‖deriv F z‖) * u z = Q * (-m - Real.log ρ + E) := by
      have e : ∀ z, (Q * Real.log ‖deriv F z‖) * u z
          = Q * (-m - Real.log ρ) * u z + Q * (Real.log ‖deriv G (z1⁻¹ * z)‖ * u z) := by
        intro z
        by_cases hz : u z = 0
        · simp [hz]
        have h0 : ‖deriv G (z1⁻¹ * z)‖ ≠ 0 := by
          have := (hd1' (z1⁻¹ * z) (by linarith [hsmall z hz])).1
          positivity
        rw [hdFn, Real.log_mul (norm_ne_zero_iff.2 hv0) (mul_ne_zero (inv_ne_zero hρ0.ne') h0),
          Real.log_mul (inv_ne_zero hρ0.ne') h0, Real.log_inv, hm]
        ring
      have hi2 : Integrable fun z => Real.log ‖deriv G (z1⁻¹ * z)‖ * u z := by
        refine hui.abs.mono' ?_ (Eventually.of_forall fun z => ?_)
        · exact ((Real.measurable_log.comp
            ((measurable_deriv G).comp (measurable_const_mul z1⁻¹)).norm).mul
            huc.measurable).aestronglyMeasurable
        · rw [Real.norm_eq_abs]; exact hlogb z
      simp_rw [e]
      rw [integral_add (hui.const_mul _) (hi2.const_mul _), integral_const_mul,
        integral_const_mul, huInt, ← hE]
      ring
    -- the field at the pulled test
    have htop : V ≤ (⊤ : Window) := le_top
    have htop0 : win {z : ℂ | z ≠ 0} ≤ (⊤ : Window) := le_top
    have eV : asTest ⊤ uV = uT :=
      TestFunction.ext fun z => IGBlueprint.Lib.N4_7.asTest_apply htop uV z
    have e0 : asTest ⊤ u0 = uT :=
      TestFunction.ext fun z => IGBlueprint.Lib.N4_7.asTest_apply htop0 u0 z
    have hval : h uT = smoothedAxis φ a q + Q * (t + μ1 + E - Real.log ρ) := by
      rw [IGBlueprint.Lib.N4_7.restrictField_apply htop, eV, hψr, hrad q] at hψ
      have e : ∫ z, (fun z => Q * Real.log ‖deriv F z‖) z * uV z = Q * (-m - Real.log ρ + E) := hlogF
      rw [hψ, e, ht, hμ1]
      ring
    -- the Sobolev bound
    have hsob : IGBlueprint.sobolevSq (1/8) u ≤ S := by
      have hfd : ∀ v' : ℂ, ‖v'‖ ≤ 1 → ∀ z, |fderiv ℝ ut z v'| ≤ Du := by
        intro v' hv' z
        by_cases hz : z ∈ K0
        swap
        · have : fderiv ℝ ut z = 0 :=
            image_eq_zero_of_notMem_tsupport fun c => hz (huts (tsupport_fderiv_subset ℝ c))
          simp [this, hDu0]
        have h3 : ‖z‖ < 3 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz.1) hρ3
        have h4 : ‖z‖ < 4 := by linarith
        have e : ut =ᶠ[𝓝 z] fun z => χ (G z) * ‖deriv G z‖ ^ 2 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h3] with w hw
          exact if_pos hw
        have hGz := (hGan z (h3R z h4)).differentiableAt
        have hG'z := (hGan.deriv z (h3R z h4)).differentiableAt
        have h1 := ((hχd.differentiable (by simp)) (G z)).hasFDerivAt.comp z
          (hGz.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
        have h2 := (hG'z.hasDerivAt.hasFDerivAt.restrictScalars ℝ).norm_sq
        have h5 : HasFDerivAt (fun z => χ (G z) * ‖deriv G z‖ ^ 2) _ z := h1.mul h2
        rw [e.fderiv_eq, h5.fderiv]
        have hb1 := (hd1' z h4).2
        have hb2 := hd2 z h3
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
          Nat.cast_ofNat]
        have t1 : |fderiv ℝ χ (G z) (v' * deriv G z)| ≤ 2 * D := by
          rw [← Real.norm_eq_abs]
          refine ((fderiv ℝ χ (G z)).le_opNorm _).trans ?_
          rw [mul_comm 2 D]
          refine mul_le_mul (hbD _) ?_ (norm_nonneg _) hD0
          rw [norm_mul]
          calc ‖v'‖ * ‖deriv G z‖ ≤ 1 * 2 := mul_le_mul hv' (by linarith) (norm_nonneg _) zero_le_one
            _ = 2 := one_mul 2
        have t2 : |@inner ℝ ℂ _ (deriv G z) (v' * deriv (deriv G) z)| ≤ 2 := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [norm_mul]
          calc ‖deriv G z‖ * (‖v'‖ * ‖deriv (deriv G) z‖) ≤ 2 * (1 * 1) :=
                mul_le_mul (by linarith) (mul_le_mul hv' hb2 (norm_nonneg _) zero_le_one)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two
            _ = 2 := by ring
        have hsq : ‖deriv G z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (deriv G z)]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (χ (G z)), abs_mul (‖deriv G z‖ ^ 2), abs_mul (2:ℝ), abs_two, abs_pow,
          abs_norm]
        have s1 : |χ (G z)| * (2 * |@inner ℝ ℂ _ (deriv G z) (v' * deriv (deriv G) z)|)
            ≤ M * (2 * 2) :=
          mul_le_mul (hbM _) (mul_le_mul_of_nonneg_left t2 zero_le_two)
            (mul_nonneg zero_le_two (abs_nonneg _)) hM0
        have s2 : ‖deriv G z‖ ^ 2 * |fderiv ℝ χ (G z) (v' * deriv G z)| ≤ 4 * (2 * D) :=
          mul_le_mul hsq t1 (abs_nonneg _) (by norm_num)
        rw [hDu]
        linarith
      have hfdu : ∀ v' : ℂ, ‖v'‖ ≤ 1 → ∀ z, |fderiv ℝ u z v'| ≤ Du / ρ ^ 3 := by
        intro v' hv' z
        set L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) z1⁻¹ with hL
        have e : u = fun z => (ρ ^ 2)⁻¹ * ut (L z) := by
          funext w
          simp only [hu, hL, ContinuousLinearMap.mul_apply']
          ring
        have h : HasFDerivAt u ((ρ ^ 2)⁻¹ • (fderiv ℝ ut (L z)).comp L) z := by
          rw [e]
          exact (((hutcd.differentiable (by simp)) (L z)).hasFDerivAt.comp z
            L.hasFDerivAt).const_mul _
        have h1 : ‖(ρ:ℂ) * (z1⁻¹ * v')‖ ≤ 1 := by
          rw [norm_mul, norm_mul, hρn, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
            mul_inv_cancel_left₀ hρ0.ne']
          exact hv'
        have h2 : z1⁻¹ * v' = ρ⁻¹ • ((ρ:ℂ) * (z1⁻¹ * v')) := by
          rw [Complex.real_smul, Complex.ofReal_inv,
            inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hρ0.ne')]
        have h3 := hfd _ h1 (L z)
        rw [h.fderiv]
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        rw [show L v' = z1⁻¹ * v' from rfl, h2, map_smul, smul_eq_mul, abs_mul, abs_mul,
          abs_of_pos (inv_pos.2 (pow_pos hρ0 2)), abs_of_pos (inv_pos.2 hρ0)]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hρ0.le))
          (inv_nonneg.2 (pow_nonneg hρ0.le 2))).trans_eq ?_
        field_simp
      have hL : ∀ (g : ℂ → ℝ) (C' : ℝ), (∀ z, |g z| ≤ C') → (∀ z, z ∉ Ku → g z = 0) →
          ∫⁻ z, ENNReal.ofReal (g z ^ 2)
            ≤ ENNReal.ofReal (C' ^ 2) * volume (ball (0:ℂ) (3 * ρ)) := by
        intro g C' hg hg0
        have h1 : ∀ z, ENNReal.ofReal (g z ^ 2)
            ≤ (ball (0:ℂ) (3 * ρ)).indicator (fun _ => ENNReal.ofReal (C' ^ 2)) z := by
          intro z
          by_cases hz : z ∈ Ku
          · rw [indicator_of_mem (mem_ball_zero_iff.2 (hKun z hz))]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hg z) 2
          · rw [hg0 z hz]
            simp
        refine (lintegral_mono h1).trans (le_of_eq ?_)
        rw [lintegral_indicator_const isOpen_ball.measurableSet]
      have h0 : ∫⁻ z, ENNReal.ofReal (u z ^ 2) ≤ I :=
        hL u (Mu / ρ ^ 2) hu_le fun z hz =>
          image_eq_zero_of_notMem_tsupport fun c => hz (huuts c)
      have hd : ∀ j, ∫⁻ z, ENNReal.ofReal (fderiv ℝ u z (IGBlueprint.Lib.N59_2Fin.bas j) ^ 2)
          ≤ J := by
        intro j
        refine hL _ (Du / ρ ^ 3) (hfdu _ (IGBlueprint.Lib.N59_2Fin.norm_bas j).le) fun z hz => ?_
        have : fderiv ℝ u z = 0 :=
          image_eq_zero_of_notMem_tsupport fun c => hz (huuts (tsupport_fderiv_subset ℝ c))
        simp [this]
      have h1 := sob_interp (R := 1) hucd hucs le_rfl
      rw [Real.one_rpow, Real.one_rpow, ENNReal.ofReal_one, one_mul, one_mul] at h1
      have h2 : InteractingSLE.Sobolev.sobolevSq (1/8) u ≤ I + (I + J + J) :=
        h1.trans (add_le_add h0 (add_le_add (add_le_add h0 (hd 0)) (hd 1)))
      have h3 : ENNReal.ofReal (IGBlueprint.sobolevSq (1/8) u) ≤ k0 * (I + (I + J + J)) :=
        (IGBlueprint.Lib.N4_7.sobIG_le hucd hucs (s := 1/8) (by norm_num)).trans
          (mul_le_mul_right h2 _)
      have h4 := ENNReal.toReal_mono hSf h3
      have h00 : 0 ≤ IGBlueprint.sobolevSq (1/8) u :=
        integral_nonneg fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
      rwa [ENNReal.toReal_ofReal h00] at h4
    have hsq : (h uT) ^ 2 ≤ Ch * S := by
      have h1 := hbound u0 (huuts.trans hKuK)
      rw [IGBlueprint.Lib.N4_7.restrictField_apply htop0, e0] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hsob hCh.le)
    have habs : |h uT| ≤ Real.sqrt (Ch * S) := Real.abs_le_sqrt hsq
    have hsm : smoothedAxis φ a q = h uT - Q * (t + μ1 + E - Real.log ρ) := by rw [hval]; ring
    rw [hsm]
    refine (abs_sub _ _).trans ?_
    have h5 : |Q * (t + μ1 + E - Real.log ρ)| ≤ |Q| * (1 + |μ1| + 1 + |Real.log ρ|) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) hEb)
      exact abs_le.2 htm
    rw [hC]
    linarith
  -- all heights, by continuity
  intro y hy
  have hcont : Continuous fun y => smoothedAxis φ a y := by
    unfold smoothedAxis
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    refine (hφ.continuous.comp continuous_snd).mul ?_
    exact a.continuous.comp (continuous_fst.add continuous_snd)
  have hcl : y ∈ closure (Ioo (m-1) (m+1) ∩ range ((↑) : ℚ → ℝ)) := by
    have h1 : y ∈ closure (Ioo (m-1) (m+1)) := by
      rw [closure_Ioo (by linarith)]; exact hy
    exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
      isClosed_closure h1
  have hcl2 : IsClosed {y : ℝ | |smoothedAxis φ a y| ≤ C - 1} :=
    isClosed_le (continuous_abs.comp hcont) continuous_const
  have h := closure_minimal (s := Ioo (m-1) (m+1) ∩ range ((↑) : ℚ → ℝ))
    (t := {y : ℝ | |smoothedAxis φ a y| ≤ C - 1}) (by
      rintro _ ⟨h1, q, rfl⟩
      exact hrat q (Ioo_subset_Icc_self h1)) hcl2 hcl
  have h' : |smoothedAxis φ a y| ≤ C - 1 := h
  linarith

end IGBlueprint.N765

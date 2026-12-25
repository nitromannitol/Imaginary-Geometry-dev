import IGBlueprint.Lib.N76_5FarCut
import IGBlueprint.Lib.N76_5FarPush
import IGBlueprint.Lib.N76_5FarField
import IGBlueprint.Lib.N76_5Radial

/-! Lemma 76.5, far field: the radial reading of the field at one scale, compared with the value
of the reference field on one test function of a fixed annulus and Sobolev ball. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ContDiff

namespace IGBlueprint.N765

open IGBlueprint

section
open LQGMetric IGBlueprint.Lib.N76_4Cone IGBlueprint.Lib.N59_2Fin

/-- The radial test function has integral one. -/
theorem integral_radTest {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo (0 : ℝ) 1)
    (hint : ∫ v, φ v = 1) (y : ℝ) : ∫ w, radTest φ y w = 1 := by
  have h := integral_fa hφ hφs 0 (ContinuousMap.const ℝ 1) y hint
  have e : (fun w => fa 0 (ContinuousMap.const ℝ 1) w * radTest φ y w) = radTest φ y := by
    funext w
    simp [fa]
  have e' : smoothedAxis φ (ContinuousMap.const ℝ 1) y = 1 := by
    unfold smoothedAxis
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp only [ContinuousMap.const_apply, mul_one]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).trans hint
    exact phi_zero hφs fun h => hv (Ioo_subset_Ioc_self h)
  rw [e, e'] at h
  simpa using h

end

set_option maxHeartbeats 1000000 in
/-- The reading at scale `y`, for `exp (-y)` comparable with the radius `R`, is the value of the
reference field on a test function of an annulus and norm fixed by the dyadic size of `R'`, up to
a constant times `1 + |log R'|`. -/
theorem far_field_bound (hpush : FarPushStmt) {γ : ℝ} (hγ : 0 < γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ t, 0 ≤ φ t) (hφs : tsupport φ ⊆ Ioo (0 : ℝ) 1)
    (hφ1 : ∫ v, φ v = 1) {K K₀ : ℝ} (hK : 1 ≤ K) (hK₀ : 3000 * K ^ 3 ≤ K₀) :
    ∃ B c₁ c₂ : ℤ → ℝ, (∀ k, 0 < c₁ k) ∧
      ∀ (f : SphereMap) (V : Set Sph) (h h' : PlaneField) (lam : ℝ), FieldAgrees γ lam f V h h' →
      ∀ (O : Set ℂ), O = {z : ℂ | pt z ∈ V ∧ z ≠ 0} → IsOpen O →
      DifferentiableOn ℂ (localCoord f) O → InjOn (localCoord f) O →
      ∀ (G : ℂ → ℂ) (R R' a b : ℝ), 0 < R → 0 < R' → 0 < a → 0 < b →
      {z : ℂ | R < ‖z‖} ⊆ O → {w : ℂ | R' < ‖w‖} ⊆ localCoord f '' O →
      R' ≤ 48 * (a * R) → a * R ≤ 48 * K ^ 2 * R' → a * b ≤ K ^ 2 → 1 ≤ K ^ 2 * (a * b) →
      (∀ z ∈ O, G (localCoord f z) = z) → DifferentiableOn ℂ G (localCoord f '' O) →
      (∀ w : ℂ, 2 * R' ≤ ‖w‖ → b * ‖w‖ / K ≤ ‖G w‖ ∧ ‖G w‖ ≤ K * (b * ‖w‖) ∧
        b / K ≤ ‖deriv G w‖ ∧ ‖deriv G w‖ ≤ K * b) →
      (∀ z : ℂ, 2 * R ≤ ‖z‖ → a * ‖z‖ / K ≤ ‖localCoord f z‖ ∧
        ‖localCoord f z‖ ≤ K * (a * ‖z‖) ∧
        a / K ≤ ‖deriv (localCoord f) z‖ ∧ ‖deriv (localCoord f) z‖ ≤ K * a) →
      ∀ y : ℝ, K₀ * R ≤ Real.exp (-y) → Real.exp (-y) ≤ Real.exp 1 * (K₀ * R) →
        ∃ ψ : PlaneTest,
          tsupport ψ ⊆ {w : ℂ | c₁ ⌈Real.logb 2 R'⌉ ≤ ‖w‖ ∧ ‖w‖ ≤ c₂ ⌈Real.logb 2 R'⌉} ∧
          IGBlueprint.sobolevSq (1 / 8) ψ ≤ B ⌈Real.logb 2 R'⌉ ∧
          |h (radT hφ hφs y) - quantumQ γ * y - h' ψ + 2 / γ * Real.log lam|
            ≤ quantumQ γ * (|Real.log R'| + Real.log 48 + 3 * Real.log K + Real.log K₀ + 1) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hK₀0 : 0 < K₀ := lt_of_lt_of_le (by positivity) hK₀
  have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  set l₁ : ℤ → ℝ := fun k => 1 / (48 * Real.exp 1 * K ^ 4 * K₀ * 2 ^ k) with hl₁
  set l₂ : ℤ → ℝ := fun k => 48 * K ^ 2 / (K₀ * (2 ^ k / 2)) with hl₂
  have hl10 : ∀ k, 0 < l₁ k := fun k => by rw [hl₁]; positivity
  have hl20 : ∀ k, 0 < l₂ k := fun k => by rw [hl₂]; positivity
  have hl12 : ∀ k, l₁ k ≤ l₂ k := by
    intro k
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    rw [hl₁, hl₂]
    simp only
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h3 : (1 : ℝ) ≤ 48 * Real.exp 1 * K ^ 4 := by
      have : (1 : ℝ) ≤ K ^ 4 := one_le_pow₀ hK
      nlinarith
    have h4 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK
    calc K₀ * (2 ^ k / 2) ≤ K₀ * 2 ^ k := by
          exact mul_le_mul_of_nonneg_left (by linarith) hK₀0.le
      _ = 1 * 1 * (K₀ * 2 ^ k) := by ring
      _ ≤ (48 * K ^ 2) * (48 * Real.exp 1 * K ^ 4) * (K₀ * 2 ^ k) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (by linarith) h3 zero_le_one (by positivity)
      _ = 48 * K ^ 2 * (48 * Real.exp 1 * K ^ 4 * K₀ * 2 ^ k) := by ring
  have hR8 : ∀ k : ℤ, 8 * (2 : ℝ) ^ k ≤ Real.exp (-1) / (K * l₂ k) := by
    intro k
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have e : Real.exp (-1) / (K * l₂ k) = K₀ * 2 ^ k / (96 * K ^ 3 * Real.exp 1) := by
      rw [hl₂, Real.exp_neg]
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have h3 : 768 * K ^ 3 * Real.exp 1 ≤ K₀ := by
      have : 768 * K ^ 3 * Real.exp 1 ≤ 768 * K ^ 3 * 2.72 :=
        mul_le_mul_of_nonneg_left he1.le (by positivity)
      nlinarith
    calc 8 * (2 : ℝ) ^ k * (96 * K ^ 3 * Real.exp 1)
        = (768 * K ^ 3 * Real.exp 1) * 2 ^ k := by ring
      _ ≤ K₀ * 2 ^ k := mul_le_mul_of_nonneg_right h3 h2.le
  set g : PlaneTest := radT hφ hφs 0 with hg
  have hgs : tsupport g ⊆ {z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    intro z hz
    have h1 := radTest_tsupport hφs 0 hz
    refine ⟨by simpa using norm_pos_of_mem h1, ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
  have hB := fun k : ℤ => hpush K (2 ^ k) (l₁ k) (l₂ k) hK (by positivity) (hl10 k) (hl12 k)
    (hR8 k) g hgs
  choose B hB using hB
  refine ⟨B, fun k => Real.exp (-1) / (K * l₂ k), fun k => K / l₁ k, fun k => ?_, ?_⟩
  · have := hl20 k
    positivity
  intro f V h h' lam hA O hOd hO hF hinj G R R' a b hR hR' ha hb hE hE' h1 h2 h3 h4 hGF hGd
    hGdist hFdist y hy1 hy2
  set k : ℤ := ⌈Real.logb 2 R'⌉ with hk
  have hk1 : R' ≤ 2 ^ k := by
    have h5 : Real.logb 2 R' ≤ (k : ℝ) := Int.le_ceil _
    rw [Real.logb_le_iff_le_rpow one_lt_two hR', Real.rpow_intCast] at h5
    exact h5
  have hk2 : (2 : ℝ) ^ k / 2 < R' := by
    have h5 : ((k - 1 : ℤ) : ℝ) < Real.logb 2 R' := by
      have := Int.ceil_lt_add_one (Real.logb 2 R')
      rw [← hk] at this
      push_cast
      linarith
    rw [Real.lt_logb_iff_rpow_lt one_lt_two hR', Real.rpow_intCast,
      zpow_sub_one₀ two_ne_zero] at h5
    simpa [div_eq_mul_inv] using h5
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  set F : ℂ → ℂ := localCoord f with hFd
  have hout : {w : ℂ | (2 : ℝ) ^ k < ‖w‖} ⊆ F '' O := fun w hw => hE' (lt_of_le_of_lt hk1 hw)
  have hGinj : InjOn G {w : ℂ | (2 : ℝ) ^ k < ‖w‖} := by
    intro w1 hw1 w2 hw2 e
    obtain ⟨z1, hz1, rfl⟩ := hout hw1
    obtain ⟨z2, hz2, rfl⟩ := hout hw2
    rw [hGF z1 hz1, hGF z2 hz2] at e
    rw [e]
  set s : ℝ := Real.exp y with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hsinv : Real.exp (-y) = s⁻¹ := Real.exp_neg y
  rw [hsinv] at hy1 hy2
  have hsR1 : s * (K₀ * R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hy1 hs0.le
    rwa [mul_inv_cancel₀ hs0.ne'] at this
  have hsR2 : 1 ≤ s * (Real.exp 1 * (K₀ * R)) := by
    have := mul_le_mul_of_nonneg_left hy2 hs0.le
    rwa [mul_inv_cancel₀ hs0.ne'] at this
  have hbl : R ≤ 48 * K ^ 4 * R' * b := by
    have h5 : 1 ≤ 48 * K ^ 4 * R' * b / R := by
      rw [le_div_iff₀ hR, one_mul]
      have h6 : R * 1 ≤ R * (K ^ 2 * (a * b)) := mul_le_mul_of_nonneg_left h4 hR.le
      have h7 : (a * R) * (K ^ 2 * b) ≤ (48 * K ^ 2 * R') * (K ^ 2 * b) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      nlinarith
    rwa [le_div_iff₀ hR, one_mul] at h5
  have hbu : b * R' ≤ 48 * K ^ 2 * R := by
    have h6 : b * R' ≤ b * (48 * (a * R)) := mul_le_mul_of_nonneg_left h1 hb.le
    have h7 : (a * b) * (48 * R) ≤ K ^ 2 * (48 * R) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    nlinarith
  have hsb1 : l₁ k ≤ s * b := by
    rw [hl₁]
    simp only
    rw [div_le_iff₀ (by positivity)]
    have h5 : R ≤ 48 * K ^ 4 * 2 ^ k * b :=
      hbl.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk1 (by positivity)) hb.le)
    calc (1 : ℝ) ≤ s * (Real.exp 1 * (K₀ * R)) := hsR2
      _ ≤ s * (Real.exp 1 * (K₀ * (48 * K ^ 4 * 2 ^ k * b))) := by
          refine mul_le_mul_of_nonneg_left ?_ hs0.le
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hK₀0.le) he0.le
      _ = s * b * (48 * Real.exp 1 * K ^ 4 * K₀ * 2 ^ k) := by ring
  have hsb2 : s * b ≤ l₂ k := by
    rw [hl₂]
    simp only
    rw [le_div_iff₀ (by positivity)]
    have h5 : b * (2 ^ k / 2) ≤ 48 * K ^ 2 * R :=
      (mul_le_mul_of_nonneg_left hk2.le hb.le).trans hbu
    calc s * b * (K₀ * (2 ^ k / 2)) = s * K₀ * (b * (2 ^ k / 2)) := by ring
      _ ≤ s * K₀ * (48 * K ^ 2 * R) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 48 * K ^ 2 * (s * (K₀ * R)) := by ring
      _ ≤ 48 * K ^ 2 * 1 := mul_le_mul_of_nonneg_left hsR1 (by positivity)
      _ = 48 * K ^ 2 := mul_one _
  have h2R' : ∀ w : ℂ, 2 * (2 : ℝ) ^ k ≤ ‖w‖ → 2 * R' ≤ ‖w‖ := fun w hw => by linarith
  obtain ⟨ψ, hψs, hψ1, hψ0, hψB⟩ := hB k G b s
    (hGd.mono hout) hGinj hb hs0 hsb1 hsb2 (fun w hw => hGdist w (h2R' w hw))
  -- the radial test lives far from the disc of radius `R`
  have hfar : ∀ z : ℂ, z ∈ annulus y → K₀ * R ≤ Real.exp 1 * ‖z‖ := by
    intro z hz
    have h5 := norm_pos_of_mem hz
    rw [show -(y + 1) = -y - 1 by ring, Real.exp_sub, hsinv, div_le_iff₀ he0] at h5
    linarith
  have h2R : ∀ z : ℂ, z ∈ annulus y → 2 * R ≤ ‖z‖ := by
    intro z hz
    have h5 := hfar z hz
    have h6 : 2 * Real.exp 1 ≤ K₀ := by nlinarith
    have h7 : (2 * Real.exp 1) * R ≤ K₀ * R := mul_le_mul_of_nonneg_right h6 hR.le
    have h8 : Real.exp 1 * (2 * R) ≤ Real.exp 1 * ‖z‖ := by linarith
    exact le_of_mul_le_mul_left h8 he0
  have hsupp : tsupport (radT hφ hφs y) ⊆ O := fun z hz => by
    have h5 := h2R z (radTest_tsupport hφs y hz)
    exact hE (show R < ‖z‖ by linarith)
  have hsupp' : tsupport ψ ⊆ F '' O := by
    intro w hw
    have h5 := (hψs hw).1
    have h6 := hR8 k
    exact hout (show (2 : ℝ) ^ k < ‖w‖ by linarith)
  have hFat : ∀ z ∈ O, DifferentiableAt ℂ F z := fun z hz => hF.differentiableAt (hO.mem_nhds hz)
  have hd : ∀ z ∈ O, deriv F z ≠ 0 := fun z hz =>
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hO hF hinj hz
  have hψF : ∀ z ∈ O, ψ (F z) * ‖deriv F z‖ ^ 2 = radT hφ hφs y z := by
    intro z hz
    have hz0 : z ≠ 0 := by rw [hOd] at hz; exact hz.2
    change ψ (F z) * ‖deriv F z‖ ^ 2 = radTest φ y z
    by_cases hw : 2 * (2 : ℝ) ^ k ≤ ‖F z‖
    · have hwo : R' < ‖F z‖ := by linarith
      have hGat : DifferentiableAt ℂ G (F z) :=
        (hGd.mono hE').differentiableAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hwo)
      have hcomp : deriv G (F z) * deriv F z = 1 := by
        have h5 := (hGat.hasDerivAt.comp z (hFat z hz).hasDerivAt)
        have h6 : (G ∘ F) =ᶠ[𝓝 z] id := by
          filter_upwards [hO.mem_nhds hz] with x hx
          exact hGF x hx
        exact (h5.congr_of_eventuallyEq h6.symm).unique (hasDerivAt_id z)
      have hn : ‖deriv G (F z)‖ * ‖deriv F z‖ = 1 := by
        rw [← norm_mul, hcomp, norm_one]
      have hgv : s ^ 2 * g ((s : ℂ) * z) = radTest φ y z := by
        change s ^ 2 * radTest φ 0 ((s : ℂ) * z) = radTest φ y z
        have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
        have h7 : ‖(s : ℂ) * z‖ = s * ‖z‖ := by
          rw [norm_mul, Complex.norm_of_nonneg hs0.le]
        have h8 : -Real.log (s * ‖z‖) - 0 = -Real.log ‖z‖ - y := by
          rw [Real.log_mul hs0.ne' hz', hs, Real.log_exp]
          ring
        unfold radTest
        rw [h7, h8]
        field_simp
      rw [hψ1 (F z) hw, hGF z hz]
      calc s ^ 2 * ‖deriv G (F z)‖ ^ 2 * g ((s : ℂ) * z) * ‖deriv F z‖ ^ 2
          = s ^ 2 * g ((s : ℂ) * z) * (‖deriv G (F z)‖ * ‖deriv F z‖) ^ 2 := by ring
        _ = radTest φ y z := by rw [hn, one_pow, mul_one, hgv]
    · have hw' := not_le.1 hw
      rw [hψ0 (F z) hw', zero_mul]
      symm
      by_contra hne
      have hz' := radTest_mem hφs hne
      have h5 := (hFdist z (h2R z hz')).1
      have h6 := hfar z hz'
      rw [div_le_iff₀ hK0] at h5
      have h7 : 192 * Real.exp 1 * K ≤ K₀ := by
        have h8 : K ≤ K ^ 3 := by
          calc K = K ^ 1 := (pow_one K).symm
            _ ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
        have h9 : 192 * Real.exp 1 * K ≤ 192 * 2.72 * K ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1.le (by norm_num)) h8 hK0.le (by norm_num)
        nlinarith
      have h10 : 4 * R' * (Real.exp 1 * K) ≤ ‖F z‖ * (Real.exp 1 * K) := by
        calc 4 * R' * (Real.exp 1 * K) ≤ 4 * (48 * (a * R)) * (Real.exp 1 * K) := by
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = a * R * (192 * Real.exp 1 * K) := by ring
          _ ≤ a * R * K₀ := mul_le_mul_of_nonneg_left h7 (by positivity)
          _ = a * (K₀ * R) := by ring
          _ ≤ a * (Real.exp 1 * ‖z‖) := mul_le_mul_of_nonneg_left h6 ha.le
          _ = Real.exp 1 * (a * ‖z‖) := by ring
          _ ≤ Real.exp 1 * (‖F z‖ * K) := mul_le_mul_of_nonneg_left h5 he0.le
          _ = ‖F z‖ * (Real.exp 1 * K) := by ring
      have h11 := le_of_mul_le_mul_right h10 (by positivity)
      linarith
  subst hOd
  have hid := far_field_identity hA hO hd (radT hφ hφs y) ψ hsupp hsupp' hψF
  have hest := far_field_estimate (γ := γ) (lam := lam) (a := a) (K := K) (F := F) hγ ha hK
    (radT hφ hφs y) (fun z => div_nonneg (hφ0 _) (by positivity))
    (integral_radTest hφ hφs hφ1 y) (fun z hz => by
      have h5 := (hFdist z (h2R z (radTest_tsupport hφs y hz))).2.2
      exact h5)
  refine ⟨ψ, hψs, hψB, ?_⟩
  have hQ : 0 < quantumQ γ := by
    unfold quantumQ
    positivity
  have hlog : |Real.log a - y| ≤ |Real.log R'| + Real.log 48 + 2 * Real.log K + Real.log K₀ + 1 := by
    have haR : 0 < a * R := mul_pos ha hR
    have l1 : Real.log R' ≤ Real.log 48 + Real.log (a * R) := by
      rw [← Real.log_mul (by norm_num) haR.ne']
      exact Real.log_le_log hR' h1
    have l2 : Real.log (a * R) ≤ Real.log 48 + 2 * Real.log K + Real.log R' := by
      have h5 := Real.log_le_log haR h2
      have hK0 : K ≠ 0 := (zero_lt_one.trans_le hK).ne'
      rw [Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hK0)) hR'.ne',
        Real.log_mul (by norm_num) (pow_ne_zero 2 hK0), Real.log_pow] at h5
      exact_mod_cast h5
    have l3 : Real.log (a * R) = Real.log a + Real.log R := Real.log_mul ha.ne' hR.ne'
    have l4 : y + Real.log K₀ + Real.log R ≤ 0 := by
      have h5 := Real.log_le_log (by positivity) hsR1
      rw [Real.log_mul hs0.ne' (by positivity), Real.log_mul hK₀0.ne' hR.ne', Real.log_one, hs,
        Real.log_exp] at h5
      linarith
    have l5 : 0 ≤ y + 1 + Real.log K₀ + Real.log R := by
      have h5 := Real.log_le_log one_pos hsR2
      rw [Real.log_mul hs0.ne' (by positivity), Real.log_mul he0.ne' (by positivity),
        Real.log_mul hK₀0.ne' hR.ne', Real.log_one, hs, Real.log_exp, Real.log_exp] at h5
      linarith
    have l6 : 0 ≤ Real.log K := Real.log_nonneg hK
    have l7 : 0 ≤ Real.log K₀ :=
      Real.log_nonneg (by have := one_le_pow₀ (n := 3) hK; linarith)
    have l8 : 0 ≤ Real.log 48 := Real.log_nonneg (by norm_num)
    have l9 := le_abs_self (Real.log R')
    have l10 := neg_abs_le (Real.log R')
    rw [abs_le]
    constructor <;> linarith
  have hsplit : h (radT hφ hφs y) - quantumQ γ * y - h' ψ + 2 / γ * Real.log lam
      = ((∫ z, (quantumQ γ * Real.log ‖deriv F z‖ - 2 / γ * Real.log lam) * radT hφ hφs y z)
          - (quantumQ γ * Real.log a - 2 / γ * Real.log lam))
        + quantumQ γ * (Real.log a - y) := by
    rw [hid]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hQ]
  calc _ ≤ quantumQ γ * Real.log K + quantumQ γ *
        (|Real.log R'| + Real.log 48 + 2 * Real.log K + Real.log K₀ + 1) :=
        add_le_add hest (mul_le_mul_of_nonneg_left hlog hQ.le)
    _ = _ := by ring

/-- `FarBoundStmt` holds. -/
theorem farBound_proof : FarBoundStmt := fun _ hγ _ hφ hφ0 hφs hφ1 _ _ hK hK₀ =>
  far_field_bound far_push hγ hφ hφ0 hφs hφ1 hK hK₀

end IGBlueprint.N765

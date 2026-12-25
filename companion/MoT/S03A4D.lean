import MoT.S03A4C
import MoT.S03A2B

/-!
# A4, part D: the error in the field value

`cmp_val`: the field in the new chart on the test at `z` of scale `ε` is, up to `o(1)`, the old field on the test at `Ψ z` of scale
`|Ψ'(z)| ε`, plus `Q log |Ψ'(z)|`; uniformly in `z` near `z₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A4

open MoT.S03A3

variable {U V : Window} {ψ Ψ : ℂ → ℂ} {z₀ : ℂ} {ρ C : ℝ} {φ : ℂ → ℝ}

theorem atScale_eps (φ : ℂ → ℝ) (x : ℂ) (s : ℝ) (w : ℂ) : atScale φ x s w = (Real.exp (-s) ^ 2)⁻¹ * φ ((w - x) / Real.exp (-s)) := by
  unfold atScale
  rw [Real.exp_neg, inv_pow, inv_inv, Complex.ofReal_inv, div_inv_eq_mul, mul_comm (w - x)]

theorem exp_shift {a s : ℝ} (ha : 0 < a) : Real.exp (-(s - Real.log a)) = Real.exp (-s) * a := by
  rw [show -(s - Real.log a) = -s + Real.log a by ring, Real.exp_add, Real.exp_log ha]

/-- The difference of the transported test and the test at the image point is a bump. -/
theorem LChart.diff (H : LChart ψ V U Ψ z₀ ρ C) (hφ : IsAvg φ) {P : ℝ} (hP : Prof φ P) {t₁ : Test V} {D t₂ : Test U} {z : ℂ} {s : ℝ}
    (hD : ∀ w ∈ points V, D (ψ w) * ‖deriv ψ w‖ ^ 2 = t₁ w) (hDs : tsupport (D : ℂ → ℝ) ⊆ ψ '' points V)
    (h1 : ∀ w, t₁ w = atScale φ z s w) (h2 : ∀ w, t₂ w = atScale φ (Ψ z) (s - Real.log ‖deriv Ψ z‖) w)
    (hrot : ∀ u, φ (deriv Ψ z / ‖deriv Ψ z‖ * u) = φ u) (hz : ‖z - z₀‖ < ρ / 2) (he : C ^ 2 * Real.exp (-s) < ρ / 8)
    (he1 : C ^ 2 * Real.exp (-s) ≤ 1) :
    IsBump (Ψ z) (C * (C ^ 2 * Real.exp (-s))) (3 * C ^ 8 * (12 * P * C ^ 10 / Real.exp (-s))) (D - t₂ : Test U) := by
  classical
  have hN := H.nice
  have hC := hN.one
  have hρ := hN.pos
  set ε := Real.exp (-s) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hεC : ε ≤ C ^ 2 * ε := by nlinarith [one_le_pow₀ hC (n := 2)]
  have hball : ∀ t ≤ ρ / 4, Metric.closedBall z t ⊆ Metric.ball z₀ ρ := fun t ht =>
    Metric.closedBall_subset_ball' (by rw [dist_eq_norm]; linarith)
  have hzB : z ∈ Metric.ball z₀ ρ := hball (ρ / 4) le_rfl (Metric.mem_closedBall_self (by positivity))
  have ha0 := (hN.inv_sq hzB).1
  set a := deriv Ψ z with ha
  have ht1 : tsupport (t₁ : ℂ → ℝ) ⊆ Metric.ball z₀ ρ := by
    rw [show (t₁ : ℂ → ℝ) = atScale φ z s from funext h1]
    exact (hφ.tsupp z s).trans (hball _ (by linarith))
  obtain ⟨hD1, hD0⟩ := H.push hD hDs ht1
  have hsub : ∀ w, (D - t₂ : Test U) w = D w - t₂ w := fun w => rfl
  -- read in the chart
  set d : ℂ → ℝ := fun w => if w ∈ Metric.ball z₀ ρ then (D - t₂ : Test U) (Ψ w) * ‖deriv Ψ w‖ ^ 2 else 0 with hd
  have hdB : ∀ w ∈ Metric.ball z₀ ρ, d w = (D - t₂ : Test U) (Ψ w) * ‖deriv Ψ w‖ ^ 2 := fun w hw => ite_eq_left hw
  have hbump : IsBump z (C ^ 2 * ε) (12 * P * C ^ 10 / ε) d := by
    refine diff_bump hN hP hε0 ((Metric.ball_subset_closedBall).trans (hball _ (by linarith))) hrot (fun w hw => ?_) fun w hw => ite_eq_right hw
    rw [hdB w hw, hsub, sub_mul, hD1 w hw, h1, h2, atScale_eps, atScale_eps, exp_shift ha0, ← hε, ← ha]
    push_cast
    field_simp
  refine push_bump hN (by positivity) he1 (hball _ (by linarith)) hbump (fun w hw => (hdB w hw).symm) fun w hw => ?_
  rw [hsub, hD0 w hw, zero_sub, neg_eq_zero, h2]
  refine hφ.off ?_
  rw [exp_shift ha0, ← hε]
  by_contra hlt
  push Not at hlt
  refine hw (hN.image (by positivity : 0 < ρ / 4) (hball _ le_rfl) (mem_ball_iff_norm.2 (hlt.trans_le ?_)))
  rw [div_div, div_div, le_div_iff₀ (by positivity)]
  have : ‖a‖ ≤ C := hN.dup z hzB
  calc ε * ‖a‖ * (4 * (C * 2)) ≤ ε * C * (4 * (C * 2)) := by gcongr
    _ = 8 * (C ^ 2 * ε) := by ring
    _ ≤ ρ := by linarith

/-- **The error in the field value is uniformly `o(1)`.** -/
theorem cmp_val (γ : ℝ) (H : LChart ψ V U Ψ z₀ ρ C) {h : Fld U} {r C₀ : ℝ} (hr : 0 < r) (hO : OT h (Ψ z₀) r C₀) (hφ : IsAvg φ) :
    ∃ r₁ > 0, r₁ ≤ ρ ∧ ∀ δ > 0, ∀ᶠ s : ℝ in atTop, ∀ z ∈ Metric.ball z₀ r₁, (∀ u, φ (deriv Ψ z / ‖deriv Ψ z‖ * u) = φ u) →
      tsupport (atScale φ z s) ⊆ points V → tsupport (atScale φ (Ψ z) (s - Real.log ‖deriv Ψ z‖)) ⊆ points U →
      |chg γ V ψ h (asTest V (atScale φ z s)) - (h (asTest U (atScale φ (Ψ z) (s - Real.log ‖deriv Ψ z‖))) +
        Q γ * Real.log ‖deriv Ψ z‖)| ≤ δ := by
  have hN := H.nice
  have hC := hN.one
  have hρ := hN.pos
  obtain ⟨h0, hO⟩ := hO
  obtain ⟨P, hP⟩ := exists_prof (hφ.smooth.of_le (by norm_cast)) hφ.supp
  have hP1 := hP.one
  obtain ⟨Pu, hPs, hPe, -, hPj⟩ := Lib.N4_6FieldCompose.pullAdd_rule H.conf.diff H.conf.inj H.conf.maps (H.conf.corr_cont γ)
  refine ⟨min (ρ / 2) (r / (2 * C)), by positivity, (min_le_left _ _).trans (by linarith), fun δ hδ => ?_⟩
  set K₁ := C₀ * (3 * C ^ 8 * (12 * P * C ^ 10)) * (C ^ 3) ^ (3 / 2 : ℝ) with hK₁
  filter_upwards [small (C ^ 2) (by positivity : 0 < ρ / 8), small (C ^ 2) one_pos, small (2 * C ^ 3) (half_pos hr),
    small_half K₁ (half_pos hδ), small (|Q γ| * C ^ 2) (half_pos hδ)] with s e1 e2 e3 e4 e5 z hz hrot hzV hzU
  have hz1 : ‖z - z₀‖ < ρ / 2 := (mem_ball_iff_norm.1 hz).trans_le (min_le_left _ _)
  have hz2 : C * ‖z - z₀‖ ≤ r / 2 := by
    have := ((mem_ball_iff_norm.1 hz).trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hzB : z ∈ Metric.ball z₀ ρ := mem_ball_iff_norm.2 (by linarith)
  set ε := Real.exp (-s) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set t₁ := asTest V (atScale φ z s) with ht₁
  set t₂ := asTest U (atScale φ (Ψ z) (s - Real.log ‖deriv Ψ z‖)) with ht₂
  have c1 : ∀ w, t₁ w = atScale φ z s w := hφ.coe hzV
  have c2 : ∀ w, t₂ w = atScale φ (Ψ z) (s - Real.log ‖deriv Ψ z‖) w := hφ.coe hzU
  have hb := H.diff hφ hP (hPj t₁) (hPs t₁) c1 c2 hrot hz1 e1 e2.le
  have g1 : |h (Pu t₁) - h t₂| ≤ δ / 2 := by
    have h3 := hO _ _ _ _ (by positivity) (Metric.ball_subset_ball' (by
      have := hN.up z hzB z₀ (Metric.mem_ball_self hρ)
      rw [dist_eq_norm]
      calc 2 * (C * (C ^ 2 * Real.exp (-s))) + ‖Ψ z - Ψ z₀‖ ≤ r / 2 + r / 2 := add_le_add (by rw [← hε]; linarith) (this.trans hz2)
        _ = r := by ring)) hb
    rw [map_sub] at h3
    refine h3.trans (le_trans (le_of_eq ?_) e4.le)
    rw [← hε, show C * (C ^ 2 * ε) = C ^ 3 * ε by ring, Real.mul_rpow (by positivity) hε0.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_one, hK₁, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    field_simp
  have g2 : |(∫ w, corr γ ψ w * t₁ w) - Q γ * Real.log ‖deriv Ψ z‖| ≤ δ / 2 := by
    refine S03A2.mean_near (U := V) t₁.continuous t₁.hasCompactSupport (fun w => ?_) ?_ (H.conf.corr_cont γ) t₁.tsupport_subset fun w hw => ?_
    · rw [c1]; exact mul_nonneg (sq_nonneg _) (hφ.nonneg _)
    · simp only [c1]
      have := S03A1A.integral_atScale φ z s fun _ => 1
      simpa [hφ.mass] using this
    · have hwV := t₁.tsupport_subset hw
      rw [show (t₁ : ℂ → ℝ) = atScale φ z s from funext c1] at hw
      have hwz : ‖w - z‖ ≤ ε := mem_closedBall_iff_norm.1 (hφ.tsupp z s hw)
      have hwB : w ∈ Metric.ball z₀ ρ := by
        rw [mem_ball_iff_norm]
        have := norm_sub_le_norm_sub_add_norm_sub w z z₀
        have : ε ≤ C ^ 2 * ε := by nlinarith [one_le_pow₀ hC (n := 2)]
        linarith
      unfold corr
      rw [← H.deriv_eq hwB hwV, ← mul_sub, abs_mul]
      calc _ ≤ |Q γ| * (C ^ 2 * ε) := by
            refine mul_le_mul_of_nonneg_left ((hN.log_diff hwB hzB).trans ?_) (abs_nonneg _)
            gcongr
        _ ≤ δ / 2 := by linarith
  unfold chg
  rw [hPe h t₁, show h (Pu t₁) + (∫ w, corr γ ψ w * t₁ w) - (h t₂ + Q γ * Real.log ‖deriv Ψ z‖) =
    (h (Pu t₁) - h t₂) + ((∫ w, corr γ ψ w * t₁ w) - Q γ * Real.log ‖deriv Ψ z‖) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- The factor `e^{λ δ}` in the form of `Cmp`. -/
theorem exp_factor (lam : ℝ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ η > 0, ∀ x y : ℝ, |x - y| ≤ η → Real.exp (lam * x) ≤ (1 + δ) * Real.exp (lam * y) := by
  have h1 : 0 < Real.log (1 + δ) := Real.log_pos (by have : (0 : ℝ) < δ := hδ; linarith)
  have h0 : 0 < |lam| + 1 := by positivity
  refine ⟨Real.log (1 + δ) / (|lam| + 1), by positivity, fun x y hxy => ?_⟩
  have h2 : lam * x - lam * y ≤ Real.log (1 + δ) := by
    rw [le_div_iff₀ h0] at hxy
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg (x - y)]
  calc Real.exp (lam * x) = Real.exp (lam * x - lam * y) * Real.exp (lam * y) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (Real.log (1 + δ)) * Real.exp (lam * y) := by gcongr
    _ = _ := by rw [Real.exp_log (by positivity)]

/-- The densities: `c(s) = e^{-b(s+I)}`, `λ Q = d + b`. -/
theorem dens_factor {b lam q I d s l X Y : ℝ} {δ : ℝ≥0} (hq : lam * q = d + b)
    (h : Real.exp (lam * X) ≤ (1 + δ) * Real.exp (lam * (Y + q * l)) ∧ Real.exp (lam * (Y + q * l)) ≤ (1 + δ) * Real.exp (lam * X)) :
    Real.exp (-b * (s + I)) * Real.exp (lam * X) ≤ (1 + δ) * (Real.exp (d * l) * (Real.exp (-b * (s - l + I)) * Real.exp (lam * Y))) ∧
    Real.exp (d * l) * (Real.exp (-b * (s - l + I)) * Real.exp (lam * Y)) ≤ (1 + δ) * (Real.exp (-b * (s + I)) * Real.exp (lam * X)) := by
  have e : Real.exp (d * l) * (Real.exp (-b * (s - l + I)) * Real.exp (lam * Y)) =
      Real.exp (-b * (s + I)) * Real.exp (lam * (Y + q * l)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination (-l) * hq
  have h0 := (Real.exp_pos (-b * (s + I))).le
  rw [e]
  constructor
  · calc _ ≤ Real.exp (-b * (s + I)) * ((1 + δ) * Real.exp (lam * (Y + q * l))) := mul_le_mul_of_nonneg_left h.1 h0
      _ = _ := by ring
  · calc _ ≤ Real.exp (-b * (s + I)) * ((1 + δ) * Real.exp (lam * X)) := mul_le_mul_of_nonneg_left h.2 h0
      _ = _ := by ring

end MoT.S03A4

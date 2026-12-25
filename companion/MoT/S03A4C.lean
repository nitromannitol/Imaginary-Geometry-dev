import MoT.S03A4B
import MoT.S03A1AF
import MoT.S03F1D

/-!
# A4, part C: the field on transported tests

`OT h p r C₀`: the uniform test estimate of 3.A3 near `p`, for tests of `U` itself. `chg_OT`: it passes to the field in the new chart.
`cmp_val`: "the error in the field value is uniformly `o(1)`".
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A4

open MoT.S03A3

/-- The uniform test estimate near `p`, for tests of `U`. -/
def OT {U : Window} (h : Fld U) (p : ℂ) (r C₀ : ℝ) : Prop :=
  0 ≤ C₀ ∧ ∀ (D : Test U) (z : ℂ) (a A : ℝ), 0 < a → Metric.ball z (2 * a) ⊆ Metric.ball p r → IsBump z a A D → |h D| ≤ C₀ * A * a ^ (3 / 2 : ℝ)

variable {U V : Window}

theorem bump_tsupport {z : ℂ} {a A : ℝ} {g : ℂ → ℝ} (h : IsBump z a A g) : tsupport g ⊆ Metric.closedBall z a := by
  refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
  by_contra hn
  rw [mem_closedBall_iff_norm, not_le] at hn
  exact hw (h.supp w hn)

theorem OT_of_unif {h : Fld U} {W B : Window} (hW : W ≤ U) {p : ℂ} {r : ℝ} (hB : Metric.ball p r ⊆ points B)
    (hUW : points U ∩ Metric.ball p r ⊆ points W) (H : UnifTest B (restrictField W h)) : ∃ C₀, OT h p r C₀ := by
  obtain ⟨C₀, h0, hC⟩ := H
  refine ⟨C₀, h0, fun D z a A ha hz hD => ?_⟩
  have hs : tsupport (D : ℂ → ℝ) ⊆ points W := fun w hw => hUW ⟨D.tsupport_subset hw, hz (Metric.closedBall_subset_ball (by linarith)
    (bump_tsupport hD hw))⟩
  have h1 : ∀ w, asTest W D w = D w := S10.asTest_coe D.contDiff D.hasCompactSupport hs
  have h2 : restrictField W h (asTest W D) = h D := by
    rw [Lib.N2_3R.restrictField_apply hW]
    congr 1
    ext w
    rw [S03F1.asTest_apply hW, h1]
  rw [← h2]
  exact hC _ z a A ha (hz.trans hB) (by rwa [show (asTest W D : ℂ → ℝ) = D from funext h1])

theorem unif_of_OT {h : Fld U} {W B : Window} (hW : W ≤ U) {p : ℂ} {r C₀ : ℝ} (hB : points B ⊆ Metric.ball p r)
    (H : OT h p r C₀) : UnifTest B (restrictField W h) := by
  refine ⟨C₀, H.1, fun ψ z a A ha hz hψ => ?_⟩
  rw [Lib.N2_3R.restrictField_apply hW]
  exact H.2 _ z a A ha (hz.trans hB) (by rwa [show (asTest U ψ : ℂ → ℝ) = ψ from funext (S03F1.asTest_apply hW ψ)])

/-- Near `z₀`, the chart `ψ : V → U` is the restriction of the holomorphic chart `Ψ`, and points off `V` go off `U`. -/
structure LChart (ψ : ℂ → ℂ) (V U : Window) (Ψ : ℂ → ℂ) (z₀ : ℂ) (ρ C : ℝ) : Prop where
  conf : Conf ψ V U
  nice : Nice Ψ z₀ ρ C
  eqOn : ∀ w ∈ Metric.ball z₀ ρ, w ∈ points V → Ψ w = ψ w
  off : ∀ w ∈ Metric.ball z₀ ρ, w ∉ points V → Ψ w ∉ points U

variable {ψ Ψ : ℂ → ℂ} {z₀ : ℂ} {ρ C : ℝ}

theorem LChart.deriv_eq (H : LChart ψ V U Ψ z₀ ρ C) {w : ℂ} (hw : w ∈ Metric.ball z₀ ρ) (hV : w ∈ points V) : deriv Ψ w = deriv ψ w := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hw, V.isOpen.mem_nhds hV] with x h1 h2 using H.eqOn x h1 h2

theorem off_supp {D : Test U} {w : ℂ} (h : w ∉ points U) : D w = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => h (D.tsupport_subset h')

/-- The transported test, read in the chart `Ψ`. -/
theorem LChart.push (H : LChart ψ V U Ψ z₀ ρ C) {φ : Test V} {D : Test U}
    (hD : ∀ z ∈ points V, D (ψ z) * ‖deriv ψ z‖ ^ 2 = φ z) (hs : tsupport (D : ℂ → ℝ) ⊆ ψ '' points V)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ Metric.ball z₀ ρ) :
    (∀ w ∈ Metric.ball z₀ ρ, D (Ψ w) * ‖deriv Ψ w‖ ^ 2 = φ w) ∧ ∀ w, w ∉ Ψ '' Metric.ball z₀ ρ → D w = 0 := by
  constructor
  · intro w hw
    by_cases hV : w ∈ points V
    · rw [H.eqOn w hw hV, H.deriv_eq hw hV, hD w hV]
    · rw [off_supp (H.off w hw hV), off_supp hV, zero_mul]
  · intro w hw
    by_contra h0
    obtain ⟨v, hv, rfl⟩ := hs (subset_tsupport _ h0)
    have h1 : φ v ≠ 0 := by
      rw [← hD v hv]
      exact mul_ne_zero h0 (pow_ne_zero 2 (norm_ne_zero_iff.2 (H.conf.deriv_ne hv)))
    have h2 := hφ (subset_tsupport _ h1)
    exact hw ⟨v, h2, H.eqOn v h2 hv⟩

theorem radius_le {z p : ℂ} {a r : ℝ} (ha : 0 < a) (h : Metric.ball z a ⊆ Metric.ball p r) : a ≤ r := by
  by_contra hlt
  push Not at hlt
  have hr : 0 < r := Metric.pos_of_mem_ball (h (Metric.mem_ball_self ha))
  have h1 := measure_mono (μ := volume) h
  rw [Complex.volume_ball, Complex.volume_ball] at h1
  have hpi : (NNReal.pi : ℝ≥0∞) ≠ 0 := by simp [NNReal.pi_ne_zero]
  rw [ENNReal.mul_le_mul_iff_left hpi ENNReal.coe_ne_top, ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_pow hr.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  nlinarith

/-- The logarithm of the derivative is bounded and Lipschitz. -/
theorem Nice.log_diff (h : Nice Ψ z₀ ρ C) {z w : ℂ} (hz : z ∈ Metric.ball z₀ ρ) (hw : w ∈ Metric.ball z₀ ρ) :
    |Real.log ‖deriv Ψ z‖ - Real.log ‖deriv Ψ w‖| ≤ C ^ 2 * ‖z - w‖ := by
  have hC := h.one
  have key : ∀ x ∈ Metric.ball z₀ ρ, ∀ y ∈ Metric.ball z₀ ρ, Real.log ‖deriv Ψ x‖ - Real.log ‖deriv Ψ y‖ ≤ C ^ 2 * ‖x - y‖ := fun x hx y hy => by
    have px := (h.inv_sq hx).1
    have py := (h.inv_sq hy).1
    rw [← Real.log_div px.ne' py.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one py.ne', div_eq_mul_inv]
    have h1 : ‖deriv Ψ x‖ - ‖deriv Ψ y‖ ≤ C * ‖x - y‖ := (norm_sub_norm_le _ _).trans (h.dlip x hx y hy)
    have h2 : ‖deriv Ψ y‖⁻¹ ≤ C := (inv_le_iff_one_le_mul₀ py).2 (h.dlo y hy)
    calc _ ≤ C * ‖x - y‖ * C := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  refine abs_sub_le_iff.2 ⟨key z hz w hw, ?_⟩
  rw [norm_sub_rev]; exact key w hw z hz

theorem Nice.log_bdd (h : Nice Ψ z₀ ρ C) {z : ℂ} (hz : z ∈ Metric.ball z₀ ρ) : |Real.log ‖deriv Ψ z‖| ≤ Real.log C := by
  have hC := h.one
  have pz := (h.inv_sq hz).1
  refine abs_le.2 ⟨?_, Real.log_le_log pz (h.dup z hz)⟩
  rw [← Real.log_inv]
  refine Real.log_le_log (by positivity) (inv_le_of_inv_le₀ pz ?_)
  exact (inv_le_iff_one_le_mul₀ pz).2 (h.dlo z hz)

theorem rpow_mono_exp {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : a ^ 2 ≤ a ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast a 2]
  exact Real.rpow_le_rpow_of_exponent_ge ha h1 (by norm_num)

/-- The integral of a bounded function against a bump. -/
theorem bump_int {u g : ℂ → ℝ} {z : ℂ} {a A M : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hg : IsBump z a A g) (hM0 : 0 ≤ M)
    (hM : ∀ w, g w ≠ 0 → |u w| ≤ M) : |∫ w, u w * g w| ≤ M * A * (π * a ^ 2) := by
  have h1 : ∫ w, u w * g w = ∫ w in Metric.closedBall z a, u w * g w :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      rw [mem_closedBall_iff_norm, not_le] at hw; rw [hg.supp w hw, mul_zero]).symm
  have h2 : (volume : Measure ℂ).real (Metric.closedBall z a) = π * a ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ← ENNReal.ofReal_pow ha.le, ENNReal.toReal_ofReal (by positivity)]
    simp [mul_comm]
  rw [h1, ← Real.norm_eq_abs, ← h2]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun w _ => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases h0 : g w = 0
  · rw [h0, abs_zero, mul_zero]; positivity
  · exact mul_le_mul (hM w h0) (hg.bdd w) (abs_nonneg _) hM0

/-- **The uniform test estimate in the new chart.** -/
theorem chg_OT (γ : ℝ) (H : LChart ψ V U Ψ z₀ ρ C) {h : Fld U} {r C₀ : ℝ} (hr : 0 < r) (hO : OT h (Ψ z₀) r C₀) :
    ∃ r' > 0, r' < ρ ∧ ∃ C', OT (chg γ V ψ h) z₀ r' C' := by
  have hN := H.nice
  have hC := hN.one
  have hρ := hN.pos
  obtain ⟨h0, hO⟩ := hO
  set r' := min (ρ / 2) (min 1 (r / (2 * C))) with hr'
  have hr0 : 0 < r' := by positivity
  have hr1 : r' ≤ ρ / 2 := min_le_left _ _
  have hr2 : r' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : 2 * C * r' ≤ r := by
    have : r' ≤ r / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀' (by positivity)] at this
  set M := |Q γ| * Real.log C with hM
  have hM0 : 0 ≤ M := mul_nonneg (abs_nonneg _) (Real.log_nonneg hC)
  refine ⟨r', hr0, by linarith, C₀ * (3 * C ^ 8) * C ^ (3 / 2 : ℝ) + M * π, by positivity, fun φ z a A ha hz hφ => ?_⟩
  obtain ⟨P, hPs, hPe, -, hPj⟩ := Lib.N4_6FieldCompose.pullAdd_rule H.conf.diff H.conf.inj H.conf.maps (H.conf.corr_cont γ)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hφ.bdd z)
  have ha1 : 2 * a ≤ r' := radius_le (by linarith) hz
  have hzr : ‖z - z₀‖ < r' := mem_ball_iff_norm.1 (hz (Metric.mem_ball_self (by linarith)))
  have hzB : Metric.closedBall z (2 * a) ⊆ Metric.ball z₀ ρ := by
    rw [← closure_ball z (by linarith : 2 * a ≠ 0)]
    exact ((closure_mono hz).trans Metric.closure_ball_subset_closedBall).trans (Metric.closedBall_subset_ball (by linarith))
  have hsB : tsupport (φ : ℂ → ℝ) ⊆ Metric.ball z₀ ρ := ((bump_tsupport hφ).trans (Metric.closedBall_subset_closedBall (by linarith))).trans hzB
  obtain ⟨hD, hD0⟩ := H.push (hPj φ) (hPs φ) hsB
  have hbump := push_bump hN ha (by linarith) hzB hφ hD hD0
  have h1 := hO (P φ) (Ψ z) (C * a) _ (by positivity) (Metric.ball_subset_ball' (by
    have := hN.up z (hzB (Metric.mem_closedBall_self (by linarith))) z₀ (Metric.mem_ball_self hρ)
    rw [dist_eq_norm]
    calc 2 * (C * a) + ‖Ψ z - Ψ z₀‖ ≤ C * r' + C * r' :=
          add_le_add (by nlinarith) (this.trans (mul_le_mul_of_nonneg_left hzr.le (by linarith)))
      _ ≤ r := by linarith)) hbump
  have h2 : |∫ w, corr γ ψ w * φ w| ≤ M * A * (π * a ^ 2) := by
    refine bump_int ha hA0 hφ hM0 fun w hw => ?_
    have hw' := subset_tsupport _ hw
    unfold corr
    rw [abs_mul, ← H.deriv_eq (hsB hw') (φ.tsupport_subset hw')]
    exact mul_le_mul_of_nonneg_left (hN.log_bdd (hsB hw')) (abs_nonneg _)
  have h3 := rpow_mono_exp ha (by linarith)
  unfold chg
  rw [hPe h φ]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [Real.mul_rpow (by linarith) ha.le]
  calc _ = C₀ * (3 * C ^ 8) * C ^ (3 / 2 : ℝ) * A * a ^ (3 / 2 : ℝ) + M * π * A * a ^ 2 := by ring
    _ ≤ C₀ * (3 * C ^ 8) * C ^ (3 / 2 : ℝ) * A * a ^ (3 / 2 : ℝ) + M * π * A * a ^ (3 / 2 : ℝ) := by gcongr
    _ = _ := by ring

/-! ## The comparison of the values -/

/-- A smooth average: probability density with support in the unit disk. -/
structure IsAvg (φ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  nonneg : ∀ z, 0 ≤ φ z
  mass : ∫ z, φ z = 1
  supp : ∀ z, 1 ≤ ‖z‖ → φ z = 0

variable {φ : ℂ → ℝ}

theorem IsAvg.off (H : IsAvg φ) {x : ℂ} {s : ℝ} {w : ℂ} (h : Real.exp (-s) ≤ ‖w - x‖) : atScale φ x s w = 0 := by
  unfold atScale
  rw [H.supp, mul_zero]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
  nlinarith [S03A1A.exp_cancel s, Real.exp_pos s, mul_le_mul_of_nonneg_left h (Real.exp_pos s).le]

theorem IsAvg.tsupp (H : IsAvg φ) (x : ℂ) (s : ℝ) : tsupport (atScale φ x s) ⊆ Metric.closedBall x (Real.exp (-s)) := by
  refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
  by_contra h
  rw [mem_closedBall_iff_norm, not_le] at h
  exact hw (H.off h.le)

theorem IsAvg.coe (H : IsAvg φ) {x : ℂ} {s : ℝ} (h : tsupport (atScale φ x s) ⊆ points U) (w : ℂ) :
    asTest U (atScale φ x s) w = atScale φ x s w := by
  refine S10.asTest_coe ?_ ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (H.tsupp x s)) h w
  unfold atScale
  exact contDiff_const.mul (H.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem small (K : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ s : ℝ in atTop, K * Real.exp (-s) < δ := by
  have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K
  rw [mul_zero] at this
  exact this.eventually (gt_mem_nhds hδ)

theorem small_half (K : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ s : ℝ in atTop, K * Real.exp (-s) ^ (1 / 2 : ℝ) < δ := by
  have h1 : Tendsto (fun s : ℝ => Real.exp (-s) ^ (1 / 2 : ℝ)) atTop (𝓝 (0 ^ (1 / 2 : ℝ))) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero).rpow_const (Or.inr (by norm_num))
  have := h1.const_mul K
  rw [Real.zero_rpow (by norm_num), mul_zero] at this
  exact this.eventually (gt_mem_nhds hδ)

end MoT.S03A4

import IGBlueprint.Lib.N29_7FinSlit
import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import LQGMetric.Papers.CONF.S3D127A1
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S03A6AC
import MoT.Anc11Def
import MoT.S03A2F
import MoT.Sk04Def

/-!
# Piece 9b2b, part A: a constant added to any field; balls and the scale of area one

* `area_shift_any`: the approximants of the area are multiplied exactly by `e^{γ c}`; so the rule for a constant holds for EVERY field which has an area.
* `cont_at`, `Grows.sphere`, `scale_lim`: continuity of the mass of balls, and convergence of the scale of area one in a moving chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open Anc

variable {γ : ℝ}

/-! ## A constant added to any field -/

theorem dens_shift {U : Window} (h : Fld U) (c s : ℝ) (z : ℂ) : areaDens γ (shift h c) s z = Real.exp (γ * c) * areaDens γ h s z := by
  unfold areaDens
  split_ifs with hz
  · obtain ⟨h1, -⟩ := S03A6A.avT_spec hz
    have h2 : ∫ w, (asTest U (atScale bulkBump z s)) w = 1 := by
      have : ((asTest U (atScale bulkBump z s) : Test U) : ℂ → ℝ) = atScale bulkBump z s := h1
      rw [this]; exact S03A1A.integral_atScale_one S03A1A.isMoll_bulkBump z s
    have h3 : Real.exp (γ * (h (asTest U (atScale bulkBump z s)) + c)) = Real.exp (γ * h (asTest U (atScale bulkBump z s))) * Real.exp (γ * c) := by
      rw [mul_add, Real.exp_add]
    rw [S03F1.shift_eval, h2, mul_one, h3]; ring
  · simp

theorem app_shift {U : Window} (h : Fld U) (c : ℝ) (n : ℕ) : areaApp γ (shift h c) n = ENNReal.ofReal (Real.exp (γ * c)) • areaApp γ h n := by
  unfold areaApp
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext z
  simp only [dens_shift, Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1; ring

/-- **A constant multiplies the area of every field which has one.** -/
theorem area_shift_any {U : Window} {h : Fld U} (H : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)) (c : ℝ) :
    QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ (shift h c)) (qArea γ (shift h c)) ∧
      qArea γ (shift h c) = ENNReal.ofReal (Real.exp (γ * c)) • qArea γ h := by
  have h1 : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ (shift h c)) (ENNReal.ofReal (Real.exp (γ * c)) • qArea γ h) := by
    refine ⟨by simp [H.1], fun K hK hKU => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.2.1 K hK hKU), fun f h1 h2 h3 => ?_⟩
    have e : ∀ j, ∫ z, f z ∂areaSeq γ (shift h c) j = Real.exp (γ * c) * ∫ z, f z ∂areaSeq γ h j := fun j => by
      show ∫ z, f z ∂areaApp γ (shift h c) (2 ^ j) = _
      rw [app_shift, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le]; rfl
    simp only [e]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact (H.2.2 f h1 h2 h3).const_mul _
  exact ⟨qArea_eq h1, S03A2.qArea_unique h1⟩

/-! ## Mass of balls -/

/-- If the circle of radius `x` has mass zero then the mass of the ball is continuous at `x`. -/
theorem cont_at {μ : Measure ℂ} {R x : ℝ} (hf : μ (Metric.ball 0 R) < ⊤) (hx : x < R) (h0 : μ (Metric.sphere 0 x) = 0) :
    ContinuousAt (fun x => μ (Metric.ball 0 x)) x := by
  let ν := μ.restrict (Metric.ball 0 R)
  have hν : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  have h1 : Tendsto (fun y : ℝ => ∫⁻ z, (Metric.ball (0 : ℂ) y).indicator 1 z ∂ν) (𝓝 x) (𝓝 (∫⁻ z, (Metric.ball (0 : ℂ) x).indicator 1 z ∂ν)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun y => measurable_one.indicator measurableSet_ball)
      (Eventually.of_forall fun y => ae_of_all _ fun z => indicator_le_self' (fun _ _ => zero_le) z) (by simp) ?_
    have hs : ∀ᵐ z ∂ν, z ∉ Metric.sphere (0 : ℂ) x :=
      measure_mono_null (fun z hz => not_not.1 hz) (le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) bot_le)
    filter_upwards [hs] with z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hz with h | h
    · filter_upwards [lt_mem_nhds h] with y hy
      rw [indicator_of_mem (mem_ball_zero_iff.2 h), indicator_of_mem (mem_ball_zero_iff.2 hy)]
    · filter_upwards [gt_mem_nhds h] with y hy
      rw [indicator_of_notMem fun h' => (mem_ball_zero_iff.1 h').not_gt h, indicator_of_notMem fun h' => (mem_ball_zero_iff.1 h').not_gt hy]
  have e : ∀ y ≤ R, ∫⁻ z, (Metric.ball (0 : ℂ) y).indicator 1 z ∂ν = μ (Metric.ball 0 y) := fun y hy => by
    rw [lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball, inter_eq_left.2 (Metric.ball_subset_ball hy)]
  rw [e x hx.le] at h1
  refine h1.congr' ?_
  filter_upwards [gt_mem_nhds hx] with y hy using e y hy.le

/-- If the mass of the balls grows continuously then circles have mass zero. -/
theorem sphere_null {μ : Measure ℂ} (G : Sk04.Grows fun x => μ (Metric.ball 0 x)) {r : ℝ} (hr : 0 < r) : μ (Metric.sphere 0 r) = 0 := by
  have h1 : Tendsto (fun x => μ (Metric.ball 0 x)) (𝓝[>] r) (𝓝 (μ (Metric.ball 0 r))) :=
    ((G.cont.continuousAt (Ioi_mem_nhds hr)).tendsto).mono_left nhdsWithin_le_nhds
  have h2 : μ (Metric.closedBall 0 r) ≤ μ (Metric.ball 0 r) :=
    ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with x hx using measure_mono (Metric.closedBall_subset_ball hx))
  have h3 : Metric.sphere (0 : ℂ) r = Metric.closedBall 0 r \ Metric.ball 0 r := by
    ext z; simp only [mem_sphere_zero_iff_norm, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  rw [h3, measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet (G.fin r).ne]
  exact tsub_eq_zero_of_le h2

/-- **Convergence of the scale of area one, in moving charts** `z ↦ c k z`. -/
theorem scale_lim {A : ℝ → ℝ≥0∞} {s : ℝ} {B : ℕ → ℝ → ℝ≥0∞} {c : ℕ → ℝ} (hA : StrictMonoOn A (Ioi 0)) (hs : 0 < s) (e : A s = 1)
    (hm : ∀ k, Monotone (B k)) (hc : ∀ k, 0 < c k) (hcont : ∀ᶠ k in atTop, ∀ x ∈ Ioo (s / 2) (2 * s), ContinuousAt (B k) (c k * x))
    (hl : ∀ x, 0 < x → Tendsto (fun k => B k (c k * x)) atTop (𝓝 (A x))) :
    Tendsto (fun k => scaleOf (B k) ⊤ 1 / c k) atTop (𝓝 s) := by
  have key : ∀ p q, s / 2 < p → p < s → s < q → q < 2 * s → ∀ᶠ k in atTop, p < scaleOf (B k) ⊤ 1 / c k ∧ scaleOf (B k) ⊤ 1 / c k < q := by
    intro p q h1 h2 h3 h4
    obtain ⟨p', p1, p2⟩ := exists_between h2
    obtain ⟨q', q1, q2⟩ := exists_between h3
    have p0 : 0 < p' := (half_pos hs).trans (h1.trans p1)
    have q0 : 0 < q' := hs.trans q1
    have hp : A p' < 1 := e ▸ hA p0 hs p2
    have hq : 1 < A q' := e ▸ hA hs q0 q1
    filter_upwards [hcont, (hl p' p0).eventually (gt_mem_nhds hp), (hl q' q0).eventually (lt_mem_nhds hq)] with k k1 k2 k3
    have ck := hc k
    have hco : ContinuousOn (fun x => B k (c k * x)) (Icc p' q') := fun x hx =>
      (ContinuousAt.comp (f := fun x => c k * x) (k1 x ⟨(h1.trans p1).trans_le hx.1, hx.2.trans_lt (q2.trans h4)⟩) (by fun_prop)).continuousWithinAt
    obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc (p2.trans q1).le hco ⟨k2.le, k3.le⟩
    have hmem : c k * a ∈ {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ B k a = 1} := ⟨mul_pos ck (p0.trans_le ha.1), ENNReal.ofReal_lt_top, ha'⟩
    unfold scaleOf
    rw [ite_eq_left ⟨_, hmem⟩, lt_div_iff₀ ck, div_lt_iff₀ ck]
    constructor
    · refine lt_of_lt_of_le (mul_lt_mul_of_pos_right p1 ck) (le_csInf ⟨_, hmem⟩ fun u hu => le_of_not_gt fun h => ?_)
      rw [mul_comm] at h
      exact k2.not_ge (hu.2.2 ▸ hm k h.le)
    · refine (csInf_le ⟨0, fun u hu => hu.1.le⟩ hmem).trans_lt ?_
      rw [mul_comm]; exact mul_lt_mul_of_pos_right (ha.2.trans_lt q2) ck
  refine tendsto_order.2 ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨p, h1, h2⟩ := exists_between (max_lt hx (half_lt_self hs))
    exact (key p (3 / 2 * s) ((le_max_right _ _).trans_lt h1) h2 (by linarith) (by linarith)).mono fun k hk => ((le_max_left _ _).trans_lt h1).trans hk.1
  · obtain ⟨q, h1, h2⟩ := exists_between (lt_min hy (show s < 2 * s by linarith))
    exact (key (3 / 4 * s) q (by linarith) (by linarith) h1 (h2.trans_le (min_le_right _ _))).mono fun k hk => hk.2.trans (h2.trans_le (min_le_left _ _))

end MoT.S09B2B

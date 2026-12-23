import IGBlueprint.Lib.N72_7FinAbkEqn
import IGBlueprint.Lib.N64_8FinRad

/-!
# Node 72.7, `AbkDom`: the chart from the coordinate of the root to the disc

`gg` is the chart; it is one to one up to turns, open, and it takes the lifted path to the path. `off_trace`: places off all turns of the lifted path go to points off the path.
`tall`: a connected set of places of any height goes to a set connected with `0`. `far_base`, `near_place`: the chart is proper near the free arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Abk
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_3Fin.Lap (em_cont em_nonneg em_int em_bij em_off em_near em_exp em_pos)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverInv_spec)

/-- The chart as a point of the plane. -/
def gg (r : Radial) (τ : ℝ≥0) (z : ℂ) : ℂ := Complex.exp (Complex.I * N72_3Fin.Lap.em r.W τ z)

variable {r : Radial} {τ σ : ℝ≥0} {α g : ℝ}

theorem exp_eq {a b : ℂ} (h : Complex.exp (Complex.I * a) = Complex.exp (Complex.I * b)) : ∃ n : ℤ, a = b + 2 * π * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, mul_left_cancel₀ Complex.I_ne_zero (by rw [hn]; ring)⟩

theorem exp_turn (a : ℂ) (n : ℤ) : Complex.exp (Complex.I * (a + 2 * π * n)) = Complex.exp (Complex.I * a) :=
  Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by ring⟩

theorem cis_exp (y : ℝ) : cis y = Complex.exp (Complex.I * y) := by unfold cis; rw [mul_comm]

theorem nn_int {z : ℂ} (hz : 0 ≤ z.im) (n : ℤ) : 0 ≤ (z + n).im := by simpa using hz

theorem gg_int (hA : AllGen r.W) (z : ℂ) (n : ℤ) : gg r τ (z + n) = gg r τ z := by
  unfold gg; rw [em_int hA, exp_turn]

theorem gg_cont (hA : AllGen r.W) : ContinuousOn (gg r τ) {z | 0 ≤ z.im} :=
  Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (em_cont hA))

theorem gg_mem (hA : AllGen r.W) {z : ℂ} (hz : 0 < z.im) : gg r τ z ∈ r.dom τ := (em_bij hA).mapsTo hz

theorem gg_eq (hA : AllGen r.W) {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.im) (h : gg r τ z = gg r τ w) : ∃ n : ℤ, z = w + n := by
  obtain ⟨n, hn⟩ := exp_eq h
  refine ⟨n, ?_⟩
  rw [← em_int hA] at hn
  rcases (nn_int hw n).eq_or_lt with h1 | h1
  · have h2 : w + n = (((w + n).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [← h1]; simp)
    rw [h2] at hn
    exact absurd hn (em_off hA hz _)
  · exact (em_bij hA).injOn hz h1 hn

theorem gg_surj (hA : AllGen r.W) {p : ℂ} (hp : p ∈ r.dom τ) (h0 : p ≠ 0) (a : ℝ) : ∃ z : ℂ, 0 < z.im ∧ z.re ∈ Ico a (a + 1) ∧ gg r τ z = p := by
  have h1 : Complex.exp (Complex.I * (Complex.log p / Complex.I)) = p := by rw [mul_div_cancel₀ _ Complex.I_ne_zero, Complex.exp_log h0]
  have h5 : Complex.log p / Complex.I ∈ {z : ℂ | Complex.exp (Complex.I * z) ∈ radialDomain r.W τ} := by
    rw [mem_ofPred_eq, h1]; exact hp
  obtain ⟨z, hz, e⟩ := (em_bij (T := τ) hA).surjOn h5
  have h2 : gg r τ z = p := by unfold gg; rw [e, h1]
  refine ⟨z + (-⌊z.re - a⌋ : ℤ), ?_, ?_, by rw [gg_int hA, h2]⟩
  · have : 0 < z.im := hz
    simpa using this
  · have h3 := Int.floor_le (z.re - a)
    have h4 := Int.lt_floor_add_one (z.re - a)
    simp only [Complex.add_re, Int.cast_neg, Complex.neg_re, Complex.intCast_re]
    constructor <;> linarith

theorem gg_open (hA : AllGen r.W) {S : Set ℂ} (hS : IsOpen S) (hH : ∀ z ∈ S, 0 < z.im) : IsOpen (gg r τ '' S) := by
  have h1 : IsOpen ((fun z : ℂ => cis (r.W τ) * Complex.exp (2 * π * Complex.I * z)) '' S) := by
    have h2 : IsOpen ((fun z : ℂ => 2 * π * Complex.I * z) '' S) :=
      (Homeomorph.mulLeft₀ (2 * π * Complex.I : ℂ) (by simp [Real.pi_ne_zero])).isOpenMap _ hS
    have h3 := (Homeomorph.mulLeft₀ _ (show cis (r.W τ) ≠ 0 from Complex.exp_ne_zero _)).isOpenMap _ (Complex.isOpenMap_exp _ h2)
    rw [image_image, image_image] at h3; exact h3
  have h4 := RadGen.isOpen_image_radialInv (RadSew.contW hA.cont τ) h1 (by
    rintro _ ⟨z, hz, rfl⟩
    have h5 := hH z hz
    show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_mul, show ‖cis (r.W τ)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_exp, Real.exp_lt_one_iff]
    have : (2 * π * Complex.I * z).re = -(2 * π * z.im) := by simp [Complex.mul_re, Complex.mul_im]
    rw [this]; have := mul_pos Real.two_pi_pos h5; linarith)
  rw [image_image] at h4
  convert h4 using 1
  exact image_congr fun z hz => em_exp hA (hH z hz).le

theorem cv_nn (hA : AllGen r.W) (u : ℝ≥0) : 0 ≤ (cv r u).im := by
  have h := N23_1Fin.radialCoverTip_im_nonneg' hA 0 u
  rw [N23_1Fin.shiftW_zero, Fnr.tip_cv] at h
  have h1 : ((r.W 0 : ℂ) + fullTurn * cv r u).im = fullTurn * (cv r u).im := by simp [Complex.mul_im]
  rw [h1] at h
  exact nonneg_of_mul_nonneg_right h (by unfold fullTurn; positivity)

theorem cv_nn' (hA : AllGen r.W) (u : ℝ≥0) : 0 ≤ (cv (r.rest τ) u).im := cv_nn (N28_1Fin.allGen_shift hA τ) u

theorem tip_gg (hA : AllGen r.W) (u : ℝ≥0) : r.tip (τ + u) = gg r τ (cv (r.rest τ) u) := tip_em hA τ u

/-- The past at `τ + σ` is the past at `τ` and the path after it. -/
theorem trace_cases {q : ℂ} (h : q ∈ r.trace (τ + σ)) : q ∈ r.trace τ ∨ ∃ u ≤ σ, q = r.tip (τ + u) := by
  obtain ⟨u, hu, rfl⟩ := h
  rcases le_total u τ with h1 | h1
  · exact Or.inl ⟨u, ⟨bot_le, h1⟩, rfl⟩
  · refine Or.inr ⟨u - τ, ?_, by rw [add_tsub_cancel_of_le h1]⟩
    exact tsub_le_iff_left.2 hu.2

theorem dom_off (hw : Whole r) {q : ℂ} (h : q ∈ r.dom τ) : q ∈ D ∧ q ∉ r.trace τ := by
  rw [N64_8Fin.dom_comp hw] at h; exact (connectedComponentIn_subset _ _ h : q ∈ D \ r.trace τ)

theorem off_trace (hw : Whole r) (hA : AllGen r.W) {z : ℂ} (hz : 0 < z.im) (h : ∀ u ≤ σ, ∀ n : ℤ, cv (r.rest τ) u + n ≠ z) : gg r τ z ∉ r.trace (τ + σ) := fun h1 => by
  rcases trace_cases h1 with h2 | ⟨u, hu, h2⟩
  · exact (dom_off hw (gg_mem hA hz)).2 h2
  · rw [tip_gg hA] at h2
    obtain ⟨n, hn⟩ := gg_eq hA hz (cv_nn' hA u) h2
    exact h u hu n hn.symm

/-- **A connected set of places of any height** goes to a set connected with `0`. -/
theorem tall (hA : AllGen r.W) {M : Set ℂ} (hM : IsPreconnected M) (hH : ∀ z ∈ M, 0 < z.im) (hh : ∀ c : ℝ, ∃ z ∈ M, c < z.im) :
    IsPreconnected (insert (0 : ℂ) (gg r τ '' M)) := by
  refine (hM.image _ ((gg_cont hA).mono fun z hz => (hH z hz).le)).subset_closure (subset_insert _ _) (insert_subset (Metric.mem_closure_iff.2 fun ε hε => ?_) subset_closure)
  obtain ⟨C, hC⟩ := em_near (T := τ) hA
  obtain ⟨z, hz, h1⟩ := hh ((C - Real.log ε) / (2 * π))
  refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
  rw [dist_comm, dist_zero_right]
  unfold gg
  rw [Complex.norm_exp, ← Real.lt_log_iff_exp_lt hε]
  have h2 := (Complex.abs_im_le_norm _).trans (hC z (hH z hz).le)
  have h3 : (N72_3Fin.Lap.em r.W τ z - 2 * π * z).im = (N72_3Fin.Lap.em r.W τ z).im - 2 * π * z.im := by simp [Complex.mul_im]
  rw [h3] at h2
  have h4 := (abs_le.1 h2).1
  rw [div_lt_iff₀ Real.two_pi_pos] at h1
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  linarith

/-- **Places away from `0` stay away from `α`.** -/
theorem far_base (h : Fr r.W τ α g) {κ : ℝ} (hκ : 0 < κ) : ∃ ε > 0, ∀ z : ℂ, 0 ≤ z.im → κ ≤ ‖z‖ → ε < ‖N72_3Fin.Lap.em r.W τ z - α‖ := by
  by_contra! hno
  choose z h1 h2 h3 using fun n : ℕ => hno (1 / (n + 1)) (by positivity)
  obtain ⟨C, hC⟩ := em_near (T := τ) h.gen
  have hb : ∀ n, z n ∈ closedBall (0 : ℂ) ((C + 1 + |α|) / (2 * π)) := fun n => by
    rw [mem_closedBall_zero_iff, le_div_iff₀ Real.two_pi_pos]
    have h4 := hC _ (h1 n)
    have h5 : (1 : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h6 : ‖(2 * π * z n : ℂ)‖ = ‖z n‖ * (2 * π) := by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp; ring
    rw [← h6]
    have h7 : (2 * π * z n : ℂ) = (N72_3Fin.Lap.em r.W τ (z n) - α) - (N72_3Fin.Lap.em r.W τ (z n) - 2 * π * z n) + α := by ring
    rw [h7]
    have h8 := norm_add_le ((N72_3Fin.Lap.em r.W τ (z n) - α) - (N72_3Fin.Lap.em r.W τ (z n) - 2 * π * z n)) (α : ℂ)
    have h9 := norm_sub_le (N72_3Fin.Lap.em r.W τ (z n) - α) (N72_3Fin.Lap.em r.W τ (z n) - 2 * π * z n)
    rw [Complex.norm_real, Real.norm_eq_abs] at h8
    linarith [h3 n]
  have hK : IsCompact (closedBall (0 : ℂ) ((C + 1 + |α|) / (2 * π)) ∩ {z | 0 ≤ z.im ∧ κ ≤ ‖z‖}) :=
    (isCompact_closedBall _ _).inter_right ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_const continuous_norm))
  obtain ⟨w, ⟨-, hw1, hw2⟩, φ, hφ, hl⟩ := hK.tendsto_subseq fun n => ⟨hb n, h1 n, h2 n⟩
  have h4 : Tendsto (fun n => N72_3Fin.Lap.em r.W τ (z (φ n))) atTop (𝓝 (N72_3Fin.Lap.em r.W τ w)) :=
    ((em_cont h.gen) w hw1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => h1 _⟩)
  have h5 : Tendsto (fun n => N72_3Fin.Lap.em r.W τ (z (φ n))) atTop (𝓝 (α : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => h3 _) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have h6 := h.uniq0 hw1 (tendsto_nhds_unique h4 h5)
  rw [h6, norm_zero] at hw2; linarith

end IGBlueprint.Lib.N72_7Fin.Abd

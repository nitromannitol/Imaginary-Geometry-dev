import IGBlueprint.Lib.N11_1RepNearBar

/-! # Node 11.1, `Near`: harmonic functions with zero boundary values in a long band

`band_decay`: a function on the part of a domain in a band `|log ‖z‖ - l| < X`, harmonic, with limits zero at the
boundary and with oscillation at most `C₀` on half of each ball of the domain, is exponentially small in the
middle of the band. No bound of the function is assumed. -/

set_option autoImplicit false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open QuantumZipper (H isOpen_H)

namespace IGBlueprint.Lib.N11_1RepNear

/-- The level relative to `l`. -/
def lv (l : ℝ) (z : ℂ) : ℝ := Real.log ‖z‖ - l

/-- The hypotheses on the function. -/
structure Zb (Q : Set ℂ) (β : ℂ → ℝ) (l X C₀ : ℝ) : Prop where
  op : IsOpen Q
  sub : Q ⊆ H
  comp : ∀ z ∈ Q, ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ H ∧ InjOn Φ H ∧ Φ '' H = connectedComponentIn Q z
  harm : ∀ z ∈ Q, |lv l z| < X → HarmonicAt β z
  zero : ∀ p ∉ Q, p ≠ 0 → |lv l p| < X → Tendsto β (𝓝[Q] p) (𝓝 0)
  osc : ∀ (z : ℂ) (ρ : ℝ), (∀ w ∈ ball z ρ, w ∈ Q ∧ |lv l w| < X) → ∀ w, ‖w - z‖ ≤ ρ / 2 → 0 < ρ →
    |β w - β z| ≤ C₀

variable {Q : Set ℂ} {β : ℂ → ℝ} {l X C₀ : ℝ}

theorem Zb.ne (h : Zb Q β l X C₀) {z : ℂ} (hz : z ∈ Q) : z ≠ 0 := fun h0 => by
  have h1 : (0 : ℝ) < z.im := h.sub hz
  rw [h0] at h1
  exact lt_irrefl _ h1

theorem lv_near {z w : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : t ≤ 1 / 2) (h : ‖w - z‖ ≤ t * ‖z‖) :
    w ≠ 0 ∧ |lv l w - lv l z| ≤ 2 * t := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have ht0 : 0 ≤ t := by
    by_contra hcon
    push Not at hcon
    have := (norm_nonneg _).trans h
    nlinarith
  have h1 : ‖z‖ * (1 - t) ≤ ‖w‖ := by
    have := norm_sub_norm_le z w
    rw [norm_sub_rev] at this
    linarith
  have h2 : ‖w‖ ≤ ‖z‖ * (1 + t) := by
    have := norm_sub_norm_le w z
    linarith
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by nlinarith) h1
  refine ⟨norm_pos_iff.1 hw0, ?_⟩
  have e : lv l w - lv l z = Real.log (‖w‖ / ‖z‖) := by
    rw [Real.log_div hw0.ne' hz0.ne']; unfold lv; ring
  rw [e, abs_le]
  have hq : 0 < ‖w‖ / ‖z‖ := by positivity
  constructor
  · have h3 := Real.one_sub_inv_le_log_of_pos hq
    have h4 : (‖w‖ / ‖z‖)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_div, div_le_iff₀ hw0]
      nlinarith
    linarith
  · have h3 := Real.log_le_sub_one_of_pos hq
    have h4 : ‖w‖ / ‖z‖ ≤ 1 + t := by
      rw [div_le_iff₀ hz0]; linarith
    linarith

/-- The function is bounded in a smaller band; no uniformity. -/
theorem Zb.exists_bd (h : Zb Q β l X C₀) {Y : ℝ} (hY : Y < X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, |lv l z| ≤ Y → |β z| ≤ K := by
  set S : Set ℂ := {z | Real.exp (l - Y) ≤ ‖z‖} ∩ closedBall 0 (Real.exp (l + Y)) with hS
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hSl : ∀ z ∈ S, z ≠ 0 ∧ |lv l z| ≤ Y := fun z hz => by
    have h1 : Real.exp (l - Y) ≤ ‖z‖ := hz.1
    have h2 : ‖z‖ ≤ Real.exp (l + Y) := by simpa using hz.2
    have h0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le h1
    have h3 := (Real.le_log_iff_exp_le h0).2 h1
    have h4 := (Real.log_le_iff_le_exp h0).2 h2
    refine ⟨norm_pos_iff.1 h0, ?_⟩
    unfold lv
    rw [abs_le]
    constructor <;> linarith
  have key : ∃ K : ℝ, ∀ z ∈ S ∩ Q, |β z| ≤ K := by
    refine hc.induction_on (p := fun T => ∃ K : ℝ, ∀ z ∈ T ∩ Q, |β z| ≤ K) ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨K, hK⟩
      exact ⟨K, fun z hz => hK z ⟨hst hz.1, hz.2⟩⟩
    · rintro s t ⟨K, hK⟩ ⟨K', hK'⟩
      refine ⟨max K K', fun z hz => ?_⟩
      rcases hz.1 with h1 | h1
      · exact (hK z ⟨h1, hz.2⟩).trans (le_max_left _ _)
      · exact (hK' z ⟨h1, hz.2⟩).trans (le_max_right _ _)
    · intro p hp
      obtain ⟨hp0, hpl⟩ := hSl p hp
      have hlim : ∃ L : ℝ, Tendsto β (𝓝[Q] p) (𝓝 L) := by
        by_cases hpQ : p ∈ Q
        · exact ⟨β p, ((h.harm p hpQ (hpl.trans_lt hY)).1.continuousAt.tendsto).mono_left nhdsWithin_le_nhds⟩
        · exact ⟨0, h.zero p hpQ hp0 (hpl.trans_lt hY)⟩
      obtain ⟨L, hL⟩ := hlim
      have h1 := hL.abs.eventually (gt_mem_nhds (lt_add_one |L|))
      obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
      exact ⟨U, nhdsWithin_le_nhds hU, |L| + 1, fun z hz => le_of_lt (hUs hz)⟩
  obtain ⟨K, hK⟩ := key
  refine ⟨max K 0, le_max_right _ _, fun z hz hzl => (hK z ⟨⟨?_, ?_⟩, hz⟩).trans (le_max_left _ _)⟩
  · have h0 : 0 < ‖z‖ := norm_pos_iff.2 (h.ne hz)
    unfold lv at hzl
    rw [abs_le] at hzl
    show Real.exp (l - Y) ≤ ‖z‖
    rw [← Real.le_log_iff_exp_le h0]
    linarith [hzl.1]
  · have h0 : 0 < ‖z‖ := norm_pos_iff.2 (h.ne hz)
    unfold lv at hzl
    rw [abs_le] at hzl
    rw [mem_closedBall, dist_zero_right, ← Real.log_le_iff_le_exp h0]
    linarith [hzl.2]

/-- The small constant. -/
def ep : ℝ := (2 * Real.exp (8 * Real.log 192))⁻¹

theorem ep_pos : 0 < ep := by unfold ep; positivity

theorem log192 : 1 ≤ Real.log 192 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

theorem ep_le : ep ≤ 1 / 16 := by
  have h1 : (8 : ℝ) ≤ Real.exp (8 * Real.log 192) := by
    have := Real.add_one_le_exp (8 * Real.log 192)
    linarith [log192]
  unfold ep
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

/-- The weight at the ends of the band. -/
def wg (l Y : ℝ) (z : ℂ) : ℝ := min 1 (Y - |lv l z|)

/-- **Points near the boundary.** -/
theorem Zb.near (h : Zb Q β l X C₀) {Y A : ℝ} (hY : Y < X) (hA0 : 0 ≤ A)
    (hA : ∀ z ∈ Q, |lv l z| < Y → |β z| * wg l Y z ≤ A) {z p : ℂ} (hz : z ∈ Q) (hzl : |lv l z| < Y)
    (hp : p ∉ Q) {d : ℝ} (hd : ‖z - p‖ = d) (hb : ball z d ⊆ Q) (hd1 : d ≤ ep * (‖z‖ * wg l Y z / 8)) :
    |β z| * wg l Y z ≤ A / 2 := by
  set ρ := wg l Y z with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (by linarith)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ2 : ρ ≤ Y - |lv l z| := min_le_right _ _
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (h.ne hz)
  have hd0 : 0 < d := by
    rw [← hd]
    exact norm_pos_iff.2 (sub_ne_zero.2 fun e => hp (e ▸ hz))
  set r := ‖z‖ * ρ / 16 with hr
  have hr0 : 0 < r := by positivity
  have hep := ep_pos
  have hdr : d ≤ 2 * ep * r := hd1.trans_eq (by rw [hr]; ring)
  have hdr' : 8 * d ≤ r := by nlinarith [ep_le]
  have hw : ∀ w ∈ ball p r, w ≠ 0 ∧ |lv l w - lv l z| ≤ ρ / 4 := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have h1 : ‖w - z‖ ≤ ρ / 8 * ‖z‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub w p z
      rw [norm_sub_rev p z, hd] at this
      have e : ρ / 8 * ‖z‖ = 2 * r := by rw [hr]; ring
      linarith
    obtain ⟨a, b⟩ := lv_near (l := l) (h.ne hz) (by linarith) h1
    exact ⟨a, b.trans_eq (by ring)⟩
  have hw2 : ∀ w ∈ ball p r, |lv l w| < Y - ρ / 2 := fun w hw' => by
    have h1 := (hw w hw').2
    have h2 : |lv l w| ≤ |lv l w - lv l z| + |lv l z| := by
      have := abs_add_le (lv l w - lv l z) (lv l z)
      rwa [sub_add_cancel] at this
    linarith
  obtain ⟨Φ, h1, h2, h3⟩ := h.comp z hz
  have hzc : z ∈ connectedComponentIn Q z := mem_connectedComponentIn hz
  have hcQ : connectedComponentIn Q z ⊆ Q := connectedComponentIn_subset _ _
  have hco : IsOpen (connectedComponentIn Q z) := h.op.connectedComponentIn
  have h4 := dec h1 h2 (by rw [h3]; exact fun h => hp (hcQ h)) hd0 (A := 2 * A / ρ) (r := r) (v := β)
    (z := z) (p := p)
    (by rw [h3]; exact (convex_ball z d).isPreconnected.subset_connectedComponentIn (mem_ball_self hd0) hb)
    hd (by linarith) (by positivity) (fun w hw' => by
      rw [h3] at hw'
      exact h.harm w (hcQ hw'.1) (by linarith [hw2 w hw'.2]))
    (fun w hw' => by
      rw [h3] at hw'
      have e1 := hA w (hcQ hw'.1) (by linarith [hw2 w hw'.2])
      have e2 : ρ / 2 ≤ wg l Y w := le_min (by linarith) (by linarith [hw2 w hw'.2])
      rw [le_div_iff₀ hρ0]
      nlinarith [abs_nonneg (β w)])
    (fun q hq hqn => by
      rw [h3] at hqn ⊢
      by_cases hqQ : q ∈ Q
      · have e1 : 𝓝[connectedComponentIn Q z ∩ ball p r] q = ⊥ := by
          have h5 : connectedComponentIn Q q ∩ (connectedComponentIn Q z ∩ ball p r) = ∅ := by
            by_contra hne
            obtain ⟨y, hy1, hy2⟩ := nonempty_iff_ne_empty.2 hne
            have h6 := (connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2.1).symm
            exact hqn (h6 ▸ mem_connectedComponentIn hqQ)
          rw [nhdsWithin, inf_principal_eq_bot]
          filter_upwards [h.op.connectedComponentIn.mem_nhds (mem_connectedComponentIn hqQ)] with y hy hy'
          exact (h5.subset ⟨hy, hy'⟩ : y ∈ (∅ : Set ℂ))
        rw [e1]
        exact tendsto_bot
      · exact (h.zero q hqQ (hw q hq).1 (by linarith [hw2 q hq])).mono_left
          (nhdsWithin_mono _ fun y hy => hcQ hy.1))
  have h5 : 8 * Real.log 192 ≤ Real.log (r / d) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hd0]
    have e : 2 * ep * Real.exp (8 * Real.log 192) = 1 := by unfold ep; field_simp
    calc Real.exp (8 * Real.log 192) * d ≤ Real.exp (8 * Real.log 192) * (2 * ep * r) := by gcongr
      _ = (2 * ep * Real.exp (8 * Real.log 192)) * r := by ring
      _ = r := by rw [e, one_mul]
  have hlog := log192
  have h6 : 2 * (2 * A / ρ) * Real.log 192 / Real.log (r / d) ≤ A / (2 * ρ) := by
    rw [div_le_iff₀ (by linarith)]
    calc 2 * (2 * A / ρ) * Real.log 192 = A / (2 * ρ) * (8 * Real.log 192) := by field_simp; ring
      _ ≤ _ := by gcongr
  calc |β z| * ρ ≤ A / (2 * ρ) * ρ := by gcongr; exact h4.trans h6
    _ = A / 2 := by field_simp

end IGBlueprint.Lib.N11_1RepNear

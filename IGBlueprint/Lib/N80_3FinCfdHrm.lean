import IGBlueprint.Lib.N11_1FinDec
import IGBlueprint.Lib.N79_2Proper

/-!
# Harmonic functions in a ring at the unit circle, with zero values on the circle

`ring_max`: a bound on one circle holds up to the unit circle. `ring_linear`: the function and its gradient vanish linearly at the unit
circle, with a constant which depends only on the radii and on the bound.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinMax (harm_max)

namespace IGBlueprint.Lib.N80_3Fin.Cfd

/-- The open ring between the radius `r` and the unit circle. -/
def ring (r : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < 1}

theorem isOpen_ring (r : ℝ) : IsOpen (ring r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem ring_ball (r : ℝ) : ring r ⊆ ball 0 1 := fun _ hz => mem_ball_zero_iff.2 hz.2

theorem ring_mono {r s : ℝ} (h : r ≤ s) : ring s ⊆ ring r := fun _ hz => ⟨h.trans_lt hz.1, hz.2⟩

/-- The function goes to 0 at the unit circle, from inside. -/
def Zero (g : ℂ → ℝ) : Prop := ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto g (𝓝[ball 0 1] ζ) (𝓝 0)

theorem Zero.neg {g : ℂ → ℝ} (h : Zero g) : Zero fun z => -g z := fun ζ hζ => by simpa using (h ζ hζ).neg

theorem Zero.sub {g k : ℂ → ℝ} (h : Zero g) (h' : Zero k) : Zero fun z => g z - k z := fun ζ hζ => by
  simpa using (h ζ hζ).sub (h' ζ hζ)

theorem frontier_ring {r : ℝ} {p : ℂ} (hp : p ∈ frontier (ring r)) : ‖p‖ = 1 ∨ ‖p‖ = r := by
  have h1 : p ∈ closure (ring r) := hp.1
  have h2 : p ∉ ring r := fun h => hp.2 (by rwa [(isOpen_ring r).interior_eq])
  have h3 : r ≤ ‖p‖ ∧ ‖p‖ ≤ 1 := by
    have : closure (ring r) ⊆ {z | r ≤ ‖z‖} ∩ {z | ‖z‖ ≤ 1} := closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    exact this h1
  rcases h3.2.lt_or_eq with h | h
  · rcases h3.1.lt_or_eq with h' | h'
    · exact absurd ⟨h', h⟩ h2
    · exact Or.inr h'.symm
  · exact Or.inl h

theorem ring_bounded (r : ℝ) : Bornology.IsBounded (ring r) := isBounded_ball.subset (ring_ball r)

/-- One half of the maximum principle in a ring. -/
theorem ring_le {r s N : ℝ} (hrs : r < s) (hN : 0 ≤ N) {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ring r)) (h0 : Zero g)
    (hs : ∀ z : ℂ, ‖z‖ = s → g z ≤ N) : ∀ z : ℂ, z ∈ ring s → g z ≤ N := by
  intro z hz
  have h := harm_max (isOpen_ring s) (ring_bounded s) (w := fun z => g z - N)
    (fun z hz => (hg z (ring_mono hrs.le hz)).sub (harmonicAt_const N)) (fun p hp η hη => ?_) z hz
  · simpa using h
  · rcases frontier_ring hp with h1 | h1
    · have := (h0 p h1).mono_left (nhdsWithin_mono p (ring_ball s))
      filter_upwards [this.eventually (gt_mem_nhds hη)] with z hz
      linarith
    · by_cases hs1 : s < 1
      · have hp' : p ∈ ring r := ⟨by rw [h1]; exact hrs, by rw [h1]; exact hs1⟩
        have h2 : Tendsto g (𝓝[ring s] p) (𝓝 (g p)) := (hg p hp').1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        filter_upwards [h2.eventually (gt_mem_nhds (show g p < N + η by linarith [hs p h1]))] with z hz
        linarith
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact absurd (hz.1.trans hz.2) hs1

/-- **The maximum principle in a ring.** -/
theorem ring_max {r s N : ℝ} (hrs : r < s) (hN : 0 ≤ N) {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ring r)) (h0 : Zero g)
    (hs : ∀ z : ℂ, ‖z‖ = s → |g z| ≤ N) : ∀ z : ℂ, z ∈ ring s → |g z| ≤ N := fun z hz => by
  refine abs_le.2 ⟨?_, ring_le hrs hN hg h0 (fun z hz => (abs_le.1 (hs z hz)).2) z hz⟩
  have := ring_le hrs hN (g := fun z => -g z) (fun z hz => (hg z hz).neg) h0.neg
    (fun z hz => by linarith [(abs_le.1 (hs z hz)).1]) z hz
  linarith

theorem harm_log {z : ℂ} (hz : z ≠ 0) : HarmonicAt (fun z : ℂ => Real.log ‖z‖) z :=
  AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => z) (by fun_prop) hz

theorem ring_log_le {s N : ℝ} (h0s : 0 < s) (hs1 : s < 1) (hN : 0 ≤ N) {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ring s)) (h0 : Zero g)
    (hb : ∀ z ∈ ring s, g z ≤ N) : ∀ z ∈ ring s, g z ≤ N * (Real.log ‖z‖ / Real.log s) := by
  intro z hz
  have hne : ∀ z ∈ ring s, z ≠ 0 := fun z hz => norm_pos_iff.1 (h0s.trans hz.1)
  have hl : Real.log s < 0 := Real.log_neg h0s hs1
  have hcl : ∀ p : ℂ, p ≠ 0 → Tendsto (fun z : ℂ => N / Real.log s * Real.log ‖z‖) (𝓝[ring s] p) (𝓝 (N / Real.log s * Real.log ‖p‖)) :=
    fun p hp => ((harm_log hp).1.continuousAt.tendsto.const_mul _).mono_left nhdsWithin_le_nhds
  have h := harm_max (isOpen_ring s) (ring_bounded s) (w := fun z => g z - N / Real.log s * Real.log ‖z‖)
    (fun z hz => (hg z hz).sub ((harm_log (hne z hz)).const_smul (c := N / Real.log s))) (fun p hp η hη => ?_) z hz
  · have e : N * (Real.log ‖z‖ / Real.log s) = N / Real.log s * Real.log ‖z‖ := by ring
    rw [e]; simpa using h
  · rcases frontier_ring hp with h1 | h1
    · have h3 := (h0 p h1).mono_left (nhdsWithin_mono p (ring_ball s))
      have h4 := h3.sub (hcl p (norm_pos_iff.1 (by rw [h1]; exact one_pos)))
      rw [h1, Real.log_one, mul_zero, sub_zero] at h4
      filter_upwards [h4.eventually (gt_mem_nhds hη)] with z hz using hz.le
    · have h4 := hcl p (norm_pos_iff.1 (by rw [h1]; exact h0s))
      rw [h1, div_mul_cancel₀ _ hl.ne] at h4
      filter_upwards [h4.eventually (lt_mem_nhds (show N - η < N by linarith)), self_mem_nhdsWithin] with z hz hz'
      linarith [hb z hz']

/-- **Linear vanishing at the circle**, with explicit constant. -/
theorem ring_log {s N : ℝ} (h0s : 0 < s) (hs1 : s < 1) (hN : 0 ≤ N) {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ring s)) (h0 : Zero g)
    (hb : ∀ z ∈ ring s, |g z| ≤ N) : ∀ z ∈ ring s, |g z| ≤ N / (s * -Real.log s) * (1 - ‖z‖) := by
  intro z hz
  have hl : 0 < -Real.log s := neg_pos.2 (Real.log_neg h0s hs1)
  have h1 := ring_log_le h0s hs1 hN hg h0 (fun z hz => (abs_le.1 (hb z hz)).2) z hz
  have h2 := ring_log_le h0s hs1 hN (g := fun z => -g z) (fun z hz => (hg z hz).neg) h0.neg
    (fun z hz => by linarith [(abs_le.1 (hb z hz)).1]) z hz
  have h3 : |g z| ≤ N * (Real.log ‖z‖ / Real.log s) := abs_le.2 ⟨by linarith, h1⟩
  refine h3.trans ?_
  have hz0 : 0 < ‖z‖ := h0s.trans hz.1
  have h4 : -Real.log ‖z‖ ≤ (1 - ‖z‖) / s := by
    have h5 := Real.log_le_sub_one_of_pos (inv_pos.2 hz0)
    rw [Real.log_inv] at h5
    refine h5.trans ?_
    rw [show ‖z‖⁻¹ - 1 = (1 - ‖z‖) / ‖z‖ by field_simp]
    exact div_le_div_of_nonneg_left (by linarith [hz.2]) h0s hz.1.le
  have e : N * (Real.log ‖z‖ / Real.log s) = N / -Real.log s * -Real.log ‖z‖ := by
    rw [div_neg, neg_mul_neg]; ring
  rw [e]
  calc N / -Real.log s * -Real.log ‖z‖ ≤ N / -Real.log s * ((1 - ‖z‖) / s) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

/-- **The function and its gradient at the circle**, with a constant which depends only on the radii. -/
theorem ring_linear {s t : ℝ} (h0s : 0 < s) (hst : s < t) (ht1 : t < 1) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (N : ℝ), 0 < N → ∀ g : ℂ → ℝ,
    HarmonicOnNhd g (ring s) → Zero g → (∀ z ∈ ring s, |g z| ≤ N) →
      ∀ z ∈ ring t, |g z| ≤ L * N * (1 - ‖z‖) ∧ ‖fderiv ℝ g z‖ ≤ L * N := by
  have hs1 : s < 1 := hst.trans ht1
  have hl : 0 < -Real.log s := neg_pos.2 (Real.log_neg h0s hs1)
  set k := (s * -Real.log s)⁻¹ with hk
  have hk0 : 0 < k := by positivity
  set c := min 1 ((t - s) / (1 - t)) with hc
  have hc0 : 0 < c := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c * (1 - t) ≤ t - s := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 ((t - s) / (1 - t))) (show 0 ≤ 1 - t by linarith)
    rwa [div_mul_cancel₀ _ (show (1 - t) ≠ 0 by linarith)] at this
  refine ⟨16 * k / c, by positivity, fun N hN g hg h0 hb z hz => ?_⟩
  have h1 := ring_log h0s hs1 hN.le hg h0 hb
  have e : N / (s * -Real.log s) = k * N := by rw [hk, div_eq_inv_mul]
  rw [e] at h1
  have hu : 0 < 1 - ‖z‖ := by linarith [hz.2]
  refine ⟨(h1 z (ring_mono hst.le hz)).trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN.le) hu.le
    rw [le_div_iff₀ hc0]; nlinarith
  · have hr : 0 < c * (1 - ‖z‖) := mul_pos hc0 hu
    have hbs : ball z (c * (1 - ‖z‖)) ⊆ ring s := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have h2 := abs_le.1 ((abs_norm_sub_norm_le y z).trans hy.le)
      have h3 := (norm_sub_norm_le y z).trans_lt hy
      have h4 := norm_sub_norm_le z y
      rw [norm_sub_rev] at h4
      have h5 : c * (1 - ‖z‖) ≤ c * (1 - t) := mul_le_mul_of_nonneg_left (by linarith [hz.1]) hc0.le
      have h6 := hz.1
      have h7 : c * (1 - ‖z‖) ≤ 1 - ‖z‖ := mul_le_of_le_one_left hu.le hc1
      exact ⟨by linarith, by linarith⟩
    have h2 := IGBlueprint.Lib.N11_1FinDec.grad_ball (u := g) hr (B := k * N * (2 * (1 - ‖z‖))) (by positivity)
      (fun y hy => hg y (hbs hy)) fun y hy => by
        refine (h1 y (hbs hy)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
        have h4 := (norm_sub_norm_le z y).trans_lt hy
        have h7 : c * (1 - ‖z‖) ≤ 1 - ‖z‖ := mul_le_of_le_one_left hu.le hc1
        linarith
    refine h2.trans (le_of_eq ?_)
    field_simp
    ring

end IGBlueprint.Lib.N80_3Fin.Cfd

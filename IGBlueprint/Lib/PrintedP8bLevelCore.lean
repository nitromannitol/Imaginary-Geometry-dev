import IGBlueprint.Lib.PrintedP8bChartDisc

/-!
# The levels of an angle on a side

Let `hf e + δ` be a continuous angle on a closed half disc. It has the values `C` and `E` on the half disc and no
value which differs from one of them by whole turns, and beyond the line it has none of these values at all.
`level_core`: the two levels differ by half a turn, and on the negative half line the angle lies within half a
turn behind the later one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.PrintedP8bLoopGap

open IGBlueprint
open IGBlueprint.Lib.N29_13Fin

variable {η : ℝ} {δ : ℂ → ℝ}

theorem level_near (e : Side) (hη : 0 < η) (hδ : ContinuousOn δ (ball 0 η \ {0})) {K : ℝ}
    (h1 : ∀ q ∈ ball (0 : ℂ) η, q ∈ Cl e → ∀ i : ℤ, hf e q + δ q = K + fullTurn * i → i = 0)
    (hK : ∃ q ∈ ball (0 : ℂ) η, q ∈ Cl e ∧ hf e q + δ q = K) {q : ℂ} (hq : q ∈ ball (0 : ℂ) η) (hqe : q ∈ Cl e) :
    |hf e q + δ q - K| < fullTurn := by
  obtain ⟨q', hq', hqe', h2⟩ := hK
  have hf' : ContinuousOn (fun q => hf e q + δ q) (Cl e ∩ ball 0 η) :=
    ((hf_cont e).mono inter_subset_left).add (hδ.mono fun q hq => ⟨hq.2, hq.1.2⟩)
  have hT := turn_pos
  have hS := half_disc e hη
  rw [abs_lt]
  constructor
  · by_contra h
    obtain ⟨z, hz, h3⟩ := hS.intermediate_value ⟨hqe, hq⟩ ⟨hqe', hq'⟩ hf'
      (show K - fullTurn ∈ Icc (hf e q + δ q) (hf e q' + δ q') from ⟨by linarith, by linarith⟩)
    have := h1 z hz.2 hz.1 (-1) (by push_cast; linarith [show hf e z + δ z = _ from h3])
    omega
  · by_contra h
    obtain ⟨z, hz, h3⟩ := hS.intermediate_value ⟨hqe', hq'⟩ ⟨hqe, hq⟩ hf'
      (show K + fullTurn ∈ Icc (hf e q' + δ q') (hf e q + δ q) from ⟨by linarith, by linarith⟩)
    have := h1 z hz.2 hz.1 1 (by push_cast; linarith [show hf e z + δ z = _ from h3])
    omega

/-- A point of the real line is a limit of points of the open half disc. -/
theorem half_closure (e : Side) {q : ℂ} (hq : q ∈ ball (0 : ℂ) η) (h : q.im = 0) :
    q ∈ closure (ball (0 : ℂ) η ∩ {z | 0 < e.sign * z.im}) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  rw [mem_ball_zero_iff] at hq
  have h1 := lt_min hε (sub_pos.2 hq)
  set κ := min ε (η - ‖q‖) / 2 with hκ
  have hκ0 : 0 < κ := half_pos h1
  have h2 : ‖((e.sign * κ : ℝ) : ℂ) * Complex.I‖ = κ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hκ0]
    cases e <;> simp [Side.sign]
  refine ⟨q + ((e.sign * κ : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff]
    have h3 := norm_add_le q (((e.sign * κ : ℝ) : ℂ) * Complex.I)
    linarith [min_le_right ε (η - ‖q‖)]
  · have h3 : (q + ((e.sign * κ : ℝ) : ℂ) * Complex.I).im = e.sign * κ := by simp [h]
    change 0 < e.sign * (q + ((e.sign * κ : ℝ) : ℂ) * Complex.I).im
    rw [h3, ← mul_assoc, sign_mul_self, one_mul]
    exact hκ0
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, h2]
    linarith [min_le_left ε (η - ‖q‖)]

theorem level_side (e : Side) (hη : 0 < η) (hδ : ContinuousOn δ (ball 0 η \ {0})) {K : ℝ}
    (h1 : ∀ q ∈ ball (0 : ℂ) η, q ∈ Cl e → |hf e q + δ q - K| < fullTurn)
    (h2 : ∀ q ∈ ball (0 : ℂ) η, 0 < e.sign * q.im → ∀ i : ℤ, hf e.opp q + δ q ≠ K + fullTurn * i)
    {q : ℂ} (hq : q ∈ ball (0 : ℂ) η) (h3 : q.im = 0) (h4 : q.re < 0) : 0 ≤ -e.sign * (hf e q + δ q - K) := by
  by_contra hno
  push Not at hno
  have hT : fullTurn = 2 * π := rfl
  have hs := sign_mul_self e
  let U : Set ℂ := ball (0 : ℂ) η ∩ {z | 0 < e.sign * z.im}
  let f : ℂ → ℝ := fun z => -e.sign * (hf e.opp z + δ z - K) + fullTurn
  have hl : IsLinearMap ℝ fun z : ℂ => e.sign * z.im :=
    ⟨fun x y => by change e.sign * (x + y).im = _; rw [Complex.add_im, mul_add],
      fun c x => by change e.sign * (c • x).im = c * (e.sign * x.im); rw [Complex.smul_im, smul_eq_mul, mul_left_comm]⟩
  have hU : IsPreconnected U := ((convex_ball 0 η).inter (convex_halfSpace_gt hl 0)).isPreconnected
  have hf' : ContinuousOn f (Cl e.opp ∩ ball 0 η) :=
    (continuousOn_const.mul ((((hf_cont e.opp).mono inter_subset_left).add
      (hδ.mono fun z hz => ⟨hz.2, hz.1.2⟩)).sub continuousOn_const)).add continuousOn_const
  have hUs : U ⊆ Cl e.opp ∩ ball 0 η := fun z hz => by
    have h5 : 0 < e.sign * z.im := hz.2
    refine ⟨⟨by rw [sign_opp, neg_neg]; exact h5.le, fun h => ?_⟩, hz.1⟩
    rw [h, Complex.zero_im, mul_zero] at h5
    exact lt_irrefl _ h5
  have hre : ∀ z : ℂ, z ∈ ball (0 : ℂ) η → z.im = 0 → z ≠ 0 → (𝓝[U] z).NeBot ∧ Tendsto f (𝓝[U] z) (𝓝 (f z)) :=
    fun z hz h5 h6 => ⟨mem_closure_iff_nhdsWithin_neBot.1 (half_closure e hz h5),
      (hf' z ⟨⟨by rw [h5, mul_zero], h6⟩, hz⟩).tendsto.mono_left (nhdsWithin_mono z hUs)⟩
  -- a point near `q`
  have hq0 : q ≠ 0 := fun h => by rw [h, Complex.zero_re] at h4; exact lt_irrefl _ h4
  have f1 : f q < 0 := by
    have e1 : f q = -e.sign * (hf e q + δ q - K) := by
      change -e.sign * (hf e.opp q + δ q - K) + fullTurn = _
      rw [hf_neg _ h3 h4, hf_neg _ h3 h4, sign_opp, hT]
      linear_combination (-2 * π) * hs
    rw [e1]; exact hno
  obtain ⟨n1, t1⟩ := hre q hq h3 hq0
  obtain ⟨z₁, h5, h6⟩ := ((t1.eventually (gt_mem_nhds f1)).and self_mem_nhdsWithin).exists
  -- a point near the positive half line
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ((η / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have a1 : a ∈ ball (0 : ℂ) η := by
    rw [ha, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη)]; linarith
  have a2 : a.im = 0 := by rw [ha, Complex.ofReal_im]
  have a3 : 0 < a.re := by rw [ha, Complex.ofReal_re]; exact half_pos hη
  have a4 : a ≠ 0 := fun h => by rw [h, Complex.zero_re] at a3; exact lt_irrefl _ a3
  have f2 : 0 < f a := by
    have e1 := h1 a a1 ⟨by rw [a2, mul_zero], a4⟩
    rw [hf_pos _ a2 a3, abs_lt] at e1
    change 0 < -e.sign * (hf e.opp a + δ a - K) + fullTurn
    rw [hf_pos _ a2 a3]
    cases e <;> simp only [Side.sign] <;> linarith [e1.1, e1.2]
  obtain ⟨n2, t2⟩ := hre a a1 a2 a4
  obtain ⟨z₂, h7, h8⟩ := ((t2.eventually (lt_mem_nhds f2)).and self_mem_nhdsWithin).exists
  obtain ⟨z, hz, h9⟩ := hU.intermediate_value h6 h8 (hf'.mono hUs)
    (show (0 : ℝ) ∈ Icc (f z₁) (f z₂) from ⟨h5.le, h7.le⟩)
  have h9 : -e.sign * (hf e.opp z + δ z - K) + fullTurn = 0 := h9
  cases e with
  | left => exact h2 z hz.1 hz.2 (-1) (by simp only [Side.sign] at h9; push_cast; linarith)
  | right => exact h2 z hz.1 hz.2 1 (by simp only [Side.sign] at h9; push_cast; linarith)

/-- **The levels of an angle on a side.** The two levels `C` and `E` differ by half a turn, and on the negative
half line the angle lies within half a turn behind the later one. -/
theorem level_core (e : Side) (hη : 0 < η) (hδ : ContinuousOn δ (ball 0 η \ {0})) {C E : ℝ}
    (hCE : ∃ i : ℤ, E - C = fullTurn * i + π)
    (c1 : ∀ q ∈ ball (0 : ℂ) η, q ∈ Cl e → ∀ i : ℤ, hf e q + δ q = C + fullTurn * i → i = 0)
    (e1 : ∀ q ∈ ball (0 : ℂ) η, q ∈ Cl e → ∀ i : ℤ, hf e q + δ q = E + fullTurn * i → i = 0)
    (c2 : ∀ q ∈ ball (0 : ℂ) η, 0 < e.sign * q.im → ∀ i : ℤ, hf e.opp q + δ q ≠ C + fullTurn * i)
    (e2 : ∀ q ∈ ball (0 : ℂ) η, 0 < e.sign * q.im → ∀ i : ℤ, hf e.opp q + δ q ≠ E + fullTurn * i)
    (hC : ∃ q ∈ ball (0 : ℂ) η, q ∈ Cl e ∧ hf e q + δ q = C) (hE : ∃ q ∈ ball (0 : ℂ) η, q ∈ Cl e ∧ hf e q + δ q = E) :
    (E = C - e.sign * π ∧ ∀ q ∈ ball (0 : ℂ) η, q.im = 0 → q.re < 0 →
        0 ≤ -e.sign * (hf e q + δ q - E) ∧ -e.sign * (hf e q + δ q - E) ≤ π) ∨
      (C = E - e.sign * π ∧ ∀ q ∈ ball (0 : ℂ) η, q.im = 0 → q.re < 0 →
        0 ≤ -e.sign * (hf e q + δ q - C) ∧ -e.sign * (hf e q + δ q - C) ≤ π) := by
  have hT : fullTurn = 2 * π := rfl
  have hp := Real.pi_pos
  have nC := fun q hq hqe => level_near (q := q) e hη hδ c1 hC hq hqe
  have nE := fun q hq hqe => level_near (q := q) e hη hδ e1 hE hq hqe
  have sC := fun q hq h3 h4 => level_side (q := q) e hη hδ nC c2 hq h3 h4
  have sE := fun q hq h3 h4 => level_side (q := q) e hη hδ nE e2 hq h3 h4
  have hneg : ∀ q : ℂ, q.im = 0 → q.re < 0 → q ∈ Cl e := fun q h3 h4 =>
    ⟨by rw [h3, mul_zero], fun h => by rw [h, Complex.zero_re] at h4; exact lt_irrefl _ h4⟩
  have hd : E = C + π ∨ E = C - π := by
    obtain ⟨i, hi⟩ := hCE
    obtain ⟨q, q1, q2, q3⟩ := hE
    have h5 := nC q q1 q2
    rw [q3, hi, hT, abs_lt] at h5
    have h6 : (-2 : ℝ) < i := by nlinarith
    have h7 : (i : ℝ) < 1 := by nlinarith
    have h6 : -2 < i := by exact_mod_cast h6
    have h7 : i < 1 := by exact_mod_cast h7
    obtain rfl | rfl : i = 0 ∨ i = -1 := by omega
    · left; push_cast at hi; linarith
    · right; rw [hT] at hi; push_cast at hi; linarith
  have up : ∀ K K' : ℝ, K = K' - e.sign * π → (∀ q ∈ ball (0 : ℂ) η, q ∈ Cl e → |hf e q + δ q - K'| < fullTurn) →
      ∀ q ∈ ball (0 : ℂ) η, q.im = 0 → q.re < 0 → -e.sign * (hf e q + δ q - K) ≤ π := by
    intro K K' hK hn q hq h3 h4
    have h5 := abs_lt.1 (hn q hq (hneg q h3 h4))
    rw [hK]
    cases e <;> simp only [Side.sign] <;> linarith [h5.1, h5.2]
  have hd' : E = C - e.sign * π ∨ C = E - e.sign * π := by
    cases e <;> simp only [Side.sign] <;> rcases hd with h | h
    · left; linarith
    · right; linarith
    · right; linarith
    · left; linarith
  rcases hd' with h | h
  · exact Or.inl ⟨h, fun q hq h3 h4 => ⟨sE q hq h3 h4, up E C h nC q hq h3 h4⟩⟩
  · exact Or.inr ⟨h, fun q hq h3 h4 => ⟨sC q hq h3 h4, up C E h nE q hq h3 h4⟩⟩

end IGBlueprint.Lib.PrintedP8bLoopGap

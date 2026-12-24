import IGBlueprint.Lib.N79_1FedMrgTrn

/-!
# Node 78.1, `LandStep`: the last secants of a boundary line at a real point

`turn_at`: a simple curve of the closed half-plane from `0` to the real point `x ≠ 0`, with the lift of its secants which is read from the start. The secant from a
time in the open half-plane to the end has its lifted argument in `(-π,0)` when `x > 0` and in `(π,2π)` when `x < 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mld

open IGBlueprint IGBlueprint.Lib

theorem argOf_im {a : ℝ} {z : ℂ} (h : ArgOf a z) : z.im = ‖z‖ * Real.sin a := by
  have h1 := congrArg Complex.im h.2
  rwa [Complex.im_ofReal_mul, cis, Complex.exp_ofReal_mul_I_im] at h1

/-- A continuous angle with nonpositive sine stays in `[-π,0]`. -/
theorem angle_stays {g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hc : ContinuousOn g (Icc 0 r)) (hs : ∀ s ∈ Icc 0 r, Real.sin (g s) ≤ 0)
    (h0 : g 0 ∈ Icc (-π) 0) : g r ∈ Icc (-π) 0 := by
  have hp := Real.pi_pos
  constructor
  · by_contra! hn
    have h1 : max (g r) (-π - π / 2) ∈ Icc (g r) (g 0) := ⟨le_max_left _ _, max_le (hn.le.trans h0.1) (by linarith [h0.1])⟩
    obtain ⟨s, hs1, hs2⟩ := intermediate_value_Icc' hr hc h1
    have h2 := hs s hs1
    rw [hs2] at h2
    have h3 : max (g r) (-π - π / 2) < -π := max_lt hn (by linarith)
    have h4 : -π - π / 2 ≤ max (g r) (-π - π / 2) := le_max_right _ _
    have h5 := Real.sin_neg_of_neg_of_neg_pi_lt (x := max (g r) (-π - π / 2) + π) (by linarith) (by linarith)
    rw [Real.sin_add_pi] at h5; linarith
  · by_contra! hn
    have h1 : min (g r) (π / 2) ∈ Icc (g 0) (g r) := ⟨le_min (h0.2.trans hn.le) (by linarith [h0.2]), min_le_left _ _⟩
    obtain ⟨s, hs1, hs2⟩ := intermediate_value_Icc hr hc h1
    have h2 := hs s hs1
    rw [hs2] at h2
    have h3 : 0 < min (g r) (π / 2) := lt_min hn (by linarith)
    exact absurd (Real.sin_pos_of_pos_of_lt_pi h3 ((min_le_right _ _).trans_lt (by linarith))) (not_lt.2 h2)

/-- **The last secants.** -/
theorem turn_at {v : ℝ → ℂ} {S : ℝ → ℝ → ℝ} {I : Set ℝ} {t x : ℝ} (hS : liftedSecants I v S) (hI : Icc 0 t ⊆ I) (ht : 0 < t) (hvt : v t = x)
    (h0 : S 0 t = (x : ℂ).arg) (hx : x ≠ 0) (hup : ∀ s ∈ Icc 0 t, 0 ≤ (v s).im) :
    ∃ e : Side, 0 < -e.sign * x ∧ ∀ r ∈ Ico 0 t, 0 < (v r).im → S r t ∈ e.select (Ioo (-π) 0) (Ioo π (2 * π)) := by
  have hp := Real.pi_pos
  have harg : ∀ r ∈ Ico 0 t, ArgOf (S r t) (v t - v r) := fun r hr =>
    hS.2 (r, t) ⟨hI ⟨hr.1, hr.2.le⟩, hI ⟨ht.le, le_rfl⟩, hr.2⟩
  have hsin : ∀ r ∈ Ico 0 t, ‖v t - v r‖ * Real.sin (S r t) = -(v r).im := fun r hr => by
    rw [← argOf_im (harg r hr), hvt, Complex.sub_im, Complex.ofReal_im, zero_sub]
  have hpos : ∀ r ∈ Ico 0 t, 0 < ‖v t - v r‖ := fun r hr => norm_pos_iff.2 (harg r hr).1
  have hle : ∀ r ∈ Ico 0 t, Real.sin (S r t) ≤ 0 := fun r hr => by
    by_contra! hn
    have h1 := mul_pos (hpos r hr) hn
    rw [hsin r hr] at h1; linarith [hup r ⟨hr.1, hr.2.le⟩]
  have hlt : ∀ r ∈ Ico 0 t, 0 < (v r).im → Real.sin (S r t) ≠ 0 := fun r hr h h1 => by
    have := hsin r hr
    rw [h1, mul_zero] at this; linarith
  have hc : ∀ r ∈ Ico 0 t, ContinuousOn (fun s => S s t) (Icc 0 r) := fun r hr =>
    hS.1.comp (f := fun s : ℝ => (s, t)) (by fun_prop) fun s hs => ⟨hI ⟨hs.1, hs.2.trans hr.2.le⟩, hI ⟨ht.le, le_rfl⟩, hs.2.trans_lt hr.2⟩
  rcases lt_or_gt_of_ne hx with hx | hx
  · refine ⟨.right, by simpa [Side.sign] using hx, fun r hr him => ?_⟩
    have h1 : S 0 t = π := by rw [h0, Complex.arg_ofReal_of_neg hx]
    have h2 := angle_stays hr.1 (g := fun s => S s t - 2 * π) ((hc r hr).sub continuousOn_const)
      (fun s hs => by rw [Real.sin_sub_two_pi]; exact hle s ⟨hs.1, hs.2.trans_lt hr.2⟩) (by simp only [h1]; constructor <;> linarith)
    have h3 := hlt r hr him
    show S r t ∈ Ioo π (2 * π)
    refine ⟨lt_of_le_of_ne (by linarith [h2.1]) fun h => h3 (by rw [← h, Real.sin_pi]), lt_of_le_of_ne (by linarith [h2.2]) fun h => h3 (by rw [h, Real.sin_two_pi])⟩
  · refine ⟨.left, by simpa [Side.sign] using hx, fun r hr him => ?_⟩
    have h1 : S 0 t = 0 := by rw [h0, Complex.arg_ofReal_of_nonneg hx.le]
    have h2 := angle_stays hr.1 (hc r hr) (fun s hs => hle s ⟨hs.1, hs.2.trans_lt hr.2⟩) (by simp only [h1]; constructor <;> linarith)
    have h3 := hlt r hr him
    show S r t ∈ Ioo (-π) 0
    exact ⟨lt_of_le_of_ne h2.1 fun h => h3 (by rw [← h, Real.sin_neg, Real.sin_pi, neg_zero]), lt_of_le_of_ne h2.2 fun h => h3 (by rw [h, Real.sin_zero])⟩

end IGBlueprint.Lib.N78_Mld

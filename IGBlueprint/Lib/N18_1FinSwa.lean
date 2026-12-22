import IGBlueprint.Lib.N18_1FinStepB
import InteractingSLE.Foundations.OrientationWinding

/-!
# Node 18.1: the step `SwallowAll`

A trace which covers the real line and tends to infinity swallows every point off it: `swallowAll : SwallowAll`.
Late on, the trace joins two far real points `n` and `-n` outside the ball of radius `|z|`. Closed up by the segment
from `-n` to `n` it winds once about `z` (`arch_sep`, with explicit logarithms), so `z` is not in an unbounded
component of the half-plane off the trace.
-/

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N18_1Fin

open QuantumZipper (H)
open InteractingSLE.Orientation (windNum_spec windNum_eq_zero_of_isPreconnected exists_lift sub_eq_of_exp_eq)

/-- An arch `a` in the closed upper half-plane, closed up by the segment from `-n` to `n`. -/
def archLoop (a : ℝ → ℂ) (n : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1/2 then a (2 * t) else (((4 * t - 3) * n : ℝ) : ℂ)

/-- The logarithm on the closed upper half-plane. -/
def logUp (w : ℂ) : ℂ := log (-I * w) + π / 2 * I

theorem exp_logUp {w : ℂ} (hw : w ≠ 0) : exp (logUp w) = w := by
  have h : exp ((π : ℂ) / 2 * I) = I := by
    rw [exp_mul_I, cos_pi_div_two, sin_pi_div_two]; simp
  rw [logUp, exp_add, exp_log (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw), h]
  linear_combination -w * I_mul_I

/-- The logarithm on the open lower half-plane, continued from the left. -/
def logLow (w : ℂ) : ℂ := log (I * w) + 3 * π / 2 * I

theorem exp_logLow {w : ℂ} (hw : w ≠ 0) : exp (logLow w) = w := by
  have h : exp (3 * (π : ℂ) / 2 * I) = -I := by
    have e : 3 * (π : ℂ) / 2 * I = π * I + π / 2 * I := by ring
    rw [e, exp_add, exp_pi_mul_I, exp_mul_I, cos_pi_div_two, sin_pi_div_two]; simp
  rw [logLow, exp_add, exp_log (mul_ne_zero I_ne_zero hw), h]
  linear_combination -w * I_mul_I

theorem slit_up {w : ℂ} (h : 0 ≤ w.im) (h0 : w ≠ 0) : -I * w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have e1 : (-I * w).re = w.im := by simp
  have e2 : (-I * w).im = -w.re := by simp
  rw [e1, e2]
  rcases h.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr fun h2 => h0 (Complex.ext (by simpa using h2) h1.symm)

theorem slit_low {w : ℂ} (h : w.im < 0) : I * w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  simpa using h

theorem slit_one {u : ℂ} (h : ‖u‖ < 1) : 1 - u ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  have := (abs_le.1 (abs_re_le_norm u)).2
  simp only [sub_re, one_re]
  linarith

theorem cont_archLoop {a : ℝ → ℂ} {n : ℝ} (ha : ContinuousOn a (Icc 0 1)) (h1 : a 1 = ((-n : ℝ) : ℂ)) :
    ContinuousOn (archLoop a n) (Icc 0 1) := by
  have e : Icc (0 : ℝ) 1 = Icc 0 (1/2) ∪ Icc (1/2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [e]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine (ha.comp (f := fun t : ℝ => 2 * t) (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
      fun t ht => ?_
    exact ite_eq_left ht.2
  · refine Continuous.continuousOn (f := fun t : ℝ => (((4 * t - 3) * n : ℝ) : ℂ)) (by fun_prop) |>.congr
      fun t ht => ?_
    rcases ht.1.eq_or_lt with h | h
    · subst h
      rw [archLoop, ite_eq_left le_rfl, show (2 : ℝ) * (1/2) = 1 by norm_num, h1]
      norm_num
    · exact ite_eq_right (not_le.2 h)

/-- **Planar separation.** An arch outside the ball of radius `|z|` from the right to the left real axis separates `z`
from infinity in the half-plane. -/
theorem arch_sep {a : ℝ → ℂ} {n : ℝ} {z : ℂ} {S : Set ℂ} (hn : 0 < n) (ha : ContinuousOn a (Icc 0 1))
    (h0 : a 0 = (n : ℂ)) (h1 : a 1 = ((-n : ℝ) : ℂ)) (hup : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (a t).im)
    (hfar : ∀ t ∈ Icc (0 : ℝ) 1, ‖z‖ < ‖a t‖) (hS : IsPreconnected S) (hSu : ¬ Bornology.IsBounded S)
    (hSH : S ⊆ H) (hSa : Disjoint S (a '' Icc 0 1)) (hz : z ∈ S) : False := by
  have hzi : 0 < z.im := hSH hz
  have hc := cont_archLoop ha h1
  have hl0 : archLoop a n 0 = n := by rw [archLoop, ite_eq_left (by norm_num), mul_zero, h0]
  have hl1 : archLoop a n 1 = n := by rw [archLoop, ite_eq_right (by norm_num)]; norm_num
  have hlh : archLoop a n (1/2) = ((-n : ℝ) : ℂ) := by
    rw [archLoop, ite_eq_left le_rfl, show (2 : ℝ) * (1/2) = 1 by norm_num, h1]
  have hd : Disjoint S (archLoop a n '' Icc 0 1) := by
    refine Set.disjoint_left.2 ?_
    rintro _ hv ⟨t, ht, rfl⟩
    by_cases h : t ≤ 1/2
    · rw [archLoop, ite_eq_left h] at hv
      exact Set.disjoint_left.1 hSa hv ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · rw [archLoop, ite_eq_right h] at hv
      have h2 : 0 < ((((4 * t - 3) * n : ℝ) : ℂ)).im := hSH hv
      rw [ofReal_im] at h2
      exact lt_irrefl _ h2
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, archLoop a n t ≠ z := fun t ht h =>
    Set.disjoint_left.1 hd hz ⟨t, ht, h⟩
  have hw := windNum_eq_zero_of_isPreconnected hc (hl0.trans hl1.symm) hS hSu hd hz
  obtain ⟨L, hL, hLe⟩ := exists_lift hc hne
  have hsum := windNum_spec hc hne (hl0.trans hl1.symm) hL hLe
  rw [hw, Int.cast_zero, zero_mul] at hsum
  -- the arch
  have i1 := sub_eq_of_exp_eq (γ := archLoop a n) (F := L) (φ := fun w => w - z)
    (ℓ := fun w => logUp w + log (1 - z / w)) (A := {w | 0 ≤ w.im ∧ ‖z‖ < ‖w‖}) (s₀ := 0) (s₁ := 1/2) (by norm_num)
    (hc.mono (Icc_subset_Icc_right (by norm_num))) (hL.mono (Icc_subset_Icc_right (by norm_num)))
    (by
      intro w hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((norm_nonneg z).trans_lt hw.2)
      have hu : ‖z / w‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hw0)]; exact hw.2
      refine ContinuousAt.continuousWithinAt (ContinuousAt.add (ContinuousAt.add ?_ continuousAt_const) ?_)
      · exact ContinuousAt.clog (by fun_prop) (slit_up hw.1 hw0)
      · exact ContinuousAt.clog (continuousAt_const.sub (continuousAt_const.div continuousAt_id hw0)) (slit_one hu))
    (by
      intro t ht
      have h2 : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [archLoop, ite_eq_left ht.2]
      exact ⟨hup _ h2, hfar _ h2⟩)
    (fun t ht => hLe t ⟨ht.1, ht.2.trans (by norm_num)⟩)
    (by
      intro w hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((norm_nonneg z).trans_lt hw.2)
      have hu : ‖z / w‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hw0)]; exact hw.2
      rw [exp_add, exp_logUp hw0, exp_log (slitPlane_ne_zero (slit_one hu))]
      field_simp)
  -- the segment
  have i2 := sub_eq_of_exp_eq (γ := archLoop a n) (F := L) (φ := fun w => w - z)
    (ℓ := fun w => logLow (w - z)) (A := {w | w.im = 0}) (s₀ := 1/2) (s₁ := 1) (by norm_num)
    (hc.mono (Icc_subset_Icc_left (by norm_num))) (hL.mono (Icc_subset_Icc_left (by norm_num)))
    (by
      intro w hw
      have hw1 : (w - z).im < 0 := by rw [sub_im, show w.im = 0 from hw]; linarith
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.add (ContinuousAt.clog (by fun_prop) (slit_low hw1)) continuousAt_const))
    (by
      intro t ht
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, hlh]; exact ofReal_im _
      · rw [archLoop, ite_eq_right (not_le.2 h)]; exact ofReal_im _)
    (fun t ht => hLe t ⟨le_trans (by norm_num) ht.1, ht.2⟩)
    (by
      intro w hw
      have hw1 : (w - z).im < 0 := by rw [sub_im, show w.im = 0 from hw]; linarith
      exact exp_logLow fun h => by rw [h] at hw1; exact lt_irrefl _ hw1)
  have hzn : ‖z‖ < n := by
    have h := hfar 0 ⟨le_rfl, zero_le_one⟩
    rwa [h0, norm_real, Real.norm_of_nonneg hn.le] at h
  have hre := abs_le.1 (abs_re_le_norm z)
  rw [hl0, hlh] at i1
  rw [hl1, hlh] at i2
  have key := congrArg Complex.im (show (logUp ((-n : ℝ) : ℂ) + log (1 - z / ((-n : ℝ) : ℂ)) - (logUp n + log (1 - z / n)))
    + (logLow ((n : ℂ) - z) - logLow (((-n : ℝ) : ℂ) - z)) = 0 by
      rw [← i1, ← i2]; linear_combination hsum)
  have a1 : (log (-I * ((-n : ℝ) : ℂ))).im = π / 2 := by
    rw [show -I * ((-n : ℝ) : ℂ) = (n : ℂ) * I by push_cast; ring, log_im, arg_real_mul _ hn, arg_I]
  have a2 : (log (-I * (n : ℂ))).im = -(π / 2) := by
    rw [show -I * (n : ℂ) = (n : ℂ) * -I by ring, log_im, arg_real_mul _ hn, arg_neg_I]
  have a3 : 0 ≤ (log (1 - z / ((-n : ℝ) : ℂ))).im := by
    rw [log_im, arg_nonneg_iff, show 1 - z / ((-n : ℝ) : ℂ) = 1 + z / (n : ℂ) by push_cast; rw [div_neg]; ring,
      add_im, div_ofReal_im, one_im]
    positivity
  have a4 : (log (1 - z / (n : ℂ))).im ≤ 0 := by
    rw [log_im]
    refine (arg_neg_iff.2 ?_).le
    rw [sub_im, div_ofReal_im, one_im]
    have : 0 < z.im / n := by positivity
    linarith
  have a5 : 0 ≤ (log (I * ((n : ℂ) - z))).im := by
    rw [log_im, arg_nonneg_iff]
    simp
    linarith [hre.2]
  have a6 : (log (I * (((-n : ℝ) : ℂ) - z))).im ≤ 0 := by
    rw [log_im]
    refine (arg_neg_iff.2 ?_).le
    simp
    linarith [hre.1]
  simp only [logUp, logLow, add_im, sub_im, zero_im, a1, a2] at key
  linarith [Real.pi_pos]

/-- **A trace which covers the real line and tends to infinity swallows every point off it.** -/
theorem swallowAll : SwallowAll := by
  intro W η hW hW0 hη hup hcov hinf z hz hoff
  obtain ⟨-, hcont, hhull⟩ := hη
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop ‖z‖)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image_of_continuousOn
    (hcont.mono Icc_subset_Ici_self)).isBounded.exists_norm_le
  set n : ℝ := max M 0 + 1 with hndef
  have hn : 0 < n := by have := le_max_right M 0; linarith
  have hMn : M < n := by have := le_max_left M 0; linarith
  obtain ⟨s, hs0, hs⟩ := hcov n
  obtain ⟨u, hu0, hu⟩ := hcov (-n)
  have late : ∀ r, 0 ≤ r → ‖η r‖ = n → T < r := fun r hr h => by
    by_contra hc
    have := hM _ ⟨r, ⟨hr, not_lt.1 hc⟩, rfl⟩
    linarith
  have hsT := late s hs0 (by rw [hs, norm_real, Real.norm_of_nonneg hn.le])
  have huT := late u hu0 (by rw [hu, norm_real, norm_neg, Real.norm_of_nonneg hn.le])
  refine ⟨max s u, hs0.trans (le_max_left _ _), ?_⟩
  by_contra hout
  rw [hhull _ (hs0.trans (le_max_left _ _))] at hout
  have hK : IsClosed (η '' Icc 0 (max s u)) :=
    (isCompact_Icc.image_of_continuousOn (hcont.mono Icc_subset_Ici_self)).isClosed
  have hzK : z ∉ η '' Icc 0 (max s u) := fun h => hoff (image_mono Icc_subset_Ici_self h)
  have hb : ¬ Bornology.IsBounded (connectedComponentIn (H \ η '' Icc 0 (max s u)) z) := fun h =>
    hout ⟨hz, Or.inr (by rwa [hK.closure_eq])⟩
  -- the times between the two visits
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, min s u ≤ s + t * (u - s) ∧ s + t * (u - s) ≤ max s u := fun t ht => by
    rcases le_total s u with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor <;> nlinarith [ht.1, ht.2]
    · rw [min_eq_right h, max_eq_left h]
      constructor <;> nlinarith [ht.1, ht.2]
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ s + t * (u - s) := fun t ht => (le_min hs0 hu0).trans (hmem t ht).1
  refine arch_sep (a := fun t => η (s + t * (u - s))) hn (hcont.comp (by fun_prop) hpos) (by simp [hs]) (by simp [hu])
    (fun t ht => hup _ (hpos t ht)) (fun t ht => hT _ ((le_min hsT.le huT.le).trans (hmem t ht).1))
    isPreconnected_connectedComponentIn hb ((connectedComponentIn_subset _ _).trans sdiff_subset) ?_
    (mem_connectedComponentIn ⟨hz, hzK⟩)
  refine Set.disjoint_left.2 ?_
  rintro _ hv ⟨t, ht, rfl⟩
  exact (connectedComponentIn_subset _ _ hv).2 ⟨_, ⟨hpos t ht, (hmem t ht).2⟩, rfl⟩

end IGBlueprint.Lib.N18_1Fin

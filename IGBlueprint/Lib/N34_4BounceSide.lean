import Mathlib

/-!
# Node 34.4, pieces for B3 at a wall

`upper_once`: an arc from 0 to the outside in the closed upper half plane cannot leave a
point of the upper half plane joined to the negative and to the positive half line (the loop would wind once).

`ride_beyond`: two paths which ride one curve, with pasts matched up to the start of the rides, agree beyond `s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function Complex
open scoped Real

namespace IGBlueprint.Lib.N34_4

theorem log_upper : ContinuousOn Complex.log {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  rintro z ⟨hi, hz⟩
  by_cases h : z ∈ slitPlane
  · exact (continuousAt_clog h).continuousWithinAt
  rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at h
  have hre : z.re < 0 := lt_of_le_of_ne h.1 fun e => hz (Complex.ext e h.2)
  exact (continuousWithinAt_log_of_re_neg_of_im_zero hre h.2).mono fun w hw => hw.1

/-- Two continuous lifts of one path have the same total change. -/
theorem lift_total {L M : ℝ → ℂ} (Lc : ContinuousOn L (Icc 0 1)) (Mc : ContinuousOn M (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = Complex.exp (M t)) : L 1 - L 0 = M 1 - M 0 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, L t - M t = n * (2 * π * I) := fun t ht => by
    refine Complex.exp_eq_one_iff.1 ?_
    rw [Complex.exp_sub, h t ht, div_self (Complex.exp_ne_zero _)]
  set f : ℝ → ℝ := fun t => (L t - M t).im / (2 * π) with hf
  have fc : ContinuousOn f (Icc 0 1) := (Complex.continuous_im.comp_continuousOn (Lc.sub Mc)).div_const _
  have fint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, f t = n ∧ L t - M t = n * (2 * π * I) := fun t ht => by
    obtain ⟨n, hn⟩ := hn t ht
    refine ⟨n, ?_, hn⟩
    simp only [hf, hn]
    simp
  have key : f 0 = f 1 := by
    by_contra hne
    have pc : IsPreconnected (f '' Icc 0 1) := isPreconnected_Icc.image f fc
    obtain ⟨n, hn0, -⟩ := fint 0 h01
    obtain ⟨m, hm1, -⟩ := fint 1 h11
    have hnm : n ≠ m := fun e => hne (by rw [hn0, hm1, e])
    have half : ∀ a : ℤ, (a : ℝ) + 1 / 2 ∈ f '' Icc 0 1 → False := by
      rintro a ⟨t, ht, e⟩
      obtain ⟨b, hb, -⟩ := fint t ht
      rw [hb] at e
      have h2 : (2 * b : ℤ) = 2 * a + 1 := by
        have : (2 * (b : ℝ)) = 2 * a + 1 := by rw [e]; ring
        exact_mod_cast this
      omega
    rcases lt_or_gt_of_ne hnm with hl | hl
    · refine half n (pc.Icc_subset (mem_image_of_mem f h01) (mem_image_of_mem f h11) ⟨?_, ?_⟩)
      · rw [hn0]; linarith
      · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hl
        rw [hm1]; linarith
    · refine half m (pc.Icc_subset (mem_image_of_mem f h11) (mem_image_of_mem f h01) ⟨?_, ?_⟩)
      · rw [hm1]; linarith
      · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt hl
        rw [hn0]; linarith
  obtain ⟨n, hn0, e0⟩ := fint 0 h01
  obtain ⟨m, hm1, e1⟩ := fint 1 h11
  have : n = m := by exact_mod_cast hn0.symm.trans (key.trans hm1)
  rw [this] at e0
  linear_combination e1 - e0

/-- A loop has a lift with total change `2πi`. -/
def Turns (γ : ℝ → ℂ) : Prop :=
  ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t) ∧ L 1 - L 0 = 2 * π * I

/-- A small multiplicative change of a loop keeps the turning. -/
theorem Turns.mul {γ g : ℝ → ℂ} (h : Turns γ) (gc : ContinuousOn g (Icc 0 1)) (gb : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ < 1)
    (g01 : g 0 = g 1) : Turns fun t => γ t * (1 + g t) := by
  obtain ⟨L, Lc, Le, Lt⟩ := h
  have re : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 + g t).re := fun t ht => by
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (g t))).1
    have h2 := gb t ht
    rw [Complex.add_re, Complex.one_re]
    linarith
  have ne : ∀ t ∈ Icc (0 : ℝ) 1, 1 + g t ≠ 0 := fun t ht e => by
    have := re t ht
    rw [e] at this
    simp at this
  have lc : ContinuousOn (fun t => Complex.log (1 + g t)) (Icc 0 1) :=
    (continuousOn_const.add gc).clog fun t ht => mem_slitPlane_iff.2 (Or.inl (re t ht))
  refine ⟨fun t => L t + Complex.log (1 + g t), Lc.add lc, fun t ht => ?_, ?_⟩
  · rw [Complex.exp_add, Le t ht, Complex.exp_log (ne t ht)]
  · simp only [g01]
    linear_combination Lt

/-- **One side only.** See the head of the file. -/
theorem upper_once {R : ℝ} {α : ℝ → ℂ} (αc : ContinuousOn α (Icc 0 1)) (α0 : α 0 = 0) (α1 : R ≤ ‖α 1‖)
    (αu : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (α x).im)
    {P Q : ℝ → ℂ} (Pc : ContinuousOn P (Icc 0 1)) (Qc : ContinuousOn Q (Icc 0 1)) (h0 : P 0 = Q 0)
    (Pu : ∀ v ∈ Ico (0 : ℝ) 1, 0 < (P v).im) (Qu : ∀ v ∈ Ico (0 : ℝ) 1, 0 < (Q v).im)
    (P1 : (P 1).im = 0 ∧ (P 1).re < 0) (Q1 : (Q 1).im = 0 ∧ 0 < (Q 1).re)
    (PR : ∀ v ∈ Icc (0 : ℝ) 1, ‖P v‖ < R) (QR : ∀ v ∈ Icc (0 : ℝ) 1, ‖Q v‖ < R)
    (Pα : ∀ v ∈ Icc (0 : ℝ) 1, P v ∉ α '' Icc 0 1) (Qα : ∀ v ∈ Icc (0 : ℝ) 1, Q v ∉ α '' Icc 0 1) : False := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have R0 : 0 < R := (norm_nonneg _).trans_lt (PR 0 h01)
  set g := P 1 with hg
  set h := Q 1 with hh
  set m : ℂ := -(R / 2 : ℝ) * I with hm
  have mre : m.re = 0 := by simp [hm]
  have mim : m.im = -(R / 2) := by simp [hm]
  have mR : ‖m‖ < R := by
    rw [hm, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  -- the two segments below the line
  set A : ℝ → ℂ := fun t => ((1 - (4 * t - 1) : ℝ) : ℂ) * g + ((4 * t - 1 : ℝ) : ℂ) * m with hA
  set B : ℝ → ℂ := fun t => ((1 - (4 * t - 2) : ℝ) : ℂ) * m + ((4 * t - 2 : ℝ) : ℂ) * h with hB
  have Aim : ∀ t, (A t).im = -(R / 2) * (4 * t - 1) := fun t => by
    simp only [hA, Complex.add_im, Complex.im_ofReal_mul, P1.1, mim]
    ring
  have Bim : ∀ t, (B t).im = -(R / 2) * (1 - (4 * t - 2)) := fun t => by
    simp only [hB, Complex.add_im, Complex.im_ofReal_mul, Q1.1, mim]
    ring
  have segR : ∀ (u v : ℂ) (l : ℝ), ‖u‖ < R → ‖v‖ < R → l ∈ Icc (0 : ℝ) 1 →
      ‖((1 - l : ℝ) : ℂ) * u + (l : ℂ) * v‖ < R := fun u v l hu hv hl => by
    have h := (convex_ball (0 : ℂ) R) (mem_ball_zero_iff.2 hu) (mem_ball_zero_iff.2 hv)
      (show 0 ≤ 1 - l by linarith [hl.2]) hl.1 (by ring)
    rwa [mem_ball_zero_iff, Complex.real_smul, Complex.real_smul] at h
  set γ : ℝ → ℂ := fun t => if t ≤ 1 / 4 then P (4 * t) else if t ≤ 1 / 2 then A t else
    if t ≤ 3 / 4 then B t else Q (4 - 4 * t) with hγ
  have g1 : ∀ t, t ≤ 1 / 4 → γ t = P (4 * t) := fun t ht => by simp only [hγ, if_pos ht]
  have g2 : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), γ t = A t := fun t ht => by
    rcases ht.1.lt_or_eq with h' | h'
    · simp only [hγ, if_neg h'.not_ge, if_pos ht.2]
    · rw [g1 t h'.ge, ← h']
      simp only [hA, hg]
      norm_num
  have g3 : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), γ t = B t := fun t ht => by
    rcases ht.1.lt_or_eq with h' | h'
    · have h4 : ¬ t ≤ 1 / 4 := by linarith
      simp only [hγ, if_neg h4, if_neg h'.not_ge, if_pos ht.2]
    · rw [g2 t ⟨by linarith, h'.ge⟩, ← h']
      simp only [hA, hB]
      norm_num
  have g4 : ∀ t ∈ Icc (3 / 4 : ℝ) 1, γ t = Q (4 - 4 * t) := fun t ht => by
    rcases ht.1.lt_or_eq with h' | h'
    · have h4 : ¬ t ≤ 1 / 4 := by linarith
      have h5 : ¬ t ≤ 1 / 2 := by linarith
      simp only [hγ, if_neg h4, if_neg h5, if_neg h'.not_ge]
    · rw [g3 t ⟨by linarith, h'.ge⟩, ← h']
      simp only [hB, hh]
      norm_num
  -- the pieces stay off the arc and in the disc
  have m1 : ∀ t ∈ Icc (0 : ℝ) (1 / 4), 4 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m4 : ∀ t ∈ Icc (3 / 4 : ℝ) 1, 4 - 4 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have gne : g ≠ 0 := fun e => by
    have := P1.2
    rw [e] at this
    simp at this
  have hne : h ≠ 0 := fun e => by
    have := Q1.2
    rw [e] at this
    simp at this
  have low : ∀ z : ℂ, z.im < 0 → z ∉ α '' Icc 0 1 := by
    rintro z hz ⟨x, hx, rfl⟩
    exact absurd (αu x hx) (not_le.2 hz)
  have split : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) (1 / 4) ∨ t ∈ Icc (1 / 4 : ℝ) (1 / 2) ∨
      t ∈ Icc (1 / 2 : ℝ) (3 / 4) ∨ t ∈ Icc (3 / 4 : ℝ) 1 := fun t ht => by
    rcases le_or_gt t (1 / 4) with h1 | h1
    · exact Or.inl ⟨ht.1, h1⟩
    rcases le_or_gt t (1 / 2) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1.le, h2⟩)
    rcases le_or_gt t (3 / 4) with h3 | h3
    · exact Or.inr (Or.inr (Or.inl ⟨h2.le, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h3.le, ht.2⟩))
  have γR : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < R := fun t ht => by
    rcases split t ht with h' | h' | h' | h'
    · rw [g1 t h'.2]; exact PR _ (m1 t h')
    · rw [g2 t h']
      exact segR g m _ (PR 1 h11) mR ⟨by linarith [h'.1], by linarith [h'.2]⟩
    · rw [g3 t h']
      exact segR m h _ mR (QR 1 h11) ⟨by linarith [h'.1], by linarith [h'.2]⟩
    · rw [g4 t h']; exact QR _ (m4 t h')
  have γα : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ α '' Icc 0 1 := fun t ht => by
    rcases split t ht with h' | h' | h' | h'
    · rw [g1 t h'.2]; exact Pα _ (m1 t h')
    · rw [g2 t h']
      rcases h'.1.lt_or_eq with e | e
      · refine low _ ?_
        rw [Aim]
        nlinarith
      · have : A t = g := by rw [← e]; simp only [hA]; norm_num
        rw [this]
        exact Pα 1 h11
    · rw [g3 t h']
      rcases h'.2.lt_or_eq with e | e
      · refine low _ ?_
        rw [Bim]
        nlinarith
      · have : B t = h := by rw [e]; simp only [hB]; norm_num
        rw [this]
        exact Qα 1 h11
    · rw [g4 t h']; exact Qα _ (m4 t h')
  have Ac : Continuous A := by simp only [hA]; fun_prop
  have Bc : Continuous B := by simp only [hB]; fun_prop
  have glue : ∀ f : ℝ → ℂ, ContinuousOn f (Icc 0 (1 / 4)) → ContinuousOn f (Icc (1 / 4) (1 / 2)) →
      ContinuousOn f (Icc (1 / 2) (3 / 4)) → ContinuousOn f (Icc (3 / 4) 1) → ContinuousOn f (Icc 0 1) := by
    intro f c1 c2 c3 c4
    have d1 := c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at d1
    have d2 := d1.union_of_isClosed c3 isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at d2
    have d3 := d2.union_of_isClosed c4 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at d3
  have P4 : ContinuousOn (fun t => P (4 * t)) (Icc 0 (1 / 4)) :=
    Pc.comp (by fun_prop : Continuous fun t : ℝ => 4 * t).continuousOn m1
  have Q4 : ContinuousOn (fun t => Q (4 - 4 * t)) (Icc (3 / 4) 1) :=
    Qc.comp (by fun_prop : Continuous fun t : ℝ => 4 - 4 * t).continuousOn m4
  have γc : ContinuousOn γ (Icc 0 1) :=
    glue γ (P4.congr fun t ht => g1 t ht.2) (Ac.continuousOn.congr g2) (Bc.continuousOn.congr g3)
      (Q4.congr g4)
  -- the lift of the loop
  set L : ℝ → ℂ := fun t => if t ≤ 1 / 4 then Complex.log (P (4 * t)) else
    if t ≤ 3 / 4 then Complex.log (-γ t) + π * I else Complex.log (Q (4 - 4 * t)) + 2 * π * I with hL
  have neg_log : ∀ x : ℝ, 0 < x → Complex.log (-(x : ℂ)) = Complex.log x + π * I := fun x hx => by
    refine Complex.ext ?_ ?_
    · simp [Complex.log_re]
    · rw [Complex.add_im, Complex.log_im, Complex.log_im, ← Complex.ofReal_neg,
        Complex.arg_ofReal_of_neg (neg_neg_of_pos hx), Complex.arg_ofReal_of_nonneg hx.le]
      simp
  have gre : g = -(((-g.re : ℝ)) : ℂ) := Complex.ext (by simp) (by simp [P1.1])
  have hre : h = ((h.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [Q1.1])
  have atg : Complex.log (-g) + π * I = Complex.log g := by
    have e := neg_log (-g.re) (by linarith [P1.2])
    rw [← gre] at e
    have : -g = ((-g.re : ℝ) : ℂ) := by rw [neg_eq_iff_eq_neg]; exact gre
    rw [this, e]
  have ath : Complex.log (-h) + π * I = Complex.log h + 2 * π * I := by
    have e := neg_log h.re Q1.2
    rw [← hre] at e
    rw [e]
    ring
  have l1 : ∀ t ∈ Icc (0 : ℝ) (1 / 4), L t = Complex.log (P (4 * t)) := fun t ht => by
    simp only [hL, if_pos ht.2]
  have l2 : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), L t = Complex.log (-γ t) + π * I := fun t ht => by
    rcases ht.1.lt_or_eq with e | e
    · simp only [hL, if_neg e.not_ge, if_pos ht.2]
    · have : γ t = g := by rw [g1 t e.ge, ← e]; simp only [hg]; norm_num
      rw [this, atg]
      simp only [hL, if_pos e.ge, ← e, hg]
      norm_num
  have l4 : ∀ t ∈ Icc (3 / 4 : ℝ) 1, L t = Complex.log (Q (4 - 4 * t)) + 2 * π * I := fun t ht => by
    rcases ht.1.lt_or_eq with e | e
    · have h4 : ¬ t ≤ 1 / 4 := by linarith
      simp only [hL, if_neg h4, if_neg e.not_ge]
    · have e1 : (4 - 4 * t : ℝ) = 1 := by rw [← e]; norm_num
      have : γ t = h := by rw [g4 t ht, e1]
      rw [l2 t ⟨by linarith, e.ge⟩, this, e1, ← hh, ath]
  have up : ∀ z : ℂ, 0 < z.im → 0 ≤ z.im ∧ z ≠ 0 := fun z hz => ⟨hz.le, fun e => by rw [e] at hz; simp at hz⟩
  have Lc1 : ContinuousOn (fun t => Complex.log (P (4 * t))) (Icc 0 (1 / 4)) := by
    refine log_upper.comp P4 fun t ht => ?_
    rcases (m1 t ht).2.lt_or_eq with e | e
    · exact up _ (Pu _ ⟨(m1 t ht).1, e⟩)
    · show 0 ≤ (P (4 * t)).im ∧ P (4 * t) ≠ 0
      rw [e]
      exact ⟨P1.1.ge, gne⟩
  have Lc4 : ContinuousOn (fun t => Complex.log (Q (4 - 4 * t)) + 2 * π * I) (Icc (3 / 4) 1) := by
    refine (log_upper.comp Q4 fun t ht => ?_).add continuousOn_const
    rcases (m4 t ht).2.lt_or_eq with e | e
    · exact up _ (Qu _ ⟨(m4 t ht).1, e⟩)
    · show 0 ≤ (Q (4 - 4 * t)).im ∧ Q (4 - 4 * t) ≠ 0
      rw [e]
      exact ⟨Q1.1.ge, hne⟩
  have Lc2 : ContinuousOn (fun t => Complex.log (-γ t) + π * I) (Icc (1 / 4) (3 / 4)) := by
    have sub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
    refine (log_upper.comp (γc.mono sub).neg fun t ht => ?_).add continuousOn_const
    have key : (γ t).im ≤ 0 ∧ γ t ≠ 0 := by
      have nz : γ t ≠ 0 := fun e => γα t (sub ht) (e ▸ ⟨0, h01, α0⟩)
      refine ⟨?_, nz⟩
      rcases le_or_gt t (1 / 2) with h2 | h2
      · rw [g2 t ⟨ht.1, h2⟩, Aim]
        nlinarith [ht.1]
      · rw [g3 t ⟨h2.le, ht.2⟩, Bim]
        nlinarith [ht.2]
    exact ⟨by simpa using key.1, neg_ne_zero.2 key.2⟩
  have Lc : ContinuousOn L (Icc 0 1) := by
    have c1 := Lc1.congr l1
    have c2 := Lc2.congr l2
    have c4 := Lc4.congr l4
    have d1 := c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at d1
    have d2 := d1.union_of_isClosed c4 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at d2
  have γ01 : γ 0 = γ 1 := by
    rw [g1 0 (by norm_num), g4 1 (right_mem_Icc.2 (by norm_num))]
    norm_num [h0]
  have T0 : Turns γ := by
    refine ⟨L, Lc, fun t ht => ?_, ?_⟩
    · have nz : γ t ≠ 0 := fun e => γα t ht (e ▸ ⟨0, h01, α0⟩)
      rcases split t ht with h' | h' | h' | h'
      · rw [l1 t h', g1 t h'.2] at *
        exact Complex.exp_log nz
      · rw [l2 t ⟨h'.1, h'.2.trans (by norm_num)⟩, Complex.exp_add, Complex.exp_log (neg_ne_zero.2 nz),
          Complex.exp_pi_mul_I]
        ring
      · rw [l2 t ⟨le_trans (by norm_num) h'.1, h'.2⟩, Complex.exp_add, Complex.exp_log (neg_ne_zero.2 nz),
          Complex.exp_pi_mul_I]
        ring
      · rw [l4 t h', Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [g4 t h'] at nz ⊢
        exact Complex.exp_log nz
    · rw [l4 1 (right_mem_Icc.2 (by norm_num)), l1 0 (left_mem_Icc.2 (by norm_num))]
      norm_num [h0]
  -- move the centre along the arc
  set T : ℝ → Prop := fun x => Turns fun t => γ t - α x with hT
  have nz : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ t - α x ≠ 0 := fun x hx t ht e =>
    γα t ht ((sub_eq_zero.1 e) ▸ ⟨x, hx, rfl⟩)
  have far : ∀ x ∈ Icc (0 : ℝ) 1, ∃ d > 0, ∀ t ∈ Icc (0 : ℝ) 1, d ≤ ‖γ t - α x‖ := fun x hx => by
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
      (γc.sub continuousOn_const (s := Icc (0 : ℝ) 1) (g := fun _ => α x)).norm
    exact ⟨‖γ t - α x‖, norm_pos_iff.2 (nz x hx t ht), fun u hu => hm hu⟩
  have move : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) 1, ‖α x - α y‖ < ‖γ t - α x‖) →
      T x → T y := by
    intro x hx y hy hxy h
    have := Turns.mul h (g := fun t => (α x - α y) / (γ t - α x))
      (continuousOn_const.div (γc.sub continuousOn_const) (nz x hx)) (fun t ht => by
        rw [norm_div, div_lt_one (norm_pos_iff.2 (nz x hx t ht))]
        exact hxy t ht) (by simp only [γ01])
    obtain ⟨M, Mc, Me, Mt⟩ := this
    refine ⟨M, Mc, fun t ht => (Me t ht).trans ?_, Mt⟩
    have := nz x hx t ht
    field_simp
    ring
  have T1 : T 1 := by
    have step : ∀ x ∈ Icc (0 : ℝ) 1, ∀ᶠ y in 𝓝[Icc 0 1] x, (T x ↔ T y) := by
      intro x hx
      obtain ⟨d, hd, hdist⟩ := far x hx
      have h : ∀ᶠ y in 𝓝[Icc 0 1] x, dist (α y) (α x) < d / 2 :=
        (αc x hx).tendsto.eventually (ball_mem_nhds _ (half_pos hd))
      filter_upwards [h, self_mem_nhdsWithin] with y hy hyI
      rw [dist_eq_norm] at hy
      constructor
      · refine move x hx y hyI fun t ht => ?_
        rw [norm_sub_rev]
        linarith [hdist t ht]
      · refine move y hyI x hx fun t ht => ?_
        have h1 : ‖γ t - α x‖ ≤ ‖γ t - α y‖ + ‖α y - α x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith [hdist t ht]
    have T00 : T 0 := by
      have e : (fun t => γ t - α 0) = γ := by funext t; rw [α0, sub_zero]
      show Turns fun t => γ t - α 0
      rw [e]; exact T0
    have := isPreconnected_Icc.induction₂ (fun x y => T x ↔ T y) step (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
      (fun _ _ _ _ h => h.symm) h01 h11
    exact this.1 T00
  -- at the far end the loop does not turn
  have a1 : α 1 ≠ 0 := norm_pos_iff.1 (R0.trans_le α1)
  obtain ⟨M, Mc, Me, Mt⟩ := T1
  set N : ℝ → ℂ := fun t => Complex.log (-α 1) + Complex.log (1 + -(γ t / α 1)) with hN
  have small : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 + -(γ t / α 1)).re := fun t ht => by
    have h1 : ‖γ t / α 1‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 a1)]
      exact (γR t ht).trans_le α1
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (γ t / α 1))).2
    rw [Complex.add_re, Complex.one_re, Complex.neg_re]
    linarith
  have Nc : ContinuousOn N (Icc 0 1) :=
    continuousOn_const.add ((continuousOn_const.add (γc.div_const _).neg).clog
      fun t ht => mem_slitPlane_iff.2 (Or.inl (small t ht)))
  have Ne : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (M t) = Complex.exp (N t) := fun t ht => by
    have h1 : 1 + -(γ t / α 1) ≠ 0 := fun e => by
      have := small t ht
      rw [e] at this
      simp at this
    rw [Me t ht, hN]
    simp only
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 a1), Complex.exp_log h1]
    field_simp
    ring
  have := lift_total Mc Nc Ne
  rw [Mt] at this
  have z : N 1 - N 0 = 0 := by simp only [hN, γ01, sub_self]
  rw [z] at this
  exact Complex.two_pi_I_ne_zero this

/-- **Two clocks for one curve.** See the head of the file. -/
theorem ride_beyond {x y g : ℝ → ℂ} {ρ₁ ρ₂ : ℝ → ℝ} {τ₁ τ₁' τ₂ τ₂' s t lo hi : ℝ}
    (σ : Iic s ≃o Iic t) (hσ : ∀ r : Iic s, y (σ r) = x r)
    (hτs : τ₁ ≤ s) (hστ : (σ ⟨τ₁, hτs⟩ : ℝ) = τ₂)
    (lt₁ : τ₁ < τ₁') (lt₂ : τ₂ < τ₂')
    (c₁ : ContinuousOn ρ₁ (Icc τ₁ τ₁')) (m₁ : StrictMonoOn ρ₁ (Icc τ₁ τ₁')) (z₁ : ρ₁ τ₁ = 0) (o₁ : ρ₁ τ₁' = 1)
    (p₁ : ∀ v ∈ Icc τ₁ τ₁', x v = g (ρ₁ v))
    (c₂ : ContinuousOn ρ₂ (Icc τ₂ τ₂')) (m₂ : StrictMonoOn ρ₂ (Icc τ₂ τ₂')) (z₂ : ρ₂ τ₂ = 0) (o₂ : ρ₂ τ₂' = 1)
    (p₂ : ∀ v ∈ Icc τ₂ τ₂', y v = g (ρ₂ v))
    (past : s < τ₁') (yi : InjOn y (Ioo lo hi)) (hlo : lo < τ₂) (hhi : t < hi) :
    ∃ s' > s, ∃ t' > t, ∃ σ' : Iic s' ≃o Iic t', ∀ r : Iic s', y (σ' r) = x r := by
  have R1 : ∀ v ∈ Icc τ₁ τ₁', ρ₁ v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨z₁ ▸ m₁.monotoneOn (left_mem_Icc.2 lt₁.le) hv hv.1, o₁ ▸ m₁.monotoneOn hv (right_mem_Icc.2 lt₁.le) hv.2⟩
  have R2 : ∀ v ∈ Icc τ₂ τ₂', ρ₂ v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨z₂ ▸ m₂.monotoneOn (left_mem_Icc.2 lt₂.le) hv hv.1, o₂ ▸ m₂.monotoneOn hv (right_mem_Icc.2 lt₂.le) hv.2⟩
  have on2 : ∀ l ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc τ₂ τ₂', ρ₂ w = l := fun l hl => by
    have h := intermediate_value_Icc lt₂.le c₂
    rw [z₂, o₂] at h
    exact h hl
  -- the second clock as a homeomorphism
  let q : Icc τ₂ τ₂' ≃ Icc (0 : ℝ) 1 := Equiv.ofBijective (fun v => ⟨ρ₂ v, R2 v v.2⟩)
    ⟨fun a b h => Subtype.ext (m₂.injOn a.2 b.2 (congrArg Subtype.val h)), fun l => by
      obtain ⟨w, hw, e⟩ := on2 l l.2
      exact ⟨⟨w, hw⟩, Subtype.ext e⟩⟩
  have qc : Continuous q := (c₂.restrict).subtype_mk _
  let H : Icc τ₂ τ₂' ≃ₜ Icc (0 : ℝ) 1 := Continuous.homeoOfEquivCompactToT2 (f := q) qc
  set e : ℝ → ℝ := fun v => H.symm (projIcc (0 : ℝ) 1 zero_le_one (ρ₁ (projIcc τ₁ τ₁' lt₁.le v))) with he
  have ec : Continuous e := by
    refine continuous_subtype_val.comp (H.symm.continuous.comp (continuous_projIcc.comp ?_))
    exact c₁.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun v => (projIcc τ₁ τ₁' lt₁.le v).2
  have ep : ∀ v ∈ Icc τ₁ τ₁', e v ∈ Icc τ₂ τ₂' ∧ ρ₂ (e v) = ρ₁ v := fun v hv => by
    refine ⟨(H.symm _).2, ?_⟩
    have h1 : (projIcc τ₁ τ₁' lt₁.le v : ℝ) = v := by rw [projIcc_of_mem _ hv]
    have h2 : H (H.symm (projIcc (0 : ℝ) 1 zero_le_one (ρ₁ v))) = ⟨ρ₁ v, R1 v hv⟩ := by
      rw [H.apply_symm_apply, projIcc_of_mem _ (R1 v hv)]
    have h3 := congrArg Subtype.val h2
    simp only [he, h1]
    exact h3
  have ey : ∀ v ∈ Icc τ₁ τ₁', y (e v) = x v := fun v hv => by
    rw [p₂ _ (ep v hv).1, (ep v hv).2, p₁ v hv]
  have em : StrictMonoOn e (Icc τ₁ τ₁') := fun v hv w hw hvw => by
    rw [← m₂.lt_iff_lt (ep v hv).1 (ep w hw).1, (ep v hv).2, (ep w hw).2]
    exact m₁ hv hw hvw
  have m1l : τ₁ ∈ Icc τ₁ τ₁' := left_mem_Icc.2 lt₁.le
  have m1r : τ₁' ∈ Icc τ₁ τ₁' := right_mem_Icc.2 lt₁.le
  have e1 : e τ₁ = τ₂ := m₂.injOn (ep _ m1l).1 (left_mem_Icc.2 lt₂.le) (by rw [(ep _ m1l).2, z₁, z₂])
  have e1' : e τ₁' = τ₂' := m₂.injOn (ep _ m1r).1 (right_mem_Icc.2 lt₂.le) (by rw [(ep _ m1r).2, o₁, o₂])
  -- the clocks agree with the past up to `s`
  set S : ℝ → ℝ := fun v => (σ ⟨min v s, mem_Iic.2 (min_le_right v s)⟩ : ℝ) with hS
  have Sc : Continuous S := continuous_subtype_val.comp
    (σ.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _))
  have Sv : ∀ v (h : v ≤ s), S v = σ ⟨v, h⟩ := fun v h => by
    simp only [hS]
    congr 2
    exact Subtype.ext (min_eq_left h)
  have Ss : S s = t := by
    rw [Sv s le_rfl, show (⟨s, mem_Iic.2 le_rfl⟩ : Iic s) = ⊤ from rfl, OrderIso.map_top]
    rfl
  have Sle : ∀ v, v ≤ s → S v ≤ t := fun v hv => (Sv v hv).le.trans (σ ⟨v, hv⟩).2
  have Smem : ∀ v ∈ Icc τ₁ s, S v ∈ Icc τ₂ t := fun v hv => by
    refine ⟨?_, Sle v hv.2⟩
    rw [Sv v hv.2, ← hστ]
    exact σ.monotone (show (⟨τ₁, hτs⟩ : Iic s) ≤ ⟨v, hv.2⟩ from hv.1)
  have sub : Icc τ₁ s ⊆ Icc τ₁ τ₁' := Icc_subset_Icc le_rfl past.le
  have agree : ∀ v ∈ Icc τ₁ s, e v = S v := by
    have step : ∀ v ∈ Icc τ₁ s, ∀ᶠ w in 𝓝[Icc τ₁ s] v, (e v = S v ↔ e w = S w) := by
      intro v hv
      by_cases h : e v = S v
      · have hin : e v ∈ Ioo lo hi := by
          rw [h]
          exact ⟨hlo.trans_le (Smem v hv).1, (Smem v hv).2.trans_lt hhi⟩
        have h1 : ∀ᶠ w in 𝓝[Icc τ₁ s] v, e w ∈ Ioo lo hi :=
          (ec.tendsto v).mono_left nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hin)
        have h2 : ∀ᶠ w in 𝓝[Icc τ₁ s] v, S w ∈ Ioo lo hi :=
          (Sc.tendsto v).mono_left nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (h ▸ hin))
        filter_upwards [h1, h2, self_mem_nhdsWithin] with w w1 w2 wI
        have : y (e w) = y (S w) := by
          rw [ey w (sub wI), Sv w wI.2]
          exact (hσ ⟨w, wI.2⟩).symm
        exact iff_of_true h (yi w1 w2 this)
      · have : ∀ᶠ w in 𝓝 v, e w ≠ S w :=
          (isOpen_ne_fun ec Sc).mem_nhds h
        filter_upwards [nhdsWithin_le_nhds this] with w hw
        exact iff_of_false h hw
    intro v hv
    have l : τ₁ ∈ Icc τ₁ s := left_mem_Icc.2 hτs
    have := isPreconnected_Icc.induction₂ (fun a b => (e a = S a ↔ e b = S b)) step
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) l hv
    refine this.1 ?_
    rw [e1, Sv τ₁ hτs, hστ]
  have es : e s = t := (agree s (right_mem_Icc.2 hτs)).trans Ss
  have sm : s ∈ Icc τ₁ τ₁' := ⟨hτs, past.le⟩
  have tt : t < τ₂' := by
    rw [← es, ← e1']
    exact em sm m1r past
  have J : Icc s τ₁' ⊆ Icc τ₁ τ₁' := Icc_subset_Icc hτs le_rfl
  set F : ℝ → ℝ := fun v => if v ≤ s then S v else e v with hF
  have Fl : ∀ v, v ≤ s → F v = S v := fun v hv => ite_eq_left hv
  have Fr : ∀ v, s < v → F v = e v := fun v hv => ite_eq_right hv.not_ge
  have Sm : StrictMonoOn S (Iic s) := fun v hv w hw hvw => by
    rw [Sv v hv, Sv w hw]
    exact σ.strictMono (show (⟨v, hv⟩ : Iic s) < ⟨w, hw⟩ from hvw)
  have egt : ∀ v ∈ Ioc s τ₁', t < e v := fun v hv => by
    rw [← es]
    exact em sm (J ⟨hv.1.le, hv.2⟩) hv.1
  have Fm : StrictMonoOn F (Iic τ₁') := fun v hv w hw hvw => by
    by_cases hws : w ≤ s
    · rw [Fl v (hvw.le.trans hws), Fl w hws]
      exact Sm (hvw.le.trans hws) hws hvw
    have hws' := not_le.1 hws
    by_cases hvs : v ≤ s
    · rw [Fl v hvs, Fr w hws']
      exact (Sle v hvs).trans_lt (egt w ⟨hws', hw⟩)
    · have hvs' := not_le.1 hvs
      rw [Fr v hvs', Fr w hws']
      exact em (J ⟨hvs'.le, hv⟩) (J ⟨hws'.le, hw⟩) hvw
  have Fim : F '' Iic τ₁' = Iic τ₂' := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨v, hv, rfl⟩
      by_cases hvs : v ≤ s
      · rw [Fl v hvs]
        exact (Sle v hvs).trans tt.le
      · rw [Fr v (not_le.1 hvs)]
        exact (ep v (J ⟨(not_le.1 hvs).le, hv⟩)).1.2
    · rcases le_or_gt w t with h | h
      · set v := σ.symm ⟨w, h⟩ with hv
        have hvs : (v : ℝ) ≤ s := v.2
        refine ⟨v, hvs.trans past.le, ?_⟩
        rw [Fl _ hvs, Sv _ hvs]
        show (σ v : ℝ) = w
        rw [hv, OrderIso.apply_symm_apply]
      · have h1 : w ∈ e '' Icc s τ₁' := by
          refine intermediate_value_Icc past.le ec.continuousOn ?_
          rw [es, e1']
          exact ⟨h.le, hw⟩
        obtain ⟨v, hv, ev⟩ := h1
        have vs : s < v := lt_of_le_of_ne hv.1 fun hh => by
          rw [← hh, es] at ev
          exact h.ne ev
        exact ⟨v, hv.2, (Fr v vs).trans ev⟩
  refine ⟨τ₁', past, τ₂', tt, (Fm.orderIso F (Iic τ₁')).trans (OrderIso.setCongr _ _ Fim), fun r => ?_⟩
  show y (F r) = x r
  by_cases h : (r : ℝ) ≤ s
  · rw [Fl _ h, Sv _ h]
    exact hσ ⟨r, h⟩
  · have h' := not_le.1 h
    rw [Fr _ h']
    exact ey _ (J ⟨h'.le, r.2⟩)

end IGBlueprint.Lib.N34_4

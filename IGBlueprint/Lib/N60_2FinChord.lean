import IGBlueprint.Lib.N60_2FinDefs
import IGBlueprint.Lib.N49_3FinTop
import InteractingSLE.Spec.Sec7.Aux57Square

/-!
# Node 60.2: chords of a plane path (`ChordStep`)

Let `a`, `b` be times at which the imaginary part of `L` is greatest and least. For a point `q` of the path and a real `k ≠ 0` such that
the path has no chord of length `-k`, let `gap` be the change of the logarithm of `L s + k - q` from `a` to `b`, minus the change of the
principal logarithms (above the axis at `a`, below it at `b`). It is a continuous function of `q` with values in `2πiℤ`, so it is constant
(`gap_const`), and at `q = L a` it is `0` for `k > 0` and `2πi` for `k < 0` (`gap_eq`). A chord of length `m+1` would give one function
which is read with `k = 1` and with `k = -m`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N60_2Fin

open IGBlueprint.Lib.N49_3Fin (lift_const)

/-- The logarithm with argument in `[-π, 0]` on the closed lower half-plane. -/
def lo (z : ℂ) : ℂ := Complex.log (-z) - π * Complex.I

theorem exp_lo {z : ℂ} (hz : z ≠ 0) : Complex.exp (lo z) = z := by
  unfold lo
  rw [Complex.exp_sub, Complex.exp_log (neg_ne_zero.2 hz), Complex.exp_pi_mul_I]; ring

theorem cont_up {f : ℝ → ℂ} {S : Set ℝ} (hf : ContinuousOn f S) (h0 : ∀ s ∈ S, f s ≠ 0) (h1 : ∀ s ∈ S, 0 ≤ (f s).im) :
    ContinuousOn (fun s => Complex.log (f s)) S := by
  intro s hs
  have h2 : ContinuousWithinAt Complex.log {z : ℂ | 0 ≤ z.im} (f s) := by
    by_cases h : f s ∈ Complex.slitPlane
    · exact (continuousAt_clog h).continuousWithinAt
    · have h3 : (f s).re < 0 ∧ (f s).im = 0 := by
        rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
        exact ⟨lt_of_le_of_ne h.1 fun e => h0 s hs (Complex.ext e h.2), h.2⟩
      exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero h3.1 h3.2
  exact ContinuousWithinAt.comp (t := {z : ℂ | 0 ≤ z.im}) h2 (hf s hs) h1

theorem cont_lo {f : ℝ → ℂ} {S : Set ℝ} (hf : ContinuousOn f S) (h0 : ∀ s ∈ S, f s ≠ 0) (h1 : ∀ s ∈ S, (f s).im ≤ 0) :
    ContinuousOn (fun s => lo (f s)) S :=
  (cont_up hf.neg (fun s hs => neg_ne_zero.2 (h0 s hs)) fun s hs => by
    show 0 ≤ (-f s).im; rw [Complex.neg_im]; linarith [h1 s hs]).sub continuousOn_const

variable {L : ℝ → ℂ}

theorem gap_eq (hL : ContinuousOn L (Icc 0 1)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ s ∈ Icc (0 : ℝ) 1, (L s).im ≤ (L a).im) (hmin : ∀ s ∈ Icc (0 : ℝ) 1, (L b).im ≤ (L s).im) {k : ℝ} (hk : k ≠ 0)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, L s + k ≠ L s') {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {ℓ : ℝ → ℂ}
    (hℓ : ContinuousOn ℓ (Icc 0 1)) (hℓ' : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (ℓ s) = L s + k - L q) :
    ℓ b - ℓ a - lo (L b + k - L q) + Complex.log (L a + k - L q) = Complex.log k - lo k := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hne' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, L s + k - L s' ≠ 0 := fun s hs s' hs' h => hne s hs s' hs' (sub_eq_zero.1 h)
  obtain ⟨Λ, hΛ, hΛ'⟩ := InteractingSLE.Sec7.exists_continuous_log_square (F := fun s s' => L s + k - L s')
    (((hL.comp continuousOn_fst fun p hp => hp.1).add continuousOn_const).sub (hL.comp continuousOn_snd fun p hp => hp.2)) hne'
  have hΛ1 : ∀ s, Continuous fun s' => Λ s s' := fun s => hΛ.comp (continuous_const.prodMk continuous_id)
  have hΛ2 : ∀ s', Continuous fun s => Λ s s' := fun s' => hΛ.comp (continuous_id.prodMk continuous_const)
  -- the gap as a function of `q` is constant
  have hc : ∀ q ∈ Icc (0 : ℝ) 1, (Λ b q - lo (L b + k - L q)) - (Λ a q - Complex.log (L a + k - L q)) =
      (Λ b 0 - lo (L b + k - L 0)) - (Λ a 0 - Complex.log (L a + k - L 0)) := by
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun q => L s + k - L q) (Icc 0 1) := fun s _ => continuousOn_const.sub hL
    have c1 := cont_lo (hd b hb) (hne' b hb) fun q hq => by
      have := hmin q hq; show (L b + k - L q).im ≤ 0; simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im]; linarith
    have c2 := cont_up (hd a ha) (hne' a ha) fun q hq => by
      have := hmax q hq; show 0 ≤ (L a + k - L q).im; simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im]; linarith
    have h1 : ∀ q ∈ Icc (0 : ℝ) 1, Complex.exp (Λ b q - lo (L b + k - L q)) = 1 := fun q hq => by
      rw [Complex.exp_sub, hΛ' b hb q hq, exp_lo (hne' b hb q hq), div_self (hne' b hb q hq)]
    have h2 : ∀ q ∈ Icc (0 : ℝ) 1, Complex.exp (Λ a q - Complex.log (L a + k - L q)) = 1 := fun q hq => by
      rw [Complex.exp_sub, hΛ' a ha q hq, Complex.exp_log (hne' a ha q hq), div_self (hne' a ha q hq)]
    exact fun q hq => lift_const h01 ((hΛ1 a).continuousOn.sub c2) ((hΛ1 b).continuousOn.sub c1)
      (fun t ht => (h2 t ht).trans (h1 t ht).symm) hq
  -- at the highest point
  have h3 : Λ b a - Λ a a = lo (L b + k - L a) - lo k := by
    have c3 := cont_lo ((hL.add continuousOn_const).sub (continuousOn_const (c := L a))) (fun s hs => hne' s hs a ha) fun s hs => by
      have := hmax s hs; show (L s + k - L a).im ≤ 0; simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im]; linarith
    have h4 := fun s hs => lift_const (t := s) h01 (hΛ2 a).continuousOn c3 (fun t ht => by
      rw [hΛ' t ht a ha]; exact (exp_lo (hne' t ht a ha)).symm) hs
    have h5 : lo (L b + k - L a) - Λ b a = lo (L 0 + k - L a) - Λ 0 a := h4 b hb
    have h6 : lo (L a + k - L a) - Λ a a = lo (L 0 + k - L a) - Λ 0 a := h4 a ha
    have h7 : L a + k - L a = k := by ring
    rw [h7] at h6
    linear_combination h6 - h5
  have h8 := hc a ha
  have h9 := hc q hq
  have h10 : L a + k - L a = k := by ring
  rw [h10] at h8
  -- another logarithm
  have h11 := fun s hs => lift_const (t := s) h01 (hΛ2 q).continuousOn hℓ (fun t ht => by rw [hΛ' t ht q hq, hℓ' t ht]) hs
  have h12 := h11 a ha
  have h13 := h11 b hb
  linear_combination h13 - h12 + h9 - h8 + h3

theorem log_neg_of_pos {k : ℝ} (hk : 0 < k) : Complex.log (-(k : ℂ)) = Complex.log k + π * Complex.I := by
  have h1 : Complex.arg (-(k : ℂ)) = π := by
    rw [← Complex.ofReal_neg]; exact Complex.arg_ofReal_of_neg (neg_lt_zero.2 hk)
  unfold Complex.log
  rw [h1, norm_neg, Complex.arg_ofReal_of_nonneg hk.le]
  push_cast; ring

theorem log_sub_lo_pos {k : ℝ} (hk : 0 < k) : Complex.log k - lo k = 0 := by
  unfold lo
  rw [log_neg_of_pos hk]
  ring

theorem chordStep : ChordStep := by
  intro L m hL hm h1 h2 s hs s' hs' he
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) (Complex.continuous_im.comp_continuousOn hL)
  obtain ⟨b, hb, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) (Complex.continuous_im.comp_continuousOn hL)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, L t + 1 - L s' ≠ 0 := fun t ht h => h1 t ht s' hs' (sub_eq_zero.1 h)
  obtain ⟨ℓ, hℓ, hℓ'⟩ := N49_3Fin.exists_lift ((hL.add continuousOn_const).sub (continuousOn_const (c := L s'))) hne
  have e1 := gap_eq hL ha hb hmax hmin (k := 1) one_ne_zero (by simpa using h1) hs' hℓ.continuousOn (by simpa using hℓ')
  have e2 := gap_eq hL ha hb hmax hmin (k := -m) (neg_ne_zero.2 hm'.ne')
    (fun t ht t' ht' h => h2 t' ht' t ht (by push_cast at h; linear_combination -h)) hs hℓ.continuousOn
    (fun t ht => by rw [hℓ' t ht]; show L t + 1 - L s' = _; push_cast; linear_combination he)
  have e3 : ∀ x, L x + ((-(m : ℝ) : ℝ) : ℂ) - L s = L x + ((1 : ℝ) : ℂ) - L s' := fun x => by push_cast; linear_combination -he
  rw [e3, e3, e1, log_sub_lo_pos one_pos] at e2
  have e4 : lo ((-(m : ℝ) : ℝ) : ℂ) = Complex.log ((m : ℝ) : ℂ) - π * Complex.I := by unfold lo; push_cast; rw [neg_neg]
  have e5 : Complex.log ((-(m : ℝ) : ℝ) : ℂ) = Complex.log ((m : ℝ) : ℂ) + π * Complex.I := by
    rw [Complex.ofReal_neg]; exact log_neg_of_pos hm'
  rw [e4, e5] at e2
  have e6 : (2 * π * Complex.I : ℂ) = 0 := by linear_combination -e2
  exact Complex.two_pi_I_ne_zero e6

end IGBlueprint.Lib.N60_2Fin

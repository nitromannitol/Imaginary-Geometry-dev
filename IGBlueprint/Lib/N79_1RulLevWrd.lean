import IGBlueprint.Lib.N79_1RulLevPts
import IGBlueprint.Lib.N79_1RulLevAna
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N27_3GeoHeights
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N8_2DropZeroArc

/-!
# Node 79.1, `LevelStep`: words with given heights

`exists_word`: a step function which near 0 has the heights of a word `v` is the height function of a word `w` with the same start; the
cumulated weights of `w` and `v` agree as long as the heights do.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

theorem sign_mul_sign (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]

theorem abs_ray {s : Side} {x : ℝ} (hx : x ∈ s.ray) : |x| = s.sign * x := by
  have h : 0 < s.sign * x := hx
  cases s
  · simp only [Side.sign, neg_one_mul] at *
    exact abs_of_neg (by linarith)
  · simp only [Side.sign, one_mul] at *
    exact abs_of_pos h

theorem mark_sign {w : Word} (hw : w.ordered) (s : Side) (j : Fin (w.atSide s).length) :
    |((w.atSide s).get j).1| = s.sign * ((w.atSide s).get j).1 := by
  cases s
  · have h : w.xL j ≤ 0 := hw.2.1 j
    simp only [Side.sign, neg_one_mul]
    exact abs_of_nonpos h
  · have h : 0 ≤ w.xR j := hw.2.2.2 j
    simp only [Side.sign, one_mul]
    exact abs_of_nonneg h

/-- Just beyond `r` the height is given by the cumulated weight at `r`. -/
theorem near_cum {w : Word} (hw : w.ordered) (q : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ t in 𝓝[>] r, w.heights q (s.sign * t) = s.sign * lam q * (1 + w.cum s r) := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ t in 𝓝[>] r, |((w.atSide s).get i).1| ≠ t ∧
      (|((w.atSide s).get i).1| < t ↔ |((w.atSide s).get i).1| ≤ r) := fun i => by
    by_cases hi : |((w.atSide s).get i).1| ≤ r
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h1 := lt_of_le_of_lt hi ht
      exact ⟨h1.ne, fun _ => hi, fun _ => h1⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 hi))] with t ht
      exact ⟨ne_of_gt ht, fun h => absurd h (not_lt.2 (le_of_lt ht)), fun h => absurd h hi⟩
  filter_upwards [eventually_all.2 h, self_mem_nhdsWithin] with t ht hrt
  have h0 : (0 : ℝ) < t := lt_of_le_of_lt hr hrt
  rw [N27_3.word_side_heights w s q (s.sign * t) (by rw [sign_mul_sign]; exact h0) fun j hj => ?_]
  · unfold Word.cum
    congr 2
    refine Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
    rw [sign_mul_sign, ← mark_sign hw]
    exact (ht j).2
  · apply (ht j).1
    rw [mark_sign hw, hj, sign_mul_sign]

theorem cum_eq {v w : Word} (hv : v.ordered) (hw : w.ordered) {q : ℝ} (hq : 0 < q) (s : Side) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ᶠ t in 𝓝[>] r, w.heights q (s.sign * t) = v.heights q (s.sign * t)) : w.cum s r = v.cum s r := by
  obtain ⟨t, h1, h2, h3⟩ := (h.and ((near_cum hw q s hr).and (near_cum hv q s hr))).exists
  rw [h2, h3] at h1
  have h4 : s.sign * lam q ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) (div_pos Real.pi_pos (Real.sqrt_pos.2 hq)).ne'
  have h5 := mul_left_cancel₀ h4 h1
  linarith

theorem sign_ne (s : Side) : s.sign ≠ 0 := by cases s <;> simp [Side.sign]

/-- Just beyond `r` there is no point of a given finite set. -/
theorem near_off (C : Finset ℝ) (s : Side) (r : ℝ) : ∀ᶠ t in 𝓝[>] r, s.sign * t ∉ C := by
  have h1 : ((fun t => s.sign * t) ⁻¹' (C : Set ℝ)).Finite :=
    C.finite_toSet.preimage ((mul_right_injective₀ (sign_ne s)).injOn)
  have h2 := (h1.subset (sdiff_subset (t := {r}))).isClosed.isOpen_compl.mem_nhds fun h : r ∈ _ \ _ => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with t h3 h4 h5
  exact h3 ⟨h5, ne_of_gt h4⟩

theorem ready_of_cum {v w : Word} (hv : v.ready) (hw : w.ordered) (h : ∀ s, w.cum s 0 = v.cum s 0) : w.ready := by
  refine ⟨hw, fun h1 => hv.2 ?_⟩
  rw [N8_2Arc.threshold_iff_cum] at h1 ⊢
  rwa [h, h] at h1

/-- **The word of a step function which starts like the heights of `v`.** -/
theorem exists_word {q : ℝ} (hq : 0 < q) {v : Word} (hv : v.ready) {b : Steps} (hb : b.valid)
    (h0 : ∀ s : Side, ∀ᶠ t in 𝓝[>] (0 : ℝ), b.value (s.sign * t) = v.heights q (s.sign * t)) :
    ∃ w : Word, w.ready ∧ (∀ x : ℝ, x ≠ 0 → x ∉ b.changes → w.heights q x = b.value x) ∧
      ∀ (s : Side) (r : ℝ), 0 ≤ r → (∀ᶠ t in 𝓝[>] r, b.value (s.sign * t) = v.heights q (s.sign * t)) → w.cum s r = v.cum s r := by
  have h1 : ∀ x : ℝ, x ≠ 0 → x ∉ b.changes → (b.word q 0 0).heights q x = b.value x := fun x hx hxb => by
    have h := N5_2Fin.heights_value hq hb 0 0 hx (by rwa [add_zero])
    rwa [add_zero, zero_mul, add_zero] at h
  have h2 : ∀ (s : Side) (r : ℝ), 0 ≤ r → (∀ᶠ t in 𝓝[>] r, b.value (s.sign * t) = v.heights q (s.sign * t)) →
      (b.word q 0 0).cum s r = v.cum s r := fun s r hr h => by
    refine cum_eq hv.1 (N5_2.word_ordered _ _ _ _) hq s hr ?_
    filter_upwards [h, near_off b.changes s r, self_mem_nhdsWithin] with t h3 h4 h5
    rw [h1 _ (mul_ne_zero (sign_ne s) (ne_of_gt (lt_of_le_of_lt hr h5))) h4, h3]
  exact ⟨_, ready_of_cum hv (N5_2.word_ordered _ _ _ _) fun s => h2 s 0 le_rfl (h0 s), h1, h2⟩

/-- Off its breaks a word has locally constant heights. -/
theorem heights_near (w : Word) (q : ℝ) {x : ℝ} (hx : x ∉ w.breaks) : ∀ᶠ y in 𝓝 x, w.heights q y = w.heights q x :=
  N7_3Base.isPiecewiseConstant_word_heights w q x hx

/-- A harmonic function of logarithmic growth with the limits of a word is the mean of the word. -/
theorem mean_eq {q : ℝ} {w : Word} {m : ℂ → ℝ} (hm : Harmonic H m) (hg : ∀ r, chartBound m r)
    (hi : ∀ r, chartBound (fun z => m (-z⁻¹)) r) {C : Finset ℝ}
    (h : ∀ x : ℝ, x ∉ C → Tendsto m (𝓝[H] (x : ℂ)) (𝓝 (w.heights q x))) : EqOn m (w.mean q) H := by
  obtain ⟨h1, ⟨B, hB⟩, h2⟩ := N7_1F.mean_spec q w
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB Complex.I (by show 0 < Complex.I.im; simp))
  have key : ∀ (f : ℂ → ℂ) (_ : ∀ z ∈ H, f z ∈ H) (r : ℝ), chartBound (fun z => m (f z)) r →
      chartBound (fun z => m (f z) - w.mean q (f z)) r := fun f hf r hr u hu => by
    obtain ⟨C, hC, h3⟩ := hr u hu
    refine ⟨C + B, by linarith, fun z hz => ?_⟩
    have h4 := h3 z hz
    have h5 := hB (f z) (hf z hz.1)
    have h6 : 0 ≤ max 0 (-Real.log z.im) := le_max_left _ _
    calc |m (f z) - w.mean q (f z)| ≤ |m (f z)| + |w.mean q (f z)| := abs_sub _ _
      _ ≤ C * (1 + max 0 (-Real.log z.im)) + B := add_le_add h4 h5
      _ ≤ (C + B) * (1 + max 0 (-Real.log z.im)) := by nlinarith
  have h3 : EqOn (fun z => m z - w.mean q z) 0 H := by
    refine zero_of_growth (S := (C : Set ℝ) ∪ w.marks) (hm.sub h1) (fun r => key id (fun _ h => h) r (hg r))
      (fun r => key (fun z => -z⁻¹) (fun _ h => inv_mem h) r (hi r)) (C.finite_toSet.union (N5_2Fin.finite_marks w)) fun x hx => ?_
    have h4 := (h x fun h => hx (Or.inl h)).sub (h2 x fun h => hx (Or.inr h))
    rwa [sub_self] at h4
  exact fun z hz => sub_eq_zero.1 (h3 hz)

end IGBlueprint.Lib.N79_1Rul

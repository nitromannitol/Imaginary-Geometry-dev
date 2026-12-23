import IGBlueprint.Lib.N35_3FinZerMean
import IGBlueprint.Lib.N33_1FinBdWord

/-!
# Node 35.3: two openings of one circle read one chordal law

* `heights_near`: just right of the tip the height of the word of an opening is fixed by the weight at gap `0`.
* `Match.mean_eq`, `Match.paired_eq`: if the boundary data differ by the change of chart and the weights at gap `0` agree,
  the two chordal words have the same mean and the same coupled law of path and field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N35_3Zer

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.N24_1Fin

variable {o o' : Opening}

theorem location_near (g : Geo o) (i : o.a.Idx) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), ((Rt o i ∧ o.location i ≤ y) ↔ o.a.gap i = 0) := by
  have hz := g.z_pos
  obtain ⟨hp, -⟩ := pivot_spec o hz
  have hl := location_eq o hz g.marks i
  have hr := re_eq o hz
  by_cases h0 : o.a.gap i = 0
  · have h1 : Rt o i := by show o.a.gap i < o.pivot; rw [h0]; exact hp.1
    have h2 : o.location i = 0 := by rw [hl, hr, h0, sub_zero]; ring
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact iff_of_true ⟨h1, h2.trans_le (le_of_lt hy)⟩ h0
  · by_cases hR : Rt o i
    · have hR' : o.a.gap i < o.pivot := hR
      have h1 : 0 < o.a.gap i := lt_of_le_of_ne (g.ordered.2 i).1 (Ne.symm h0)
      have h2 : Real.cot (o.pivot / 2) < Real.cot ((o.pivot - o.a.gap i) / 2) :=
        cot_lt (by linarith) (by linarith) (by linarith [hp.2])
      have h3 : 0 < o.location i := by
        rw [hl, hr]
        have := mul_lt_mul_of_pos_left h2 hz
        linarith
      filter_upwards [Ioo_mem_nhdsGT h3] with y hy
      exact iff_of_false (fun h => absurd h.2 (not_le.2 hy.2)) h0
    · exact Eventually.of_forall fun y => iff_of_false (fun h => hR h.1) h0

/-- The height just right of the tip. -/
theorem heights_near (g : Geo o) (K : ℝ) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), o.word.heights K y = Real.pi / Real.sqrt K * (1 + o.a.atGap 0) := by
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun i => location_near g i] with y hy hi
  unfold Word.heights InteractingSLE.forceBoundaryData
  rw [ite_eq_right (not_lt.2 (le_of_lt hy)), Finset.sum_filter]
  congr 2
  have h1 := sum_right o fun p => if p.1 ≤ y then p.2 else 0
  refine Eq.trans ?_ (h1.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact if_congr Iff.rfl rfl rfl
  · unfold CircleWord.atGap
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : o.a.gap i = 0
    · obtain ⟨h2, h3⟩ := (hi i).2 h
      rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left h]
    · rw [ite_eq_right h]
      by_cases h2 : Rt o i
      · rw [ite_eq_left h2, ite_eq_right fun h3 => h ((hi i).1 ⟨h2, h3⟩)]
      · rw [ite_eq_right h2]

theorem finite_marks (w : Word) : w.marks.Finite :=
  ((finite_range _).union (finite_range _)).insert _

/-- Means which differ by a constant have heights which differ by it. -/
theorem heights_of_mean {K b : ℝ} {w w' : Word}
    (h : ∀ z : ℂ, 0 < z.im → w'.mean K z = w.mean K z + b) {y : ℝ} (hy : y ∉ w.marks) (hy' : y ∉ w'.marks) :
    w'.heights K y = w.heights K y + b := by
  have hne : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]
    simp [QuantumZipper.Hbar]
  have h1 := (N37_3.mean_spec K w).2.2 y hy
  have h2 := (N37_3.mean_spec K w').2.2 y hy'
  refine tendsto_nhds_unique h2 ((h1.add_const b).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (h z hz).symm

/-- The constant between two means of openings is the difference of the weights at gap `0`. -/
theorem const_eq_atGap (g : Geo o) (g' : Geo o') {K b : ℝ}
    (h : ∀ z : ℂ, 0 < z.im → o'.word.mean K z = o.word.mean K z + b) :
    b = Real.pi / Real.sqrt K * (o'.a.atGap 0 - o.a.atGap 0) := by
  have hf : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∉ o.word.marks ∪ o'.word.marks := by
    have h1 := ((finite_marks o.word).union (finite_marks o'.word)).isClosed
    have h2 := ((finite_marks o.word).union (finite_marks o'.word)).subset
      (sdiff_subset (t := {(0 : ℝ)}))
    filter_upwards [nhdsWithin_le_nhds (h2.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
      self_mem_nhdsWithin] with y hy h0 hc
    exact hy ⟨hc, fun h => (ne_of_gt h0) h⟩
  obtain ⟨y, h1, h2, h3⟩ := (hf.and ((heights_near g K).and (heights_near g' K))).exists
  have h4 := heights_of_mean h (fun h => h1 (Or.inl h)) fun h => h1 (Or.inr h)
  rw [h2, h3] at h4
  linarith

namespace Match

variable {T : ℂ → ℂ} {L : ℂ → ℝ} (m : Match o o' T)
include m

/-- **The means of the two chordal words are equal.** -/
theorem mean_eq {K C C' : ℝ} (hs : o.a.strength K = 0) (hs' : o'.a.strength K = 0)
    (hL : ContinuousOn L D) (hLT : ∀ d ∈ D, cis (L d) * (‖deriv T d‖ : ℂ) = deriv T d)
    (hh : ∀ d ∈ D, o'.a.harmonic K C' d = o.a.harmonic K C (T d) - chi K * L d)
    (h0 : o'.a.atGap 0 = o.a.atGap 0) {w : ℂ} (hw : 0 < w.im) : o'.word.mean K w = o.word.mean K w := by
  obtain ⟨k, hk⟩ := m.lift_const hL hLT
  have h1 : ∀ z : ℂ, 0 < z.im → o'.word.mean K z = o.word.mean K z +
      (chi K * (th0 o - th0 o' - k) + cst o K C - cst o' K C') := fun z hz => m.mean_sub_const hs hs' hh hk hz
  rw [h1 w hw, const_eq_atGap m.geo m.geo' h1, h0, sub_self, mul_zero, add_zero]

/-- **The coupled laws of the two chordal words are equal.** -/
theorem paired_eq {K C C' : ℝ} (hK : 0 < K) (hs : o.a.strength K = 0) (hs' : o'.a.strength K = 0)
    (hL : ContinuousOn L D) (hLT : ∀ d ∈ D, cis (L d) * (‖deriv T d‖ : ℂ) = deriv T d)
    (hh : ∀ d ∈ D, o'.a.harmonic K C' d = o.a.harmonic K C (T d) - chi K * L d)
    (h0 : o'.a.atGap 0 = o.a.atGap 0) : paired K o'.word = paired K o.word := by
  refine N33_1FinBd.paired_eq_of_heights hK (word_ordered o' m.geo'.z_pos m.geo'.marks m.geo'.ordered)
    (word_ordered o m.geo.z_pos m.geo.marks m.geo.ordered)
    ((finite_marks o.word).union (finite_marks o'.word)) fun y hy => ?_
  have := heights_of_mean (K := K) (b := 0) (w := o.word) (w' := o'.word)
    (fun z hz => by rw [add_zero]; exact m.mean_eq hs hs' hL hLT hh h0 hz)
    (fun h => hy (Or.inl h)) fun h => hy (Or.inr h)
  rwa [add_zero] at this

end Match

end IGBlueprint.Lib.N35_3Zer

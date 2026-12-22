import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N14_1OpeningMatch
import InteractingSLE.Spec.Exist.FlowField
import InteractingSLE.Spec.RealContact.TermK2Word

/-!
# Node 5.2, final assembly, part C: marks and heights of a flow-line word

The word `b.word k x θ` read through the one-sided limits of the boundary data `b`:

* `word_marks`: its marks are `0` and the genuine jumps of `b`, moved by `-x`;
* `word_heights`: off the marks its height at `y` is the one-sided limit of `b` at `y + x`, plus
  `θ χ`;
* `cum_right_lim`, `cum_left_lim`: its cumulatives are read off the one-sided limits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib.N5_2

/-- The left limit of boundary data. -/
abbrev limL (b : ℝ → ℝ) (y : ℝ) : ℝ := InteractingSLE.PiecewiseConstantBoundaryData.leftLim b y

/-- The right limit of boundary data. -/
abbrev limR (b : ℝ → ℝ) (y : ℝ) : ℝ := InteractingSLE.PiecewiseConstantBoundaryData.rightLim b y

theorem limL_eq {f : ℝ → ℝ} {y c : ℝ} (h : ∀ᶠ z in 𝓝[<] y, f z = c) : limL f y = c :=
  Tendsto.limUnder_eq (tendsto_const_nhds.congr' (h.mono fun _ hz => hz.symm))

theorem limR_eq {f : ℝ → ℝ} {y c : ℝ} (h : ∀ᶠ z in 𝓝[>] y, f z = c) : limR f y = c :=
  Tendsto.limUnder_eq (tendsto_const_nhds.congr' (h.mono fun _ hz => hz.symm))

/-- Piecewise constant data is constant on a left neighborhood of each point. -/
theorem eventually_limL {f : ℝ → ℝ} {J : Finset ℝ}
    (hf : InteractingSLE.IsPiecewiseConstantBoundaryData f J) (y : ℝ) :
    ∀ᶠ z in 𝓝[<] y, z ∉ J ∧ f z = limL f y := by
  obtain ⟨l, hl, hJ⟩ := InteractingSLE.RealContact.Term.exists_jumpfree_left J y
  filter_upwards [Ioo_mem_nhdsLT hl] with z hz
  exact ⟨hJ z hz, (InteractingSLE.RealContact.Term.leftLim_eq_of_jumpfree hf hJ hz).symm⟩

theorem eventually_limR {f : ℝ → ℝ} {J : Finset ℝ}
    (hf : InteractingSLE.IsPiecewiseConstantBoundaryData f J) (y : ℝ) :
    ∀ᶠ z in 𝓝[>] y, z ∉ J ∧ f z = limR f y := by
  obtain ⟨l, hl, hJ⟩ := InteractingSLE.RealContact.Term.exists_jumpfree_right J y
  filter_upwards [Ioo_mem_nhdsGT hl] with z hz
  exact ⟨hJ z hz, (InteractingSLE.RealContact.Term.rightLim_eq_of_jumpfree hf hJ hz).symm⟩

variable {b : Steps} {k x θ : ℝ}

/-! ### Marks -/

theorem range_xL (b : Steps) (k x θ : ℝ) : range (b.word k x θ).xL =
    insert 0 {y | y < 0 ∧ limL b.value (y + x) ≠ limR b.value (y + x) ∧ y + x ∈ b.changes} := by
  have h1 : range (b.word k x θ).xL = range (InteractingSLE.flowLineXL b.value b.changes x) := by
    rw [word_xL]
    exact (finCongr (word_left_length b k x θ)).surjective.range_comp
      (InteractingSLE.flowLineXL b.value b.changes x)
  rw [h1]
  set S := (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (· < x)
    with hS
  have h2 : range (InteractingSLE.flowLineXL b.value b.changes x) =
      insert 0 (range fun i : Fin S.card => S.orderEmbOfFin rfl (Fin.rev i) - x) :=
    Fin.range_cons (0 : ℝ) (fun i : Fin S.card => S.orderEmbOfFin rfl (Fin.rev i) - x)
  rw [h2]
  congr 1
  have hmem : ∀ y, y ∈ S ↔ y ∈ b.changes ∧ limL b.value y ≠ limR b.value y ∧ y < x := by
    intro y
    simp only [hS, InteractingSLE.PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter,
      and_assoc]
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    have := (hmem _).1 (S.orderEmbOfFin_mem rfl (Fin.rev i))
    refine ⟨?_, ?_, ?_⟩
    · linarith [this.2.2]
    · rw [sub_add_cancel]; exact this.2.1
    · rw [sub_add_cancel]; exact this.1
  · rintro ⟨h0, h2, h3⟩
    have hyS : y + x ∈ S := (hmem _).2 ⟨h3, h2, by linarith⟩
    have : y + x ∈ range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hyS
    obtain ⟨i, hi⟩ := this
    refine ⟨Fin.rev i, ?_⟩
    show S.orderEmbOfFin rfl (Fin.rev (Fin.rev i)) - x = y
    rw [Fin.rev_rev, hi, add_sub_cancel_right]

theorem range_xR (b : Steps) (k x θ : ℝ) : range (b.word k x θ).xR =
    insert 0 {y | 0 < y ∧ limL b.value (y + x) ≠ limR b.value (y + x) ∧ y + x ∈ b.changes} := by
  have h1 : range (b.word k x θ).xR = range (InteractingSLE.flowLineXR b.value b.changes x) := by
    rw [word_xR]
    exact (finCongr (word_right_length b k x θ)).surjective.range_comp
      (InteractingSLE.flowLineXR b.value b.changes x)
  rw [h1]
  set S := (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (x < ·)
    with hS
  have h2 : range (InteractingSLE.flowLineXR b.value b.changes x) =
      insert 0 (range fun i : Fin S.card => S.orderEmbOfFin rfl i - x) :=
    Fin.range_cons (0 : ℝ) (fun i : Fin S.card => S.orderEmbOfFin rfl i - x)
  rw [h2]
  congr 1
  have hmem : ∀ y, y ∈ S ↔ y ∈ b.changes ∧ limL b.value y ≠ limR b.value y ∧ x < y := by
    intro y
    simp only [hS, InteractingSLE.PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter,
      and_assoc]
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    have := (hmem _).1 (S.orderEmbOfFin_mem rfl i)
    refine ⟨?_, ?_, ?_⟩
    · linarith [this.2.2]
    · rw [sub_add_cancel]; exact this.2.1
    · rw [sub_add_cancel]; exact this.1
  · rintro ⟨h0, h2, h3⟩
    have hyS : y + x ∈ S := (hmem _).2 ⟨h3, h2, by linarith⟩
    have : y + x ∈ range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hyS
    obtain ⟨i, hi⟩ := this
    refine ⟨i, ?_⟩
    show S.orderEmbOfFin rfl i - x = y
    rw [hi, add_sub_cancel_right]

/-- Off the changes there is no jump. -/
theorem lim_eq_of_notMem (hb : b.valid) {y : ℝ} (hy : y ∉ b.changes) :
    limL b.value y = b.value y ∧ limR b.value y = b.value y :=
  ⟨limL_eq (nhdsWithin_le_nhds (hb y hy)), limR_eq (nhdsWithin_le_nhds (hb y hy))⟩

/-- **The marks of a flow-line word**: the root and the genuine jumps. -/
theorem word_marks (hb : b.valid) (k x θ : ℝ) (y : ℝ) : y ∈ (b.word k x θ).marks ↔
    y = 0 ∨ limL b.value (y + x) ≠ limR b.value (y + x) := by
  have hc : limL b.value (y + x) ≠ limR b.value (y + x) → y + x ∈ b.changes := by
    intro h
    by_contra hn
    exact h ((lim_eq_of_notMem hb hn).1.trans (lim_eq_of_notMem hb hn).2.symm)
  show y ∈ insert (0 : ℝ) (range (b.word k x θ).xL ∪ range (b.word k x θ).xR) ↔ _
  rw [range_xL, range_xR]
  simp only [mem_insert_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | (h | h) | (h | h))
    exacts [Or.inl h, Or.inl h, Or.inr h.2.1, Or.inl h, Or.inr h.2.1]
  · rintro (h | h)
    · exact Or.inl h
    · rcases lt_trichotomy y 0 with h0 | h0 | h0
      · exact Or.inr (Or.inl (Or.inr ⟨h0, h, hc h⟩))
      · exact Or.inl h0
      · exact Or.inr (Or.inr (Or.inr ⟨h0, h, hc h⟩))

/-! ### Heights -/

/-- The heights of the word are the force boundary data of the flow line. -/
theorem heights_flow (b : Steps) (k x θ : ℝ) (y : ℝ) : (b.word k x θ).heights k y =
    InteractingSLE.forceBoundaryData k (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
      (InteractingSLE.flowLineRhoR k b.value b.changes x θ)
      (InteractingSLE.flowLineXL b.value b.changes x)
      (InteractingSLE.flowLineXR b.value b.changes x) y := by
  unfold Word.heights InteractingSLE.forceBoundaryData
  rw [word_xL, word_xR, word_ρL, word_ρR]
  simp only [Finset.sum_filter]
  split_ifs with h
  · congr 2
    exact Equiv.sum_comp (finCongr (word_left_length b k x θ)) (fun j =>
      if y < InteractingSLE.flowLineXL b.value b.changes x j then
        InteractingSLE.flowLineRhoL k b.value b.changes x θ j else 0)
  · congr 2
    exact Equiv.sum_comp (finCongr (word_right_length b k x θ)) (fun j =>
      if InteractingSLE.flowLineXR b.value b.changes x j ≤ y then
        InteractingSLE.flowLineRhoR k b.value b.changes x θ j else 0)

/-- Off the root and the changes, the heights are the boundary data. -/
theorem heights_value (hk : 0 < k) (hb : b.valid) (x θ : ℝ) {y : ℝ} (h0 : y ≠ 0)
    (hy : y + x ∉ b.changes) :
    (b.word k x θ).heights k y = b.value (y + x) + θ * chi k := by
  rw [heights_flow]
  exact InteractingSLE.Exist.forceBoundaryData_flowLine_seed hk hb x θ h0 hy

theorem tendsto_add_lt (x y : ℝ) : Tendsto (· + x) (𝓝[<] y) (𝓝[<] (y + x)) :=
  (InteractingSLE.Exist.map_add_const_nhdsLT x y).le

theorem tendsto_add_gt (x y : ℝ) : Tendsto (· + x) (𝓝[>] y) (𝓝[>] (y + x)) :=
  (InteractingSLE.Exist.map_add_const_nhdsGT x y).le

/-- Just to the left of any point, the heights are the left limit of the boundary data. -/
theorem heights_near_left (hk : 0 < k) (hb : b.valid) (x θ y : ℝ) :
    ∀ᶠ z in 𝓝[<] y, (b.word k x θ).heights k z = limL b.value (y + x) + θ * chi k := by
  have h0 : ∀ᶠ z in 𝓝[<] y, z ≠ 0 := by
    rcases eq_or_ne y 0 with rfl | hy
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ne_of_lt hz
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hy)
  filter_upwards [(tendsto_add_lt x y).eventually (eventually_limL hb (y + x)), h0] with z hz hz0
  rw [heights_value hk hb x θ hz0 hz.1, hz.2]

theorem heights_near_right (hk : 0 < k) (hb : b.valid) (x θ y : ℝ) :
    ∀ᶠ z in 𝓝[>] y, (b.word k x θ).heights k z = limR b.value (y + x) + θ * chi k := by
  have h0 : ∀ᶠ z in 𝓝[>] y, z ≠ 0 := by
    rcases eq_or_ne y 0 with rfl | hy
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ne_of_gt hz
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hy)
  filter_upwards [(tendsto_add_gt x y).eventually (eventually_limR hb (y + x)), h0] with z hz hz0
  rw [heights_value hk hb x θ hz0 hz.1, hz.2]

/-- Cumulatives are continuous from the right. -/
theorem eventually_cum (w : Word) (s : Side) (r : ℝ) :
    ∀ᶠ z in 𝓝[>] r, w.cum s z = w.cum s r := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ z in 𝓝[>] r,
      (|((w.atSide s).get i).1| ≤ z ↔ |((w.atSide s).get i).1| ≤ r) := by
    intro i
    by_cases hi : |((w.atSide s).get i).1| ≤ r
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ⟨fun _ => hi, fun _ => hi.trans (le_of_lt hz)⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 hi))] with z hz
      exact ⟨fun h => absurd h (not_le.2 hz), fun h => absurd h hi⟩
  filter_upwards [eventually_all.2 h] with z hz
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => if_congr (hz i) rfl rfl

theorem finite_marks (w : Word) : w.marks.Finite := N4_5J.marks_fin w

/-- **The right cumulatives through the right limits.** -/
theorem cum_right_lim (hk : 0 < k) (hb : b.valid) (x θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    lam k * (1 + (b.word k x θ).cum .right r) = limR b.value (r + x) + θ * chi k := by
  have h1 : ∀ᶠ z in 𝓝[>] r, z ∉ (b.word k x θ).marks := by
    have h2 : ((b.word k x θ).marks \ {r})ᶜ ∈ 𝓝 r :=
      ((finite_marks _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hzr hzm
    exact hz ⟨hzm, ne_of_gt hzr⟩
  obtain ⟨z, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := (((h1.and (heights_near_right hk hb x θ r)).and
    (eventually_cum (b.word k x θ) .right r)).and self_mem_nhdsWithin).exists
  have hz0 : 0 < z := lt_of_le_of_lt hr h5
  rw [N14_1.heights_of_unmarked_cum (word_ordered b k x θ) k h2, ite_eq_right (not_lt.2 hz0.le),
    abs_of_pos hz0, h4] at h3
  exact h3

/-- **The left cumulatives through the left limits.** -/
theorem cum_left_lim (hk : 0 < k) (hb : b.valid) (x θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    -lam k * (1 + (b.word k x θ).cum .left r) = limL b.value (-r + x) + θ * chi k := by
  have h1 : ∀ᶠ z in 𝓝[<] (-r), z ∉ (b.word k x θ).marks := by
    have h2 : ((b.word k x θ).marks \ {-r})ᶜ ∈ 𝓝 (-r) :=
      ((finite_marks _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hzr hzm
    exact hz ⟨hzm, ne_of_lt hzr⟩
  have h6 : Tendsto (fun z : ℝ => -z) (𝓝[<] (-r)) (𝓝[>] r) := by
    have := tendsto_neg_nhdsLT (a := -r)
    rwa [neg_neg] at this
  obtain ⟨z, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := (((h1.and (heights_near_left hk hb x θ (-r))).and
    (h6.eventually (eventually_cum (b.word k x θ) .left r))).and self_mem_nhdsWithin).exists
  have h5' : z < -r := h5
  have hz0 : z < 0 := by linarith
  rw [N14_1.heights_of_unmarked_cum (word_ordered b k x θ) k h2, ite_eq_left hz0,
    abs_of_neg hz0, h4] at h3
  exact h3

/-- **Off the marks the heights are the one-sided limits of the boundary data.** -/
theorem word_heights (hk : 0 < k) (hb : b.valid) (x θ : ℝ) {y : ℝ}
    (hy : y ∉ (b.word k x θ).marks) :
    (b.word k x θ).heights k y = limR b.value (y + x) + θ * chi k := by
  have h0 : y ≠ 0 ∧ limL b.value (y + x) = limR b.value (y + x) := by
    rw [word_marks hb] at hy
    push Not at hy
    exact hy
  rw [N14_1.heights_of_unmarked_cum (word_ordered b k x θ) k hy]
  split_ifs with h
  · rw [cum_left_lim hk hb x θ (abs_nonneg y), abs_of_neg h, neg_neg, h0.2]
  · rw [cum_right_lim hk hb x θ (abs_nonneg y), abs_of_nonneg (not_lt.1 h)]

end IGBlueprint.Lib.N5_2Fin

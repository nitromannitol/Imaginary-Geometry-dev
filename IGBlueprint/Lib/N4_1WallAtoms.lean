import IGBlueprint.Lib.N4_1WallWeights

/-! Subtract adjacent cumulative readings before applying a chart
change. The resulting atom is the total mass of the whole group. -/
set_option autoImplicit false
noncomputable section
open Set Finset
open scoped Classical
namespace IGBlueprint.Lib.N4_1

private theorem weight_right {ι : Type} [Fintype ι] (X r : ι → ℝ) (x : ℝ) :
    (∑ i ∈ univ.filter (fun i => X i = x), r i) =
      (∑ i ∈ univ.filter (fun i => X i ≤ x), r i) -
      (∑ i ∈ univ.filter (fun i => X i < x), r i) := by
  simp only [Finset.sum_filter,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (X i) x with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [not_le.mpr h,not_lt.mpr h.le,h.ne']

private theorem weight_left {ι : Type} [Fintype ι] (X r : ι → ℝ) (x : ℝ) :
    (∑ i ∈ univ.filter (fun i => X i = x), r i) =
      (∑ i ∈ univ.filter (fun i => x ≤ X i), r i) -
      (∑ i ∈ univ.filter (fun i => x < X i), r i) := by
  simpa only [neg_inj,neg_le_neg_iff,neg_lt_neg_iff] using weight_right (fun i => -X i) r (-x)

variable {N : Nest} {A B : Launch} {q : ℝ}

theorem matched_wall_atoms (hq : 0 < q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hAB : A.matchesOn N q B) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) :
    (x ≤ 0 → (∑ i ∈ univ.filter (fun i => A.word.xL i = A.wall x), A.word.ρL i) =
      (∑ i ∈ univ.filter (fun i => B.word.xL i = B.wall x), B.word.ρL i)) ∧
    (0 ≤ x → (∑ i ∈ univ.filter (fun i => A.word.xR i = A.wall x), A.word.ρR i) =
      (∑ i ∈ univ.filter (fun i => B.word.xR i = B.wall x), B.word.ρR i)) := by
  constructor
  · intro h
    obtain ⟨he,he'⟩ := matched_left_sums hq hN hA hB hAB hx h
    rw [weight_left,weight_left,he,he']
  · intro h
    obtain ⟨he,he'⟩ := matched_right_sums hq hN hA hB hAB hx h
    rw [weight_right,weight_right,he,he']

end IGBlueprint.Lib.N4_1

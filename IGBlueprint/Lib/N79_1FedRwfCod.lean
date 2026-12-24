import IGBlueprint.Lib.N79_1FedPsdPts
import IGBlueprint.Lib.N19_1RepEnum

/-!
# `RawFlat` of node 79.1: the wall is a measurable function of the wall line
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedRwf

open IGBlueprint IGBlueprint.Lib.N79_1FedPsd

theorem wall_miss (o ρ s : ℝ) (z : ℂ) : MeasurableSet {c : Curve | (wallOf c o ρ ∩ closedBall z s).Nonempty} := by
  have hK : IsClosed (pt '' (closedBall (o : ℂ) ρ ∩ closedBall z s)) :=
    (((isCompact_closedBall _ _).inter (isCompact_closedBall _ _)).image OnePoint.continuous_coe).isClosed
  convert (N19_1Rep.meas_miss hK).compl using 1
  ext c
  rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, Set.not_disjoint_iff]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, h3⟩; exact ⟨_, h2, w, ⟨h1, h3⟩, rfl⟩
  · rintro ⟨_, h2, w, ⟨h1, h3⟩, rfl⟩; exact ⟨w, ⟨h1, h2⟩, h3⟩

theorem code_meas (o ρ : ℝ) : Measurable fun c : Curve => code (wallOf c o ρ) := by
  refine Measurable.of_eval fun n => measurable_of_Iio fun r => ?_
  set z := TopologicalSpace.denseSeq ℂ n
  rcases le_or_gt r 0 with hr | hr
  · convert MeasurableSet.empty using 1
    ext c
    simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
    exact hr.trans infDist_nonneg
  have e : (fun c : Curve => code (wallOf c o ρ) n) ⁻¹' Iio r = {c | (wallOf c o ρ ∩ closedBall (o : ℂ) ρ).Nonempty}ᶜ ∪
      ⋃ m : ℕ, {c | (wallOf c o ρ ∩ closedBall z (r - 1 / ((m : ℝ) + 1))).Nonempty} := by
    ext c
    simp only [mem_preimage, mem_Iio, mem_union, mem_compl_iff, mem_ofPred_eq, mem_iUnion]
    have hi : wallOf c o ρ ∩ closedBall (o : ℂ) ρ = wallOf c o ρ := inter_eq_left.2 fun w hw => hw.1
    rw [hi]
    constructor
    · intro h
      by_cases h0 : (wallOf c o ρ).Nonempty
      · obtain ⟨w, hw, h1⟩ := (infDist_lt_iff h0).1 h
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
        exact Or.inr ⟨m, w, hw, by rw [mem_closedBall, dist_comm]; linarith⟩
      · exact Or.inl h0
    · rintro (h | ⟨m, w, hw, h1⟩)
      · show infDist z (wallOf c o ρ) < r
        rw [not_nonempty_iff_eq_empty.1 h, infDist_empty]; exact hr
      · refine (infDist_le_dist_of_mem hw).trans_lt ?_
        rw [dist_comm]
        have : 0 < 1 / ((m : ℝ) + 1) := by positivity
        linarith [mem_closedBall.1 h1]
  rw [e]
  exact (wall_miss _ _ _ _).compl.union (.iUnion fun m => wall_miss _ _ _ _)

end IGBlueprint.Lib.N79_1FedRwf

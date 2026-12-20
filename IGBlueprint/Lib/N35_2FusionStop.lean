import IGBlueprint.Lib.N35_2Contraction
import IGBlueprint.Lib.N20_1LevelStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint

/-- A nonnegative continuous score detecting exact full fusion. -/
def fusionScore (a : CircleWord) (r : Radial) (t : ℝ≥0) :=
  ∑ i : a.Idx, |r.gap a i t|

theorem fusionScore_zero (a : CircleWord) (r : Radial) (t : ℝ≥0) :
    fusionScore a r t = 0 ↔ ∀ i : a.Idx, r.gap a i t = 0 := by
  unfold fusionScore
  constructor
  · intro h i
    have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (r.gap a j t))).1 h i (mem_univ i)
    exact abs_eq_zero.1 hz
  · intro h
    simp [h]

theorem continuous_fusionScore (a : CircleWord) {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) : Continuous (fusionScore a r) := by
  unfold fusionScore
  exact continuous_finset_sum _ fun i _ => (((hc.2 i.val).add continuous_const).sub hc.1).abs

/-- The time defined by the frozen formula for first full fusion. -/
def fusionStop (a : CircleWord) (r : Radial) : ℝ≥0 := sInf {t | ∀ i : a.Idx, r.gap a i t = 0}

theorem first_fusion (a : CircleWord) {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i))
    (h : ∃ t, ∀ i : a.Idx, r.gap a i t = 0) :
    IsLeast {t | ∀ i : a.Idx, r.gap a i t = 0} (fusionStop a r) := by
  let D := {t | ∀ i : a.Idx, r.gap a i t = 0}
  have he : D = (fusionScore a r) ⁻¹' {0} := by ext t; exact (fusionScore_zero a r t).symm
  have hcl : IsClosed D := he ▸ isClosed_singleton.preimage (continuous_fusionScore a hc)
  exact ⟨hcl.csInf_mem h (OrderBot.bddBelow _),fun t ht => csInf_le (OrderBot.bddBelow _) ht⟩

private theorem observable_score (a : CircleWord) {u t : ℝ≥0} (hu : u ≤ t) :
    Measurable[observed (fun r : Radial => r.past t)] (fun r => fusionScore a r u) := by
  let g (p : Angle × (ℕ → Angle) × ℝ≥0∞) : ℝ :=
    ∑ i : a.Idx, |p.2.1 i.val u+a.offset i-p.1 u|
  have hgm : Measurable g := by
    unfold g
    apply Finset.measurable_sum _
    intro i _
    exact ((((measurable_pi_apply u).comp ((measurable_pi_apply i.val).comp (measurable_fst.comp measurable_snd))).add_const _).sub
      ((measurable_pi_apply u).comp measurable_fst)).abs
  have he : (fun r => fusionScore a r u) = g ∘ fun r => r.past t := by
    funext r
    simp [fusionScore,g,Radial.gap,Radial.past,min_eq_right hu]
  rw [he]
  exact hgm.comp (Measurable.of_comap_le le_rfl)

/-- Once almost-sure finite full fusion is known, its first attainment
time is a stopping rule of the actual radial record. -/
theorem recordStop_fusionStop {P : Measure Radial} (a : CircleWord)
    (hc : ∀ᵐ r ∂P, Continuous r.W ∧ ∀ i, Continuous (r.V i))
    (hf : ∀ᵐ r ∂P, ∃ t, ∀ i : a.Idx, r.gap a i t = 0) :
    RecordStop P Radial.past (fusionStop a) := by
  have hknown (t : ℝ≥0) : Known P (observed fun r : Radial => r.past t) {r | fusionStop a r ≤ t} := by
    let E := {r : Radial | ∀ n : ℕ, ∃ q : ℚ,
      |fusionScore a r (min t (max 0 ((q:ℝ).toNNReal)))| ≤ 1/((n:ℝ)+1)}
    refine ⟨E,?_,?_⟩
    · have he : E = ⋂ n : ℕ, ⋃ q : ℚ, {r : Radial |
          |fusionScore a r (min t (max 0 ((q:ℝ).toNNReal)))| ≤ 1/((n:ℝ)+1)} := by
        ext r
        simp [E]
      rw [he]
      letI : MeasurableSpace Radial := observed fun r : Radial => r.past t
      exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q =>
        measurableSet_le (observable_score a (min_le_left t (max 0 ((q:ℝ).toNNReal)))).abs measurable_const
    · filter_upwards [hc,hf] with r hr he
      have hmin := first_fusion a hr he
      have hvisit : fusionStop a r ≤ t ↔ ∃ u ∈ Icc (0:ℝ≥0) t, fusionScore a r u = 0 := by
        constructor
        · intro h
          exact ⟨fusionStop a r,⟨zero_le,h⟩,(fusionScore_zero a r _).2 hmin.1⟩
        · rintro ⟨u,hu,hz⟩
          exact (hmin.2 ((fusionScore_zero a r u).1 hz)).trans hu.2
      refine hvisit.trans ?_
      have hh := IGBlueprint.Lib.N20_1.exists_visit_iff_samples (continuous_fusionScore a hr) (show (0:ℝ≥0) ≤ t from zero_le) 0
      change (∃ u ∈ Icc 0 t, fusionScore a r u = 0) ↔ ∀ n : ℕ, ∃ q : ℚ,
        |fusionScore a r (min t (max 0 ((q:ℝ).toNNReal)))-0| ≤ 1/((n:ℝ)+1) at hh
      change (∃ u ∈ Icc 0 t, fusionScore a r u = 0) ↔ ∀ n : ℕ, ∃ q : ℚ,
        |fusionScore a r (min t (max 0 ((q:ℝ).toNNReal)))| ≤ 1/((n:ℝ)+1)
      simpa only [sub_zero] using hh
  refine ⟨?_,hknown⟩
  have hnull (t : ℝ≥0) : NullMeasurableSet {r | fusionStop a r ≤ t} P := by
    obtain ⟨E,hE,he⟩ := hknown t
    exact ⟨E,(IGBlueprint.Lib.N20_1Z.measurable_past t).comap_le E hE,he.mono fun _ h => propext h⟩
  have h := measurable_of_Iic (δ := NullMeasurableSpace Radial P) (f := fusionStop a) hnull
  exact (show NullMeasurable (fusionStop a) P from fun E hE => h hE).aemeasurable

end IGBlueprint.Lib.N35_2

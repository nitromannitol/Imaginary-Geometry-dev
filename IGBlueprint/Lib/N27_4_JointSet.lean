import IGBlueprint.Lib.N27_4_HistRead
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4WindowChartMeas
import IGBlueprint.Lib.N5_2InverseLift
import IGBlueprint.Lib.N29_2ChartPullback

/-! The union of two slits is a random compact set with an observable hull (Node 27.4, card 143). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def jointSet (a b : Stage) (s t : ℝ≥0) : Set ℂ :=
  Restart.prefixSet a.η s b.η t

theorem jointSet_data {Ω : Type} [MeasurableSpace Ω] {a b : Ω → Stage}
    (ha : Measurable a) (hb : Measurable b)
    (hA : ∀ x, InnerStage (a x)) (hB : ∀ x, InnerStage (b x)) (s t : ℝ≥0) :
    let K := fun x => jointSet (a x) (b x) s t
    Restart.IsDyadicHitMeasurable K ∧ (∀ x, IsCompact (K x)) ∧
    (∀ x, IsPreconnected (K x ∪ Restart.lowerHalf)) ∧
    (∀ x, IsHPHull (fillH (K x))) := by
  intro K
  have ca : ∀ x, Continuous (a x).η := fun x => N2_5.continuous_eta_of_generated (hA x).1
  have cb : ∀ x, Continuous (b x).η := fun x => N2_5.continuous_eta_of_generated (hB x).1
  have za : ∀ x, ((a x).η 0).im = 0 := fun x => by rw [(hA x).1.1.1, Complex.zero_im]
  have zb : ∀ x, ((b x).η 0).im = 0 := fun x => by rw [(hB x).1.1.1, Complex.zero_im]
  refine ⟨?_, fun x => (isCompact_Icc.image (ca x)).union (isCompact_Icc.image (cb x)),
    fun x => InteractingSLE.isPreconnected_union_lowerHalf
      ((isPreconnected_Icc.image _ (ca x).continuousOn).union ((a x).η 0)
        ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩ (za x).le (convex_halfSpace_im_le 0).isPreconnected)
      ((isPreconnected_Icc.image _ (cb x).continuousOn).union ((b x).η 0)
        ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩ (zb x).le (convex_halfSpace_im_le 0).isPreconnected),
    fun x => Restart.isHPHull_fillH_prefixSet (ca x).continuousOn (cb x).continuousOn (za x) (zb x)⟩
  intro n k
  have h1 := measurableSet_path_hits (η := fun x => (a x).η) (T := fun _ => s) ca
    (fun r => (PathMeasurable.measurable_eta_at r).comp ha) measurable_const
    (Restart.isCompact_dyadicSquare n k)
  have h2 := measurableSet_path_hits (η := fun x => (b x).η) (T := fun _ => t) cb
    (fun r => (PathMeasurable.measurable_eta_at r).comp hb) measurable_const
    (Restart.isCompact_dyadicSquare n k)
  have e : {x | (Restart.dyadicSquare n k ∩ K x).Nonempty} =
      {x | ((a x).η '' Icc 0 s ∩ Restart.dyadicSquare n k).Nonempty} ∪
        {x | ((b x).η '' Icc 0 t ∩ Restart.dyadicSquare n k).Nonempty} := by
    ext x
    constructor
    · rintro ⟨z, hz, h3 | h3⟩
      · exact Or.inl ⟨z, h3, hz⟩
      · exact Or.inr ⟨z, h3, hz⟩
    · rintro (⟨z, h3, hz⟩ | ⟨z, h3, hz⟩)
      · exact ⟨z, hz, Or.inl h3⟩
      · exact ⟨z, hz, Or.inr h3⟩
  rw [e]
  exact h1.union h2

end IGBlueprint.Lib.N27_4

import IGBlueprint.Lib.N27_4_FirstZero
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 27.4: the distance to a random image of a fixed set is measurable
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem measurable_infDist_image {Ω : Type} [MeasurableSpace Ω] {C : Set ℂ}
    {f : Ω → ℂ → ℂ} (hm : ∀ x ∈ C, Measurable fun ω => f ω x)
    (hc : ∀ ω, ContinuousOn (f ω) C) {y : Ω → ℂ} (hy : Measurable y) :
    Measurable fun ω => infDist (y ω) (f ω '' C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp only [image_empty, infDist_empty]
    exact measurable_const
  haveI : Nonempty C := hne.to_subtype
  let d : ℕ → C := TopologicalSpace.denseSeq C
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq C
  have hbdd : ∀ ω, BddBelow (range fun n => dist (y ω) (f ω (d n))) := fun ω =>
    ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  have heq : (fun ω => infDist (y ω) (f ω '' C)) = fun ω => ⨅ n, dist (y ω) (f ω (d n)) := by
    funext ω
    refine le_antisymm (le_ciInf fun n => infDist_le_dist_of_mem ⟨d n, (d n).2, rfl⟩) ?_
    refine (le_infDist (hne.image _)).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hcl : IsClosed {z : C | ⨅ n, dist (y ω) (f ω (d n)) ≤ dist (y ω) (f ω z)} :=
      isClosed_le continuous_const
        (continuous_const.dist (continuousOn_iff_continuous_domRestrict.1 (hc ω)))
    have hall : ∀ z : C, z ∈ {z : C | ⨅ n, dist (y ω) (f ω (d n)) ≤ dist (y ω) (f ω z)} :=
      isClosed_property hd hcl fun n => ciInf_le (hbdd ω) n
    exact hall ⟨x, hx⟩
  rw [heq]
  exact Measurable.iInf fun n => hy.dist (hm _ (d n).2)

end IGBlueprint.Lib.N27_4

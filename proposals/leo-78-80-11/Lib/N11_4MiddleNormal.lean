import IGBlueprint.Lib.S2_N11_4MiddleAlt
import IGBlueprint.Lib.S2_N11_4NormalChart

/-!
# Node 11.4: the chart of the alternative chord from the geometry of the record

The chart of `exists_midChart` is the normal chart at every record for which the region cut out is
locally connected at the recorded tip and at the two ends, and has a chart from the tip to the other
end which takes the first end on the positive reals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4BorelChart

/-- The region of the alternative chord, seen from the box at the other end. -/
def midU (J₀ J₁ : Junction) (κ : Shape) (R : Curve) (z : MidRec) : Set Sph :=
  region (midK J₀ J₁ κ R z) (midBasePoint J₁ κ)

theorem midU_subset (J₀ J₁ : Junction) (κ : Shape) (R : Curve) (z : MidRec) :
    midU J₀ J₁ κ R z ⊆ half := by
  refine (connectedComponentIn_subset _ _).trans fun q hq => ?_
  by_contra h
  exact hq (Or.inl (Or.inl h))

/-- What the record has to satisfy. -/
structure MidGeom (J₀ J₁ : Junction) (κ : Shape) (R : Curve) (z : MidRec) : Prop where
  tip : LocalAt (midU J₀ J₁ κ R z) (midTip J₀ J₁ κ z)
  first : LocalAt (midU J₀ J₁ κ R z) (J₀.e.turn (pt 0))
  other : LocalAt (midU J₀ J₁ κ R z) (J₁.e.turn (pt 0))
  chart : ∃ f : SphereMap, ∃ r : ℝ, 0 < r ∧ Extended f half (midU J₀ J₁ κ R z) ∧
    f (pt 0) = midTip J₀ J₁ κ z ∧ f pole = J₁.e.turn (pt 0) ∧ f (pt r) = J₀.e.turn (pt 0)

theorem exists_midNormal (J₀ J₁ : Junction) (κ : Shape) (R : Curve)
    (hB : (J₀.box κ).F.box.valid) :
    ∃ Φ : MidRec → SphereMap, (Measurable fun x : MidRec × Sph => Φ x.1 x.2) ∧
      ∀ z, MidGeom J₀ J₁ κ R z →
        Normal (midU J₀ J₁ κ R z) (midTip J₀ J₁ κ z) (J₀.e.turn (pt 0)) (J₁.e.turn (pt 0))
          (Φ z) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_midChart J₀ J₁ κ R hB
  refine ⟨Φ, hΦ, fun z hz => h z ?_ fun f g hf hg => ?_⟩
  · obtain ⟨f, r, hr, hf, h0, hp, h1⟩ := hz.chart
    exact exists_normal hf h0 hp hr h1
  · exact normal_unique (midU_subset J₀ J₁ κ R z) hf hg hz.tip hz.first hz.other

end Lib.N11_4F
end IGBlueprint

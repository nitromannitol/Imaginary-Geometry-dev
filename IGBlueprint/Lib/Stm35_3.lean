import IGBlueprint.S35TargetsData

/-!
# The statement of node 35.3

It is written here as a proposition, so that the modules of its proof do not import the statement file.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- 35.3 -/
def n35_3 : Prop := ∀ (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y),
    FieldGraph K w (graphPath K w) ∧
    (∀ u ∈ H, interiorGraph K w u ∧
      (∀ᵐ h ∂w.field K, let r := radialTarget K w u h
        Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) ∧
        (K < 8 → r.fuses (w.circular K u)))) ∧
    (∀ e, e ≠ 0 → boundaryGraph K w e) ∧
    ∀ v ∈ closure half, ∀ u ∈ closure half, u ≠ v →
      ∀ᵐ h ∂w.field K, agreeToSplit U (f v) (f u)
        ((targetBranch K w v h).map f) ((targetBranch K w u h).map f)

end IGBlueprint.Lib.Stm

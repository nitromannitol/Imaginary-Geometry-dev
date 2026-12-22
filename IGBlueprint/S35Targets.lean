import IGBlueprint.S35TargetsData
import IGBlueprint.Lib.N35_3Fin
import IGBlueprint.Lib.N35_4Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 35.3. Both geometric zero marks are included in Word.circular.
f is allowed to have infinity on either side of its boundary. -/
theorem n35_3 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    FieldGraph K w (graphPath K w) ∧
    (∀ u ∈ H, interiorGraph K w u ∧
      (∀ᵐ h ∂w.field K, let r := radialTarget K w u h
        Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) ∧
        (K < 8 → r.fuses (w.circular K u)))) ∧
    (∀ e, e ≠ 0 → boundaryGraph K w e) ∧
    ∀ v ∈ closure half, ∀ u ∈ closure half, u ≠ v →
      ∀ᵐ h ∂w.field K, agreeToSplit U (f v) (f u)
        ((targetBranch K w v h).map f) ((targetBranch K w u h).map f) := by
  exact Lib.N35_3.n35_3 K w hK hw U x y f hf

/-- 35.4. Stage.path includes the threshold value. Zero area is
claimed in the original open domain, even for a thick boundary. -/
theorem n35_4 (q : ℝ) (hl : 0 < q) (hu : q < 8) :
    (∀ w : Word, w.ordered →
      (∀ z ∈ H, ∀ᵐ c ∂chordal q w, pt z ∉ c.trace) ∧
      ∀ᵐ c ∂chordal q w, volume c.finiteTrace = 0) ∧
    ∀ (a : CircleWord) (b : ℝ), a.legal → -2 < a.total →
      let P := radial q (b/Real.sqrt q) a
      (∀ z ∈ D, z ≠ 0 → ∀ᵐ r ∂P, pt z ∉ r.path.trace) ∧
      ∀ᵐ r ∂P, volume r.path.finiteTrace = 0 := by
  exact Lib.N35_4Fin.n35_4 q hl hu

end IGBlueprint

import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N6_1Geom

/-!
# Node 6.1: the stopped law read off any evolution

* `chordal_eq_of_evolves`: the chordal law of `u` is the image by `pathOf` of the killed-drive law
  of any evolution of `u`;
* `stopped_eq_map`: hence the stopped law is the image of the stopped paths;
* `ae_driveOf_eq`: the frozen drive of an evolution agrees with it before the lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint IGBlueprint.Lib.StageLaw IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N61_1

variable {q : ℝ} {u : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Drive} {B : ℝ≥0 → Ω → ℝ}

/-- **The chordal law from any evolution.** -/
theorem chordal_eq_of_evolves (hq : 0 < q) (hu : u.ordered) (h : Evolves q u P F X B) :
    chordal q u = (P.map fun ω => (X ω).killed u).map pathOf := by
  have hS : IsStageLaw q u (stageLaw q u) := Classical.epsilon_spec (exists_isStageLaw hq hu)
  obtain ⟨e, X', F', B', h', E⟩ := map_path_eq hq hS (aemeasurable_path hq hu)
  show (stageLaw q u).map Stage.path = _
  rw [E, N2_1.law_eq hq hu h' h]

/-- **The stopped law from any evolution.** -/
theorem stopped_eq_map (hq : 0 < q) (hu : u.ordered) (h : Evolves q u P F X B) (L : Boxes) :
    L.stopped q u = P.map fun ω => (pathOf ((X ω).killed u)).through L.union := by
  have hk := N2_1.aemeasurable_killed hq h
  have hth := N6_1C.measurable_through (isClosed_union L)
  unfold Boxes.stopped
  rw [chordal_eq_of_evolves hq hu h,
    AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable hk,
    AEMeasurable.map_map_of_aemeasurable hth.aemeasurable (measurable_pathOf.comp_aemeasurable hk)]
  rfl

/-- **The frozen drive agrees with the evolution before the lifetime.** -/
theorem ae_driveOf_eq (hq : 0 < q) [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin u.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin u.right.length → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution q u.xL u.xR u.ρL u.ρR P F W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → (driveOf u W VL VR ζ ω).W t = W t ω ∧
      (∀ i, (driveOf u W VL VR ζ ω).left u i t = VL i t ω) ∧
      ∀ j, (driveOf u W VL VR ζ ω).right u j t = VR j t ω := by
  filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hq]
    with ω hp hl
  exact (mkDrive_good hp fun x hx hT => by
    obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
    exact ⟨a, b, c, hh⟩).2.2

end IGBlueprint.Lib.N6_1

import IGBlueprint.Lib.StageLaw

/-! Every coordinate of the stopped killed driving record is measurable
for its actual natural filtration. The same construction applies to the
driver and all force-point coordinates. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1KilledPrefix

open InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {nL nR : ℕ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- A Borel projection of the driving value, killed at the lifetime and
stopped at the fixed observation time, is measurable for the stopped
killed-driving sigma field. -/
theorem measurable_killed_prefix (t : ℝ≥0)
    {F : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) → ℝ} (hF : Measurable F) :
    Measurable[killedDrivingSigma W VL VR ζ t]
      (fun ω (s : ℝ≥0) => if ((min s t:ℝ≥0):ℝ≥0∞) < ζ ω then
        F (W (min s t) ω,fun i => VL i (min s t) ω,fun j => VR j (min s t) ω) else 0) := by
  refine @measurable_pi_iff Ω ℝ≥0 (fun _ => ℝ) (killedDrivingSigma W VL VR ζ t) _ _
    |>.2 fun s => ?_
  intro B hB
  let r := min s t
  have hr : r ≤ t := min_le_right _ _
  have hA : MeasurableSet[killedDrivingSigma W VL VR ζ t]
      {ω | (r:ℝ≥0∞) < ζ ω ∧ F (W r ω,fun i => VL i r ω,fun j => VR j r ω) ∈ B} :=
    MeasurableSpace.measurableSet_generateFrom ⟨r,hr,F ⁻¹' B,hF hB,rfl⟩
  have hL : MeasurableSet[killedDrivingSigma W VL VR ζ t] {ω | (r:ℝ≥0∞) < ζ ω} :=
    MeasurableSpace.measurableSet_generateFrom ⟨r,hr,univ,MeasurableSet.univ,by ext; simp⟩
  have hE : {ω | (if (r:ℝ≥0∞) < ζ ω then
      F (W r ω,fun i => VL i r ω,fun j => VR j r ω) else 0) ∈ B} =
      {ω | (r:ℝ≥0∞) < ζ ω ∧ F (W r ω,fun i => VL i r ω,fun j => VR j r ω) ∈ B} ∪
        ({ω | (r:ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (0:ℝ) ∈ B}) := by
    ext ω
    by_cases h : (r:ℝ≥0∞) < ζ ω <;> simp [h]
  change MeasurableSet[killedDrivingSigma W VL VR ζ t] {ω | (if (r:ℝ≥0∞) < ζ ω then
    F (W r ω,fun i => VL i r ω,fun j => VR j r ω) else 0) ∈ B}
  rw [hE]
  exact hA.union (hL.compl.inter (MeasurableSet.const _))

end IGBlueprint.Lib.N42_1KilledPrefix

#print axioms IGBlueprint.Lib.N42_1KilledPrefix.measurable_killed_prefix

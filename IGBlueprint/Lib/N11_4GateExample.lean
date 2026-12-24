import IGBlueprint.Lib.N11_4CupBeyond
import IGBlueprint.Lib.N11_4CupMass
import IGBlueprint.Lib.N11_4CupFront
import IGBlueprint.Lib.N11_2Fin

/-! Node 11.3 with the gate clause of free length (`Lib/N11_4GateDefs`) has an example with a front of
positive mass: the hypotheses of 11.3 and `departureW` hold together for one box, the crossing measure
`F.base k` of that box is not zero, and the departure front has positive mass under the true stage
`A.before.d`. The tube input is 11.2 (`N11_2Fin.n11_2`). -/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Real

namespace IGBlueprint.Lib.N11_4

/-- The clauses of the example, for any compact set of crossings. -/
theorem gate_of {η : ℝ} (he : Eta η) {K : Set Curve} (hKc : compactCurves K)
    (hK : ∀ c ∈ K, (cupData η K).box.across c) (r : Side → ℝ) (hr : ∀ s, -2 < r s) :
    ∃ (B δ : ℝ), 0 < B ∧ 0 < δ ∧
      (cupData η K).valid 2 1 ∧ (cupData η K).fixed.launch ∉ (cupData η K).box.w ∧
      departureW (cupData η K) (exA η r) r 2 B δ 1 := by
  obtain ⟨δ1, hδ1, -, hch⟩ := changes_cup he hK
  obtain ⟨δ2, hδ2, hsm⟩ := small_beyond he hKc hK
  set δ := min (min (η / 16 / π) κback) (min δ1 δ2) with hδ
  have h1 : 0 < η / 16 / π := by
    have := he.pos
    positivity
  have hd : Delta δ η := ⟨lt_min (lt_min h1 κback_pos) (lt_min hδ1 hδ2),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  have hd1 : δ ≤ δ1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ ≤ δ2 := (min_le_right _ _).trans (min_le_right _ _)
  set B := |r .left| + |r .right| + 1 with hBdef
  have hB : ∀ s, |r s| ≤ B := fun s => by
    have h2 := abs_nonneg (r .left)
    have h3 := abs_nonneg (r .right)
    cases s <;> linarith
  have hB0 : 0 < B := by positivity
  obtain ⟨hv, hw⟩ := cupData_valid he hKc hK (N := 2) one_le_two (H := 1) le_rfl
  exact ⟨B, δ, hB0, hd.pos, hv, hw,
    validW_A he hd hr le_rfl hB, bands_A he le_rfl, shields_A he hK, rfl,
    hch δ hd.pos hd1 r, fun c hc _ => hsm δ hd.pos hd2 r c hc,
    exE r, validW_E he hd le_rfl hB, bands_E le_rfl, rfl, rfl, shields_E he hK⟩

/-- **The example**, with all weights zero: the hypotheses of 11.3 with the new clause hold, the
crossing measure is not zero, and the departure front has positive mass under the true stage. -/
theorem gate_example {η : ℝ} (he : Eta η) {k : ℝ} (hk : ordinary k) :
    ∃ (K : Set Curve) (N : ℕ) (B δ H : ℝ) (A : Comparison 1), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      (cupData η K).valid N H ∧ (cupData η K).fixed.launch ∉ (cupData η K).box.w ∧
      departureW (cupData η K) A (fun _ => 0) N B δ H ∧ 0 < (cupData η K).base k univ ∧
      0 < (A.before.d.law k) (cupData η K).startEvent := by
  obtain ⟨K, hKc, hK, hbase, hfront⟩ := example_crossings N11_2Fin.n11_2 he hk
  obtain ⟨B, δ, hB, hδ, hv, hw, hdep⟩ := gate_of he hKc hK (fun _ => 0) (fun _ => by norm_num)
  exact ⟨K, 2, B, δ, 1, exA η (fun _ => 0), hB, hδ, one_pos, hv, hw, hdep, hbase, hfront⟩

end IGBlueprint.Lib.N11_4

#print axioms IGBlueprint.Lib.N11_4.gate_example

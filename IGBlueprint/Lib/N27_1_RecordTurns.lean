import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N27_1_AllTurns
import IGBlueprint.Lib.N27_1_CutMarginal

/-! 27.1: a full cut event holds for every turn of the record. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem RecordTurns (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side) (i : ℕ) (s : ℝ)
    {P : ℝ × PlaneRay → Prop} (h : ∀ᵐ r ∂(wallLaw k e).map (wallCut i s), P r) :
    ∀ᵐ x ∂wallLaw k e, ∀ j : ℤ, P (turnRecord (wallCut i s x) j) := by

  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have hex := exhausts_exhauster h22 hp hU
  have hcm := CutMarginal h22 hk e i s
  obtain ⟨hG, hmap⟩ := hcm
  rw [hmap] at h
  have h1 := ae_of_ae_map hG h
  have hun : N26_1.ExitUniquePremise (Seed.flow k 0 0) WallU (fun _ => e.sign * lam k) :=
    fun V hV => ((h22 _ _ _ hp hU).1 V hV).1
  have h2 := AllTurns hp hU (hex.1 i).1 (hex.1 (i+1)).1 (hex.1 i).2 hun
    (P := fun b => P (cutAtLevel i s b)) h1
  have h3 : ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) (fun _ => e.sign * lam k) (exhauster WallU i) WallU,
      ∀ j : ℤ, P (turnRecord (cutAtLevel i s x.1) j) := by
    filter_upwards [h2] with x hx j
    have e1 : cutAtLevel i s (x.1.addIndex j) = turnRecord (cutAtLevel i s x.1) j := by
      simp only [cutAtLevel, turnRecord, N26_1.addIndex_exitTime, N26_1.addIndex_absolute]
    rw [← e1]
    exact hx j
  have hl := hasLawOn_maximal h22 hp hU i
  rw [← hl.2] at h3
  exact ae_of_ae_map hl.1 h3

end IGBlueprint.Lib.N27_1

import IGBlueprint.Lib.N20_0Restart
import IGBlueprint.Lib.N20_0LawUnique

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS RadTransfer

/-- The product of two independent Wiener paths and the angular Haar seed,
pushed through its measurable generated entrance construction, has the frozen
plane law. -/
theorem entranceRay_planeLaw {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {W : Measure CPath} [IsProbabilityMeasure W] (hB : IsBrownianReal canonBM0 W)
    (hW₀ : ∀ᵐ b ∂W, b.1 0 = 0) {R : EntranceSample → PlaneRay} (hm : Measurable R)
    (hc : ∀ p, R p ∈ planeCont)
    (he : R =ᵐ[((W.prod W).prod circleAngleLaw)] rawEntranceRay q ρ μ)
    (hg : ∀ᵐ a ∂(((W.prod W).prod circleAngleLaw).map R), a.generated ∧ Continuous a.X ∧ a.U 0 = fracTurn (a.U 0)) :
    PlaneLaw q ρ μ (((W.prod W).prod circleAngleLaw).map R) := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let Q := (W.prod W).prod circleAngleLaw
  let P := Q.map R
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hRg : ∀ᵐ p ∂Q, (R p).generated :=
    (ae_of_ae_map hm.aemeasurable hg).mono fun _ h => h.1
  refine ⟨hP, hg, fun s => ⟨entranceRay_viewedAt_law hq hρ hB hW₀ hm he (hg.mono fun _ h => ⟨h.1,h.2.1⟩) s,
    entranceRay_phase_gap_law hq hρ hB hm he s, ?_⟩⟩
  have hstop : RecordStop P PlaneRay.past (fun _ => s) := by
    refine ⟨measurable_const.aemeasurable, fun t => ?_⟩
    by_cases h : s ≤ t
    · exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => by simp [h]⟩
    · exact ⟨∅, @MeasurableSet.empty PlaneRay (observed fun a : PlaneRay => a.past t), ae_of_all _ fun _ => by simp [h]⟩
  exact entranceRestart_boundedBelow hq hρ hB hm hc he hRg measurable_const hstop s (fun _ => le_rfl)

theorem exists_planeLaw {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) : ∃ P, PlaneLaw q ρ μ P := by
  obtain ⟨W, hWp, hB, hW₀⟩ := exists_wiener
  letI : IsProbabilityMeasure W := hWp
  obtain ⟨R, hm, hc, he, -, hg⟩ := exists_entranceRay_version (μ := μ) hq hρ hB hW₀
  exact ⟨_, entranceRay_planeLaw hq hρ hB hW₀ hm hc he hg⟩

theorem existsUnique_planeLaw {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) : ∃! P, PlaneLaw q ρ μ P := by
  obtain ⟨P, hP⟩ := exists_planeLaw (μ := μ) hq hρ
  exact ⟨P, hP, fun Q hQ => planeLaw_unique hq hρ hQ hP⟩

end IGBlueprint.Lib.N20_0

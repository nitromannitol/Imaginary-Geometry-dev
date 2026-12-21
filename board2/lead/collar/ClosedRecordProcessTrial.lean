import IGBlueprint.Lib.N4_1FiniteRecordStop
import InteractingSLE.Spec.Restart.StoppedK2ClauseFrz
import IGBlueprint.Lib.OnGood

/-! On the full-measure good sample space, the actual finite closed
record is adapted at every deterministic time, including at killing. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Restart.StoppedK2
namespace IGBlueprint.Lib.N4_1

theorem closed_record_process {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ} {ζ σ : Ω → ℝ≥0∞}
    (hY : AdaptedBefore F ζ Y) (hσ : IsStoppingTime F σ)
    (hle : ∀ ω, σ ω≤ζ ω) (hpos : ∀ ω, 0<σ ω) (hfin : ∀ ω, σ ω≠⊤)
    (hYc : ∀ ω, Continuous (Y · ω)) :
    let T := fun ω => (σ ω).toNNReal
    let W := fun t ω => Y (min t (T ω)) ω
    IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)) ∧ (∀ ω, 0<T ω) ∧
    Adapted F W ∧ (∀ ω, Continuous (W · ω)) := by
  intro T W
  have hσ' : AdaptedBefore F σ Y := by
    intro t A hA
    have hS : MeasurableSet[F t] {ω | (t:ℝ≥0∞)<σ ω} := by
      have he : {ω | (t:ℝ≥0∞)<σ ω} = {ω | σ ω≤(t:ℝ≥0∞)}ᶜ := by
        ext ω
        simp
      rw [he]
      exact (hσ t).compl
    have he : {ω | (t:ℝ≥0∞)<σ ω ∧ Y t ω∈A} =
        {ω | (t:ℝ≥0∞)<σ ω} ∩ {ω | (t:ℝ≥0∞)<ζ ω ∧ Y t ω∈A} := by
      ext ω
      simp only [mem_setOf_eq,mem_inter_iff]
      exact ⟨fun h => ⟨h.1,h.1.trans_le (hle ω),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [he]
    exact hS.inter (hY t A hA)
  have hW : W=frz σ Y := by
    funext t ω
    exact (frz_eq_min (hpos ω) (hfin ω) (hYc ω).continuousOn t).symm
  refine ⟨?_,fun ω => ENNReal.toNNReal_pos (hpos ω).ne' (hfin ω),?_,?_⟩
  · intro t
    have he : {ω | (T ω:WithTop ℝ≥0)≤t}={ω | σ ω≤(t:ℝ≥0∞)} := by
      ext ω
      rw [mem_setOf_eq,mem_setOf_eq,WithTop.coe_le_coe,←ENNReal.coe_le_coe,ENNReal.coe_toNNReal (hfin ω)]
    rw [he]
    exact hσ t
  · rw [hW]
    exact measurable_frz hσ'
  · intro ω
    exact (hYc ω).comp (continuous_id.min continuous_const)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.closed_record_process

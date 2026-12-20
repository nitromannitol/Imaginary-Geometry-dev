import IGBlueprint.Lib.N21_2TurnGeometry
import IGBlueprint.Lib.N21_1PairRecordCode

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

theorem measurable_radial_past (t : ℝ≥0) : Measurable (fun r : Radial=>r.past t) :=
  (Measurable.of_eval fun s=>RadTransfer.measurable_W (min t s)).prodMk
    ((Measurable.of_eval fun i=>Measurable.of_eval fun s=>RadTransfer.measurable_V i (min t s)).prodMk
      (Measurable.ite (measurableSet_le RadTransfer.measurable_obs.snd.snd.fst measurable_const)
        RadTransfer.measurable_obs.snd.snd.fst measurable_const))

theorem measurable_radial_record_reciprocal (w v ρ : ℝ) (t : ℝ≥0) :
    Measurable (fun r : Radial=>r.record (CircleWord.reciprocal w v ρ) t) := by
  simp only [Radial.record,reciprocal_eq,atCut_sw,← reciprocal_eq]
  exact measurable_const.prodMk ((measurable_radial_past t).prodMk
    ((measurable_reciprocal ρ).comp ((RadTransfer.measurable_W t).prodMk (RadTransfer.measurable_V 0 t))))

theorem radialRecordStop_const (P : Measure Radial) (t : ℝ≥0) :
    RecordStop P Radial.past (fun _=>t) := by
  refine ⟨aemeasurable_const,fun s=>?_⟩
  by_cases h : t ≤ s
  · exact ⟨univ, @MeasurableSet.univ Radial (observed fun ω : Radial=>ω.past s),ae_of_all _ fun ω=>by simp [h]⟩
  · exact ⟨∅, @MeasurableSet.empty Radial (observed fun ω : Radial=>ω.past s),ae_of_all _ fun ω=>by simp [h]⟩

theorem ae_reciprocal_cont_live (p : Seed) (hp : p.good) {w v : ℝ}
    (h : w-v∈Icc 0 (2*π)) :
    ∀ᵐ r∂radial p.q (-p.μ) (CircleWord.reciprocal w v p.ρ),r∈RadTransfer.Cont ∧ r.life=⊤ := by
  obtain ⟨E,F,X,B,hSDE,hLaw⟩ := radialLaw_reciprocal p hp h
  rw [← hLaw.2]
  apply (ae_map_iff hSDE.2.1.aemeasurable (RadTransfer.measurableSet_cont.inter
    (measurableSet_eq_fun RadTransfer.measurable_obs.snd.snd.fst measurable_const))).2
  filter_upwards [hSDE.2.2.2.2] with x hx
  exact ⟨(⟨hx.1.1,hx.1.2.1⟩ : (X x)∈RadTransfer.Cont), life_eq_top_of_solves_sw hp.2 hx⟩

end IGBlueprint.Lib.N21_2

import IGBlueprint.Lib.N4_6Ver
import IGBlueprint.Lib.N2_8Transfer
import InteractingSLE.Spec.Restart.RetLeafTraceBorel

/-! A Borel generating-stage carrier for conditional kernel transfer, formulated
using the continuous-stage observation and the measurable trace reader. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6Gen

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.PathMeasurable

/-- Continuous stages with the correct initial driver and a good trace. -/
def Base : Set Stage := {a | a ∈ ContStage ∧ a.W 0 = 0 ∧ a ∈ good}

theorem measurableSet_base : MeasurableSet Base :=
  measurableSet_contStage.inter ((measurableSet_eq_fun ((measurable_drive_W_at 0).comp measurable_toDrive)
    measurable_const).inter measurableSet_good)

/-- The continuous stage is generating and is recovered from its own driver. -/
def Gen : Set Stage := {a | a ∈ Base ∧ IsGeneratingTrace a.W a.life a.η ∧ a.η = StageLaw.ctrace a.toDrive}

theorem measurableSet_gen : MeasurableSet Gen := by
  have hm : MeasurableSet {a : Base | IsGeneratingTrace a.1.W a.1.life a.1.η} :=
    InteractingSLE.Restart.RetLeaf.measurableSet_isGeneratingTrace
      (fun t => ((measurable_drive_W_at t).comp measurable_toDrive).comp measurable_subtype_coe)
      (fun a => a.2.1.1) (fun a => a.2.2.1)
      (measurable_life.comp measurable_subtype_coe)
      (fun t => (measurable_eta_at t).comp measurable_subtype_coe) (fun a => a.2.1.2.2)
  have hcm : Measurable fun a : Stage => StageLaw.ctrace a.toDrive :=
    measurable_ctrace_comp (measurable_pi_iff.2 fun t => (measurable_drive_W_at t).comp measurable_toDrive)
      measurable_life
  have hEq : MeasurableSet {a : Base | a.1.η = StageLaw.ctrace a.1.toDrive} := by
    have he : {a : Base | a.1.η = StageLaw.ctrace a.1.toDrive} =
        ⋂ n : ℕ, {a : Base | a.1.η (tq n) = StageLaw.ctrace a.1.toDrive (tq n)} := by
      ext a
      simp only [mem_setOf_eq,mem_iInter]
      exact ⟨fun h n => congrFun h _,fun h => eq_of_dense a.2.1.2.2 (StageLaw.continuous_creg _) h⟩
    rw [he]
    exact MeasurableSet.iInter fun n => measurableSet_eq_fun
      ((measurable_eta_at _).comp measurable_subtype_coe)
      (((measurable_pi_apply _).comp hcm).comp measurable_subtype_coe)
  have hset : Gen = (Subtype.val : Base → Stage) ''
      ({a : Base | IsGeneratingTrace a.1.W a.1.life a.1.η} ∩
        {a : Base | a.1.η = StageLaw.ctrace a.1.toDrive}) := by
    ext a
    constructor
    · rintro ⟨ha,hg,hc⟩
      exact ⟨⟨a,ha⟩,⟨hg,hc⟩,rfl⟩
    · rintro ⟨b,⟨hg,hc⟩,rfl⟩
      exact ⟨b.2,hg,hc⟩
  rw [hset]
  exact (MeasurableEmbedding.subtype_coe measurableSet_base).measurableSet_image.2 (hm.inter hEq)

/-- The carrier implies the exact generated predicate, including the stopped
terminal behaviour and the infinite-lifetime limit. -/
theorem generated_of_mem {a : Stage} (ha : a ∈ Gen) : a.generated := by
  have hg := StageLaw.generated_ctrace ha.2.1 ha.1.1.1 ha.1.2.1 (fun htop => by
    have ht := tendsto_of_good ha.1.2.2
    rw [Stage.endPoint,if_pos htop] at ht
    exact N2_8Transfer.tendsto_norm_of_pole ht)
  obtain ⟨d,η⟩ := a
  have he : η = StageLaw.ctrace d := ha.2.2
  rw [he]
  exact hg

/-- Every regular generated stage with its correct driver belongs to the carrier. -/
theorem mem_gen_of_regular {w : Word} {a : Stage} (ha : Regular w a) : a ∈ Gen := by
  exact ⟨⟨⟨ha.1.1,ha.1.2.1,N2_5.continuous_eta_of_generated ha.2.1⟩,ha.2.2.1,
    good_of_generated ha.2.1⟩,ha.2.1.1,(ctrace_eq ha).symm⟩

/-- Coupled laws are carried by the Borel generating-stage set. -/
theorem ae_gen_of_coupled {q : ℝ} {w : Word} {μ : Measure (Stage × HField)}
    (hμ : IsCoupledLaw q w μ) : ∀ᵐ p ∂μ, p.1 ∈ Gen := by
  obtain ⟨e,X,h,⟨-,⟨F,B,hC⟩,hfg⟩,hm,hmap⟩ := hμ
  rw [← hmap,ae_map_iff hm (measurableSet_gen.preimage measurable_fst)]
  filter_upwards [hfg,hC.2.1.1.2.2.2.2] with ω hf hi
  exact mem_gen_of_regular ⟨hf.1,hf.2,hi.1,hi.2.1,hi.2.2.1⟩

end IGBlueprint.Lib.N4_6Gen

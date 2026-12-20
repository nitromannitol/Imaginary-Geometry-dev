import IGBlueprint.Lib.N4_1Mean
import LQGMetric.Field.StandardBorelRange

/-! Disintegrate the comparison by the observed directed segment. The common
observables for the field are countable test pairings. Only for each fixed segment
do we need to choose an active chart and a realization of the sealed noise. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N4_1

open IGBlueprint LQGMetric

theorem ac_of_coord_law {U : Window} {μ ν : Measure (Fld U)}
    (h : μ.map (pairJ U) ≪ ν.map (pairJ U)) : μ ≪ ν := by
  intro E hE
  have he := measurableEmbedding_pairJ U
  have hp : pairJ U ⁻¹' (pairJ U '' E) = E := Set.preimage_image_eq _ he.injective
  have h0 : ν.map (pairJ U) (pairJ U '' E) = 0 := by
    rw [he.map_apply, hp, hE]
  have hr := h h0
  rwa [he.map_apply, hp] at hr

/-- The sealed part may have an arbitrary law. For a fixed segment we can
read each test from the active field and the sealed sample, using a common
measurable function. No density on the space of test coordinates is assumed. -/
theorem ac_of_common_reading {U V : Window} {μ ν : Measure (Fld U)}
    {α β : Measure (Fld V)} (h : α ≪ β)
    {Y : Type} [MeasurableSpace Y] {P : Measure Y} [IsProbabilityMeasure P]
    {f : Fld V × Y → CoordJ → ℝ} (hf : Measurable f)
    (hμ : μ.map (pairJ U) = (α.prod P).map f)
    (hν : ν.map (pairJ U) = (β.prod P).map f) : μ ≪ ν := by
  apply ac_of_coord_law
  rw [hμ, hν]
  exact (h.prod (Measure.AbsolutelyContinuous.refl P)).map hf

/-- Transfer null sets first in each conditional field and then in the
segment law. The field is standard Borel, whereas the segment is just the
base of the disintegration. -/
theorem ac_of_conditional_fields {U : Window} {μ ν : Measure (Curve × Fld U)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hpath : μ.fst ≪ ν.fst)
    (hfields : ∀ᵐ c ∂μ.fst, μ.condKernel c ≪ ν.condKernel c) : μ ≪ ν := by
  have h := hpath.compProd (κ := μ.condKernel) (η := ν.condKernel) hfields
  rwa [μ.disintegrate μ.condKernel, ν.disintegrate ν.condKernel] at h

theorem finite_experiment {q : ℝ} (hq : 0 < q) {N : Nest}
    {A : Launch} (hA : A.valid N) : IsFiniteMeasure (A.experiment N q) := by
  have := isProbabilityMeasure_paired hq hA.1.1
  unfold Launch.experiment
  exact Measure.isFiniteMeasure_map _ _

theorem graph_share_of_conditional {q : ℝ} (hq : 0 < q)
    (h : ∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      ∀ (μ ν : Measure (Curve × Fld N.middle.inside)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        μ = B.experiment N q → ν = A.experiment N q →
        μ.fst ≪ ν.fst ∧ (∀ᵐ c ∂μ.fst, μ.condKernel c ≪ ν.condKernel c)) :
    GraphShare q := by
  intro N A B hN hA hB hm G hG he
  have := finite_experiment hq hA
  have := finite_experiment hq hB
  obtain ⟨hp, hf⟩ := h N A B hN hA hB hm (B.experiment N q) (A.experiment N q) rfl rfl
  exact graph_of_ac hq hN hA hB (ac_of_conditional_fields hp hf) hG he

end IGBlueprint.Lib.N4_1

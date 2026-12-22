import IGBlueprint.Lib.N21_2FinTime
import IGBlueprint.Lib.N28_4FinBase
import IGBlueprint.Lib.N22_1FinLift

/-!
# Node 28.4: the stopped record of a plane sample is measurable; samples of one field are independent

`aemeasurable_history`: the record of a plane sample at a fixed time. `indep_graph`: a family of
functions of the field is independent over the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N22_1Fin

/-- The index of a lift. -/
def idx (u : ℝ) : ℤ := Classical.epsilon fun n : ℤ => u = fracTurn u + n * fullTurn

theorem idx_eq (u : ℝ) : idx u = ⌊(u - fracTurn u) / fullTurn⌋ := by
  have hf : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  obtain ⟨m, hm⟩ := N21_2Fin.exists_int_turn u
  have h1 : ∃ n : ℤ, u = fracTurn u + n * fullTurn := ⟨m, by unfold fullTurn; linarith⟩
  have h2 : u = fracTurn u + (idx u : ℤ) * fullTurn := Classical.epsilon_spec h1
  have h3 : (u - fracTurn u) / fullTurn = (idx u : ℤ) := by
    rw [div_eq_iff hf.ne']; linarith
  rw [h3, Int.floor_intCast]

theorem measurable_idx : Measurable idx := by
  have h : idx = fun u => ⌊(u - fracTurn u) / fullTurn⌋ := funext idx_eq
  rw [h]
  exact Int.measurable_floor.comp ((measurable_id.sub N21_2Fin.measurable_fracTurn).div_const _)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem aemeasurable_history {X : Ω → Ray} (hX : Measurable X)
    (hg : ∀ᵐ x ∂P, ∀ n, X x n ∈ Good) (T : ℝ) :
    AEMeasurable (fun x => Ray.history ⊤ (X x) T) P := by
  have h1 : ∀ n, Measurable fun x => X x n := fun n => (measurable_pi_apply n).comp hX
  let u : Ω → ℝ := fun x => (onGood (fun e => e.exitRay (exhauster ⊤ 0)) (X x 0)).U T
  have hu : Measurable u := (measurable_pi_apply T).comp (N20_0.measurable_planeU.comp
    ((measurable_onGood (measurable_exitRay (exhauster ⊤ 0))).comp (h1 0)))
  let G : Ω → Ray := fun x i => (onGood (fun e => e.absolute T) (X x i)).addIndex (-(idx (u x)))
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun i => ?_
    refine measurable_addIndexP.comp (Measurable.prodMk ?_
      ((measurable_onGood (f := fun e : PlaneRay => e.absolute T)
      (measurable_absolute T)).comp (h1 i)))
    exact (measurable_of_countable fun n : ℤ => -n).comp (measurable_idx.comp hu)
  refine ⟨G, hG, hg.mono fun x hx => ?_⟩
  funext i
  have e0 : Ray.history ⊤ (X x) T i =
      ((X x i).absolute T).addIndex (-(X x 0).index (min T (Ray.endTime ⊤ (X x) 0))) := by
    unfold Ray.history
    simp only [ite_true]
  refine e0.trans ?_
  show _ = (onGood (fun e => e.absolute T) (X x i)).addIndex (-(idx (u x)))
  have e1 : onGood (fun e => e.absolute T) (X x i) = (X x i).absolute T :=
    onGood_eq (f := fun e : PlaneRay => e.absolute T) (hx i)
  have e2 : u x = (X x 0).U (min T (Ray.endTime ⊤ (X x) 0)) := by
    show (onGood (fun e => e.exitRay (exhauster ⊤ 0)) (X x 0)).U T = _
    rw [onGood_eq (f := fun e : PlaneRay => e.exitRay (exhauster ⊤ 0)) (hx 0), min_comm]
    rfl
  rw [e1, e2]
  rfl

theorem indep_graph {Y ι X : Type} [MeasurableSpace Y] [MeasurableSpace X] [Countable ι]
    [IsProbabilityMeasure P] {h : Ω → Y} (hh : Measurable h) {γ : Y → ι → X} (hγ : Measurable γ) :
    IndependentOver P h fun x => γ (h x) := by
  refine ⟨fun y => Measure.dirac (γ y), ⟨hh.aemeasurable, (hγ.comp hh).aemeasurable,
    (Measure.measurable_dirac.comp hγ).aemeasurable, ae_of_all _ fun _ => inferInstance, ?_⟩, ?_⟩
  · intro A B hA hB
    have hB' : MeasurableSet {x | γ (h x) ∈ B} := (hγ.comp hh) hB
    have e1 : ∀ x, Measure.dirac (γ (h x)) B = {x | γ (h x) ∈ B}.indicator 1 x := fun x => by
      rw [Measure.dirac_apply' _ hB]; rfl
    simp_rw [e1]
    rw [lintegral_indicator_one hB', Measure.restrict_apply hB']
    congr 1
    ext x; exact and_comm
  · refine ae_of_all _ fun y => ?_
    show iIndepFun (fun i (z : ι → X) => z i) (Measure.dirac (γ y))
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hS
    have hm : ∀ i ∈ S, MeasurableSet ((fun z : ι → X => z i) ⁻¹' sets i) := fun i hi =>
      (measurable_pi_apply i) (hS i hi)
    rw [Measure.dirac_apply' _ (S.measurableSet_biInter hm)]
    by_cases hall : ∀ i ∈ S, γ y i ∈ sets i
    · have h0 : γ y ∈ ⋂ i ∈ S, (fun z : ι → X => z i) ⁻¹' sets i :=
        mem_iInter₂.2 fun i hi => hall i hi
      rw [indicator_of_mem h0]
      refine (Finset.prod_eq_one fun i hi => ?_).symm
      rw [Measure.dirac_apply' _ (hm i hi)]
      have h1 : γ y ∈ (fun z : ι → X => z i) ⁻¹' sets i := hall i hi
      rw [indicator_of_mem h1]; rfl
    · push Not at hall
      obtain ⟨i, hi, hni⟩ := hall
      have h0 : γ y ∉ ⋂ i ∈ S, (fun z : ι → X => z i) ⁻¹' sets i := fun hh =>
        hni (mem_iInter₂.1 hh i hi)
      rw [indicator_of_notMem h0]
      refine (Finset.prod_eq_zero hi ?_).symm
      have h1 : γ y ∉ (fun z : ι → X => z i) ⁻¹' sets i := hni
      rw [Measure.dirac_apply' _ (hm i hi), indicator_of_notMem h1]

end IGBlueprint.Lib.N28_4Fin

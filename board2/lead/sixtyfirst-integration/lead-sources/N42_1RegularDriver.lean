import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N2_2
import IGBlueprint.Lib.N4_1Stage
import InteractingSLE.Spec.Supplement.StagedRegularize

/-! The actual continuous frozen driver can be used in the upstream
closed stopping law, whose representative is required to be regular on
every sample. The original force coordinates, innovation and physical
field are retained under the same probability measure. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1RegularDriver

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.Staged
open InteractingSLE.Theorem14.StagedReg

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- An everywhere regular Borel version of the actual driver, with the
same lifetime, force images, Brownian innovation and field. The original
usual driving filtration is exactly the version's driving filtration. -/
theorem exists_regular_driver (hC : SignedCoupling q w P F X B h) (hX : Measurable X)
    (hreg : ∀ᵐ ω ∂P, N2_3.Regular w (X ω)) (r : RecordedDrive w X) :
    ∃ (E : Ω → (ℝ≥0 → ℝ) × ℝ≥0∞), Measurable E ∧ (∀ ω, IsRegularDriver (E ω)) ∧
      (∀ ω, (E ω).2 = (X ω).life) ∧ (∀ᵐ ω ∂P, (E ω).1 = (X ω).W) ∧
      ∃ r' : IsMeasurableKilledDriving (fun t ω => (E ω).1 t)
        (fun i t ω => (X ω).toDrive.left w i t) (fun i t ω => (X ω).toDrive.right w i t) (fun ω => (E ω).2),
        drivingFiltration P r' = driveInfo P w X r ∧
        IsOptionalHullCoupling q w.xL w.xR w.ρL w.ρR P (usualAugmentation F P)
          (fun t ω => (E ω).1 t) (fun i t ω => (X ω).toDrive.left w i t)
          (fun i t ω => (X ω).toDrive.right w i t) B (fun ω => (E ω).2) h := by
  let E (ω : Ω) := regularize ⊤ ((X ω).W,(X ω).life)
  have hEm : Measurable E := (measurable_regularize ⊤).comp
    ((measurable_pi_iff.2 fun t => (N4_1Stage.measurable_W_at t).comp hX).prodMk
      (PathMeasurable.measurable_life.comp hX))
  have hEr : ∀ ω, IsRegularDriver (E ω) := fun ω => isRegularDriver_regularize ⊤ _
  have hEl (ω : Ω) : (E ω).2 = (X ω).life := regularize_snd _ _
  have hEq : ∀ᵐ ω ∂P, (E ω).1 = (X ω).W := by
    filter_upwards [hreg] with ω hG
    have he (s : ℝ≥0) (hs : (s:ℝ≥0∞) ≤ (X ω).life) : (E ω).1 s = (X ω).W s :=
      regularize_eq_of_le (t := ⊤) hG.2.2.1 hG.1.1.continuousOn (by simpa using hs)
    funext s
    by_cases hs : (s:ℝ≥0∞) ≤ (X ω).life
    · exact he s hs
    · have hle := le_of_lt (not_le.1 hs)
      have hfin : (X ω).life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
      have hcoe : (((X ω).life.toNNReal):ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hfin
      rw [(hEr ω).2.2.1 s (by rw [hEl]; exact hle),hEl,he _ hcoe.le,(hG.1.2.2.2 s hle).1]
  have hLm (i : Fin w.left.length) (t : ℝ≥0) : Measurable (fun ω => (X ω).toDrive.left w i t) :=
    (N4_1Stage.measurable_V_at .left i t).comp hX
  have hRm (i : Fin w.right.length) (t : ℝ≥0) : Measurable (fun ω => (X ω).toDrive.right w i t) :=
    (N4_1Stage.measurable_V_at .right i t).comp hX
  have hX' : IsMeasurableKilledDriving (fun t ω => (E ω).1 t)
      (fun i t ω => (X ω).toDrive.left w i t) (fun i t ω => (X ω).toDrive.right w i t) (fun ω => (E ω).2) := by
    intro t A hA
    exact (measurableSet_lt measurable_const hEm.snd).inter
      (((measurable_pi_apply t).comp hEm.fst).prodMk
        ((measurable_pi_iff.2 fun i => hLm i t).prodMk (measurable_pi_iff.2 fun i => hRm i t)) hA)
  refine ⟨E,hEm,hEr,hEl,hEq,hX',?_,?_⟩
  · symm
    apply drivingFiltration_congr_ae r hX'
    filter_upwards [hEq] with ω he
    exact ⟨hEl ω,fun t ht => ⟨congrFun he t,fun _ => rfl,fun _ => rfl⟩⟩
  · have hCa : IsOptionalHullCoupling q w.xL w.xR w.ρL w.ρR P (usualAugmentation F P)
        (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
        (fun i t ω => (X ω).toDrive.right w i t) B (fun ω => (X ω).life) h :=
      ⟨Ito.isIntegratedSLEEvolution_usualAugmentation hC.2.1.1,hC.2.1.2⟩
    exact IsOptionalHullCoupling.congr_ae hCa
      (fun t N hN h0 => Ito.measurableSet_usualAugmentation_of_null hN h0 t) hX'
      (hEq.mono fun ω he => ⟨hEl ω,congrFun he 0,fun t _ => congrFun he t⟩)

end IGBlueprint.Lib.N42_1RegularDriver

#print axioms IGBlueprint.Lib.N42_1RegularDriver.exists_regular_driver

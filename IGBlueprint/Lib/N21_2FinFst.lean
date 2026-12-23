import IGBlueprint.Laws
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Node 21.2: passing null sets through a marginal

If the second factor is standard Borel, the first marginal of a finite law gives a set the outer
measure of its cylinder (`fst_apply`). Hence almost sure statements, and convergence in measure,
about functions of the first coordinate pass to the marginal without measurability. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N21_2Fin

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  {P : Measure (X × Y)} [IsFiniteMeasure P]

theorem fst_apply (S : Set X) : P.map Prod.fst S = P (Prod.fst ⁻¹' S) := by
  refine le_antisymm ?_ (Measure.le_map_apply measurable_fst.aemeasurable S)
  let N := toMeasurable P (Prod.fst ⁻¹' S)
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hm : Measurable fun r => P.condKernel r (Prod.mk r ⁻¹' N) :=
    Kernel.measurable_kernel_prodMk_left hN
  let T := {r | P.condKernel r (Prod.mk r ⁻¹' N) = 1}
  have hT : MeasurableSet T := hm (measurableSet_singleton _)
  have hST : S ⊆ T := by
    intro r hr
    have : Prod.mk r ⁻¹' N = univ := eq_univ_of_forall fun y =>
      subset_toMeasurable P (Prod.fst ⁻¹' S) (show (r, y).1 ∈ S from hr)
    show P.condKernel r (Prod.mk r ⁻¹' N) = 1
    rw [this, measure_univ]
  calc P.map Prod.fst S ≤ P.map Prod.fst T := measure_mono hST
    _ = ∫⁻ r in T, P.condKernel r (Prod.mk r ⁻¹' N) ∂P.fst := by
      rw [setLIntegral_congr_fun hT (g := fun _ => 1) (fun r hr => hr), setLIntegral_one]
      rfl
    _ ≤ ∫⁻ r, P.condKernel r (Prod.mk r ⁻¹' N) ∂P.fst := setLIntegral_le_lintegral _ _
    _ = P N := by
      conv_rhs => rw [← P.disintegrate P.condKernel]
      rw [Measure.compProd_apply hN]
    _ = P (Prod.fst ⁻¹' S) := measure_toMeasurable _

theorem ae_fst {p : X → Prop} (h : ∀ᵐ x ∂P, p x.1) : ∀ᵐ r ∂P.map Prod.fst, p r := by
  rw [ae_iff, fst_apply]
  exact h

theorem ae_fst_iff {p : X → Prop} : (∀ᵐ r ∂P.map Prod.fst, p r) ↔ ∀ᵐ x ∂P, p x.1 :=
  ⟨fun h => ae_of_ae_map measurable_fst.aemeasurable h, ae_fst⟩

theorem tendstoInMeasure_fst {E : Type} [PseudoEMetricSpace E] {f : ℕ → X → E} {g : X → E}
    (h : TendstoInMeasure P (fun n x => f n x.1) atTop fun x => g x.1) :
    TendstoInMeasure (P.map Prod.fst) f atTop g := by
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  rw [fst_apply]
  rfl

theorem aestronglyMeasurable_fst {g : X → ℂ}
    (h : AEStronglyMeasurable (fun x : X × Y => g x.1) P) :
    AEStronglyMeasurable g (P.map Prod.fst) := by
  have h1 : AEStronglyMeasurable (fun r => ∫ y, g r ∂P.condKernel r) P.fst := by
    have := AEStronglyMeasurable.integral_condKernel (ρ := P) (f := fun x : X × Y => g x.1) h
    exact this
  have : (fun r => ∫ _, g r ∂P.condKernel r) = g := by
    funext r
    simp
  rwa [this] at h1

omit [StandardBorelSpace Y] [Nonempty Y] [IsFiniteMeasure P] in
/-- Integrals of a function of the first coordinate over a cylinder. -/
theorem setIntegral_fst {g : X → ℂ} (h : AEStronglyMeasurable g (P.map Prod.fst))
    {A : Set X} (hA : MeasurableSet A) :
    ∫ x in Prod.fst ⁻¹' A, g x.1 ∂P = ∫ r in A, g r ∂P.map Prod.fst :=
  (setIntegral_map hA h measurable_fst.aemeasurable).symm

end IGBlueprint.Lib.N21_2Fin

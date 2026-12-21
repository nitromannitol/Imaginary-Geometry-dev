import IGBlueprint.Lib.N21_2CutCoupling
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- The countable product of the actual Markov kernels. Measurability
follows on the finite rectangular cylinders and then on their generated
product sigma field. -/
noncomputable def arrayKernel (K : ℕ → Kernel X Z) [∀ n, IsMarkovKernel (K n)] :
    Kernel X (ℕ → Z) where
  toFun x := Measure.infinitePi (fun n => K n x)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => isPiSystem_measurableSet) (by simp))
    rintro _ ⟨s,t,ht,rfl⟩
    have hm (n : ℕ) : MeasurableSet (t n) := ht n (mem_univ n)
    have he (x : X) : Measure.infinitePi (fun n => K n x) ((s : Set ℕ).pi t) =
      ∏ n ∈ s, K n x (t n) := Measure.infinitePi_pi _ fun n _ => hm n
    simp_rw [he]
    exact Finset.measurable_prod _ fun n _ => (K n).measurable_coe (hm n)

instance (K : ℕ → Kernel X Z) [∀ n, IsMarkovKernel (K n)] : IsMarkovKernel (arrayKernel K) where
  isProbabilityMeasure x := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun n => K n x)))

/-- On the entire countable array, conditioning on its actual field
coordinate gives a genuine product law and every specified one-ray
field pair as its exact marginal. -/
theorem array_law (μ : Measure X) [IsProbabilityMeasure μ]
    (K : ℕ → Kernel X Z) [∀ n, IsMarkovKernel (K n)] :
    let P := μ ⊗ₘ arrayKernel K
    IsProbabilityMeasure P ∧ P.map Prod.fst = μ ∧
      IndependentOver P Prod.fst Prod.snd ∧
      ∀ n, P.map (fun x => (x.1,x.2 n)) = μ ⊗ₘ K n := by
  let κ := arrayKernel K
  let P := μ ⊗ₘ κ
  have hP : IsProbabilityMeasure P := inferInstance
  have hF : P.map Prod.fst = μ := Measure.fst_compProd _ _
  have hPair : P.map (fun x => (x.1,x.2)) = (P.map Prod.fst) ⊗ₘ κ := by
    rw [hF]
    exact Measure.map_id
  have hGiven : Given P Prod.fst Prod.snd κ :=
    N21_2.given_of_compProd_ae measurable_fst.aemeasurable measurable_snd.aemeasurable κ hPair
  have hInd : IndependentOver P Prod.fst Prod.snd := by
    refine ⟨κ,hGiven,ae_of_all _ fun x => ?_⟩
    change iIndepFun (fun n (z : ℕ → Z) => z n) (Measure.infinitePi (fun n => K n x))
    exact iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  refine ⟨hP,hF,hInd,fun n => ?_⟩
  change P.map (Prod.map id (fun z : ℕ → Z => z n)) = _
  rw [← Measure.compProd_map (measurable_pi_apply n)]
  congr 1
  ext x S hS
  rw [Kernel.map_apply _ (measurable_pi_apply n)]
  change (Measure.infinitePi (fun i => K i x)).map (fun z => z n) S = K n x S
  rw [Measure.infinitePi_map_eval]

end IGBlueprint.Lib.N28_2

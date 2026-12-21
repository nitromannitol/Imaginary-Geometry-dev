import IGBlueprint.Lib.N28_2ArrayLaw

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2

variable {X : Type*} [MeasurableSpace X]
variable {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]

/-- Different buffered windows carry different field types. Their
coded full helper samples can still be recruited simultaneously. -/
noncomputable def dependentArrayKernel (K : (n : ℕ) → Kernel X (Z n))
    [∀ n, IsMarkovKernel (K n)] : Kernel X ((n : ℕ) → Z n) where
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

instance (K : (n : ℕ) → Kernel X (Z n)) [∀ n, IsMarkovKernel (K n)] :
    IsMarkovKernel (dependentArrayKernel K) where
  isProbabilityMeasure x := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun n => K n x)))

/-- All the individually constructed extensions of the original
experiment can be realized on a single probability space, with
exact original and individual pair marginals. -/
theorem glue_countable_extensions [∀ n, StandardBorelSpace (Z n)] [∀ n, Nonempty (Z n)]
    (P : Measure X) [IsProbabilityMeasure P] (Q : (n : ℕ) → Measure (X × Z n))
    [∀ n, IsProbabilityMeasure (Q n)] (hQ : ∀ n, (Q n).map Prod.fst = P) :
    ∃ κ : Kernel X ((n : ℕ) → Z n), IsMarkovKernel κ ∧
      (P ⊗ₘ κ).map Prod.fst = P ∧ ∀ n, (P ⊗ₘ κ).map (fun x => (x.1,x.2 n)) = Q n := by
  let K (n : ℕ) := condDistrib Prod.snd Prod.fst (Q n)
  have hK (n : ℕ) : P ⊗ₘ K n = Q n := by
    rw [← hQ n]
    exact (compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable).trans Measure.map_id
  let R := P ⊗ₘ dependentArrayKernel K
  refine ⟨dependentArrayKernel K,inferInstance,Measure.fst_compProd _ _,fun n => ?_⟩
  rw [← hK n]
  change R.map (Prod.map id (fun z : (i : ℕ) → Z i => z n)) = _
  rw [← Measure.compProd_map (measurable_pi_apply n)]
  congr 1
  ext x S hS
  rw [Kernel.map_apply _ (measurable_pi_apply n)]
  change (Measure.infinitePi (fun i => K i x)).map (fun z => z n) S = K n x S
  rw [Measure.infinitePi_map_eval]

end IGBlueprint.Lib.N28_2

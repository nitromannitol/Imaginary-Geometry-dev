import IGBlueprint.Lib.N28_2DependentArray
import IGBlueprint.Lib.N28_2BankTrialAssembly

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2

/-- A deterministic injective selection of labels from the original
sampled array preserves the product of the selected individual
kernels, including different dependent sample types. -/
theorem infinitePi_selected {I J : Type*} {Z : J→Type*} [∀ j,MeasurableSpace (Z j)]
    (μ : (j : J)→Measure (Z j)) [∀ j,IsProbabilityMeasure (μ j)]
    {i : I→J} (hi : Function.Injective i) :
    (Measure.infinitePi μ).map (fun z : (j : J)→Z j=>fun n : I=>z (i n))=
      Measure.infinitePi (fun n=>μ (i n)) := by
  let A := Set.range i
  let e : I≃A := Equiv.ofInjective i hi
  let E := Equiv.piCongrLeft (fun j : A=>Z j) e
  have hE : Measurable E := measurable_piCongrLeft e
  have hEinv : Measurable E.symm := measurable_pi_iff.2 fun n=>by
    simpa only [E,Equiv.piCongrLeft_symm_apply] using (measurable_pi_apply (e n))
  have hR : Measurable (A.domRestrict : ((j : J)→Z j)→((j : A)→Z j)) :=
    measurable_pi_iff.2 fun j=>measurable_pi_apply (j:J)
  have hMap : ((Measure.infinitePi (fun n=>μ (i n))).map E)=Measure.infinitePi (fun j : A=>μ j) :=
    Measure.infinitePi_map_piCongrLeft (fun j : A=>μ j) e
  have hInv : (Measure.infinitePi (fun j : A=>μ j)).map E.symm=Measure.infinitePi (fun n=>μ (i n)) := by
    rw [←hMap,Measure.map_map hEinv hE]
    simp [Function.comp_def]
  have hcomp : (fun z : (j : J)→Z j=>fun n : I=>z (i n))=E.symm∘A.domRestrict := by
    funext z n
    simp [E,e,Equiv.piCongrLeft_symm_apply]
  rw [hcomp,←Measure.map_map hEinv hR,Measure.infinitePi_map_restrict']
  exact hInv

/-- A record-dependent selection is made before observing any of the
auxiliary helper codes. In each fixed record/field fiber the same
injective-reindexing identity therefore applies directly. -/
theorem selected_trial_kernel {X : Type*} [MeasurableSpace X]
    {Z : ℕ→Type*} [∀ j,MeasurableSpace (Z j)] (L : (j : ℕ)→Kernel X (Z j))
    [∀ j,IsMarkovKernel (L j)] (i : X→ℕ→ℕ) (x : X) (hi : Function.Injective (i x)) :
    ((dependentArrayKernel L) x).map (fun z n=>z (i x n))=
      Measure.infinitePi (fun n=>L (i x n) x) :=
  infinitePi_selected (fun j=>L j x) hi

end IGBlueprint.Lib.N28_2

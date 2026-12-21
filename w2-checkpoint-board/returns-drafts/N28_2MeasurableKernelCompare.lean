import IGBlueprint.Lib.N28_2ChartKernelCompare
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2

/-- Equality of two conditional probability laws is a Borel test
even when the first output transformation varies with the record.
Use the countably many finite intersections of a fixed measurable
generator, rather than testing all measurable subsets. -/
theorem measurableSet_variable_kernel_eq {X H H' Y Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace H']
    [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace.CountablyGenerated Y']
    (F : X→H) (G : X→H') (hF : Measurable F) (hG : Measurable G)
    (K : Kernel H Y) (L : Kernel H' Y') [IsMarkovKernel K] [IsMarkovKernel L]
    (T : X×Y→Y') (hT : Measurable T) :
    MeasurableSet {x| (K (F x)).map (fun y=>T (x,y))=L (G x)} := by
  classical
  let A := MeasurableSpace.natGeneratingSequence Y'
  let B (I : Finset ℕ) : Set Y' := ⋂ i∈I,A i
  have hBm (I : Finset ℕ) : MeasurableSet (B I) :=
    MeasurableSet.iInter fun i=>MeasurableSet.iInter fun _=>MeasurableSpace.measurableSet_natGeneratingSequence i
  have hGen : (inferInstance : MeasurableSpace Y')=MeasurableSpace.generateFrom (range B) := by
    apply le_antisymm
    · rw [←MeasurableSpace.generateFrom_natGeneratingSequence Y']
      apply MeasurableSpace.generateFrom_mono
      rintro _ ⟨n,rfl⟩
      exact ⟨{n},by simp [B]⟩
    · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨I,rfl⟩;exact hBm I)
  have hPi : IsPiSystem (range B) := by
    rintro _ ⟨I,rfl⟩ _ ⟨J,rfl⟩ _
    refine ⟨I∪J,?_⟩
    ext z
    simp only [B,mem_iInter,Finset.mem_union,mem_inter_iff]
    constructor
    · intro hz
      exact ⟨fun i hi=>hz i (Or.inl hi),fun j hj=>hz j (Or.inr hj)⟩
    · rintro ⟨hI,hJ⟩ i (hi|hj)
      · exact hI i hi
      · exact hJ i hj
  have hUniv : (univ : Set Y')∈range B := ⟨∅,by simp [B]⟩
  have hEval (I : Finset ℕ) :
      Measurable fun x=>(K (F x)).map (fun y=>T (x,y)) (B I) := by
    let D := T ⁻¹' B I
    have hD : MeasurableSet D := hT (hBm I)
    have h := Kernel.measurable_kernel_prodMk_left (κ:=K.comap F hF) hD
    have he : (fun x=>(K (F x)).map (fun y=>T (x,y)) (B I))=
        fun x=>(K.comap F hF) x (Prod.mk x ⁻¹' D) := by
      funext x
      rw [Measure.map_apply (hT.comp measurable_prodMk_left) (hBm I),Kernel.comap_apply]
    rw [he]
    exact h
  have hEq (x : X) :
      (K (F x)).map (fun y=>T (x,y))=L (G x) ↔
        ∀ I : Finset ℕ,(K (F x)).map (fun y=>T (x,y)) (B I)=L (G x) (B I) := by
    constructor
    · intro h I
      rw [h]
    · intro h
      letI : IsProbabilityMeasure ((K (F x)).map (fun y=>T (x,y))) :=
        Measure.isProbabilityMeasure_map (hT.comp measurable_prodMk_left).aemeasurable
      apply Measure.ext_of_generateFrom_of_iUnion (range B) (fun _ : ℕ=>univ) hGen hPi
      · simp
      · exact fun _=>hUniv
      · intro n
        simp
      · rintro _ ⟨I,rfl⟩
        exact h I
  rw [show {x| (K (F x)).map (fun y=>T (x,y))=L (G x)}=
    ⋂ I : Finset ℕ,{x|(K (F x)).map (fun y=>T (x,y)) (B I)=L (G x) (B I)} by
      ext x;simp [hEq]]
  exact MeasurableSet.iInter fun I=>measurableSet_eq_fun (hEval I) ((L.measurable_coe (hBm I)).comp hG)

end IGBlueprint.Lib.N28_2

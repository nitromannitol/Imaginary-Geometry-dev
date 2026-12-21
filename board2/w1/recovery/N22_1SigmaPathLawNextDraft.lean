import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Process.FiniteDimensionalLaws

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1

/-- Equality of all finite-dimensional absolute angle laws identifies
the entire path intensity as long as one read coordinate has a
sigma-finite marginal. -/
theorem sigmaFinite_path_measure_eq {ι Y : Type} [MeasurableSpace Y]
    {P Q : Measure (ι→Y)} (t₀ : ι)
    [SigmaFinite (P.map (fun f=>f t₀))]
    (h : ∀ I : Finset ι,P.map I.restrict=Q.map I.restrict) : P=Q := by
  classical
  let μ := P.map (fun f=>f t₀)
  let C := measurableCylinders (fun _ : ι=>Y)
  let B (n : ℕ) := (fun f : ι→Y=>f t₀) ⁻¹' spanningSets μ n
  have hBU : ⋃ n,B n=univ := by
    simp only [B,←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  have hBC (n : ℕ) : B n∈C := by
    let I : Finset ι := {t₀}
    let t : I := ⟨t₀,by simp [I]⟩
    exact (mem_measurableCylinders _).2 ⟨I,(fun f : I→Y=>f t) ⁻¹' spanningSets μ n,
      measurable_pi_apply t (measurableSet_spanningSets μ n),rfl⟩
  have hBf (n : ℕ) : P (B n)≠∞ := by
    change P ((fun f : ι→Y=>f t₀) ⁻¹' spanningSets μ n)≠∞
    rw [←Measure.map_apply (measurable_pi_apply t₀) (measurableSet_spanningSets μ n)]
    exact (measure_spanningSets_lt_top μ n).ne
  refine Measure.ext_of_generateFrom_of_iUnion C B generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders hBU hBC hBf ?_
  intro S hS
  obtain ⟨I,A,hA,rfl⟩ := (mem_measurableCylinders _).1 hS
  have hm : Measurable (I.restrict : (ι→Y)→(I→Y)) := Measurable.of_eval fun t=>measurable_pi_apply t.1
  unfold cylinder
  rw [←Measure.map_apply hm hA,h I,Measure.map_apply hm hA]

end IGBlueprint.Lib.N22_1

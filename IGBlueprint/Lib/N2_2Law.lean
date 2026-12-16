import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Node 2.2, item 6: laws of random sequences from finite characteristic functions

Two random elements `f`, `g` of `ι → ℝ` have the same law as soon as every finite linear
combination of coordinates has the same characteristic function (`map_eq_of_cf`): the finite
marginals agree by uniqueness of characteristic functions on `J → ℝ`, and a measure on the product
is determined by its finite marginals (`IsProjectiveLimit.unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Complex Finset

namespace IGBlueprint.Lib.N2_2Law

variable {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq ι]

theorem strongDual_apply_pi (J : Finset ι) (L : StrongDual ℝ (J → ℝ)) (x : J → ℝ) :
    L x = ∑ i : J, x i * L (Pi.single i 1) := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

/-- **Equal finite characteristic functions give equal laws.** -/
theorem map_eq_of_cf {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → ι → ℝ} {g : β → ι → ℝ} (hf : Measurable f)
    (hg : Measurable g)
    (h : ∀ (J : Finset ι) (u : ι → ℝ), ∫ a, cexp (I * ((∑ i ∈ J, u i * f a i : ℝ) : ℂ)) ∂μ =
      ∫ b, cexp (I * ((∑ i ∈ J, u i * g b i : ℝ) : ℂ)) ∂ν) :
    μ.map f = ν.map g := by
  classical
  set Pf : ∀ J : Finset ι, Measure (∀ j : J, ℝ) := fun J => (μ.map f).map J.restrict
  have hfin : ∀ J, IsFiniteMeasure (Pf J) := fun J => inferInstance
  refine IsProjectiveLimit.unique (P := Pf) (fun J => rfl) (fun J => ?_)
  show (ν.map g).map J.restrict = (μ.map f).map J.restrict
  have hJ : Measurable (J.restrict : (ι → ℝ) → (J → ℝ)) := Finset.measurable_restrict J
  rw [Measure.map_map hJ hg, Measure.map_map hJ hf]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply]
  have hc : Continuous fun x : J → ℝ => cexp (((L x : ℝ) : ℂ) * I) := by fun_prop
  rw [integral_map (hJ.comp hg).aemeasurable hc.aestronglyMeasurable,
    integral_map (hJ.comp hf).aemeasurable hc.aestronglyMeasurable]
  set u : ι → ℝ := fun i => if hi : i ∈ J then L (Pi.single ⟨i, hi⟩ 1) else 0 with hu
  have key : ∀ x : ι → ℝ, cexp (((L (J.restrict x) : ℝ) : ℂ) * I) =
      cexp (I * ((∑ i ∈ J, u i * x i : ℝ) : ℂ)) := by
    intro x
    rw [strongDual_apply_pi, mul_comm]
    congr 3
    rw [← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu, i.2, dite_true, Finset.restrict]
    ring
  simp only [Function.comp_apply, key]
  exact (h J u).symm

end IGBlueprint.Lib.N2_2Law

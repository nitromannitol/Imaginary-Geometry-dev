import IGBlueprint.Lib.N11_1FinAffB
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.WithDensity

/-! # Node 11.1: the ratio of the two record laws, and mixtures of blocks of gates -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinAff

section Ratio

variable {U Y : Type} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountableOrCountablyGenerated U Y]

/-- **The ratio.** If the joint law of record and observation changes by a density of the observation, the
law of the record changes by the mean of this density. -/
theorem ratio {μ0 μ1 : Measure U} [IsFiniteMeasure μ0] [IsFiniteMeasure μ1] {Q0 Q1 : Kernel U Y}
    [IsMarkovKernel Q0] [IsMarkovKernel Q1] {D : Y → ℝ≥0∞} (hD : Pos D)
    (h : μ1.compProd Q1 = (μ0.compProd Q0).withDensity fun p => D p.2) :
    Measurable (fun e => ∫⁻ y, D y ∂Q0 e) ∧ μ1 = μ0.withDensity (fun e => ∫⁻ y, D y ∂Q0 e) ∧
      ∀ᵐ e ∂μ0, ∫⁻ y, D y ∂Q0 e ≠ 0 ∧ ∫⁻ y, D y ∂Q0 e ≠ ∞ ∧
        (∫⁻ y, D y ∂Q0 e) • Q1 e = (Q0 e).withDensity D := by
  set r : U → ℝ≥0∞ := fun e => ∫⁻ y, D y ∂Q0 e with hrdef
  have hr : Measurable r := hD.1.lintegral_kernel
  have hD2 : Measurable fun p : U × Y => D p.2 := hD.1.comp measurable_snd
  have key : ∀ A : Set (U × Y), MeasurableSet A →
      (μ1.compProd Q1) A = ∫⁻ e, ∫⁻ y in Prod.mk e ⁻¹' A, D y ∂Q0 e ∂μ0 := fun A hA => by
    rw [h, withDensity_apply _ hA, ← lintegral_indicator hA,
      Measure.lintegral_compProd (hD2.indicator hA)]
    refine lintegral_congr fun e => ?_
    rw [← lintegral_indicator (measurable_prodMk_left hA)]
    rfl
  have e1 : μ1 = μ0.withDensity r := by
    ext A hA
    have h1 := key (A ×ˢ univ) (hA.prod MeasurableSet.univ)
    rw [Measure.compProd_apply_prod hA MeasurableSet.univ] at h1
    simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ] at h1
    rw [h1, withDensity_apply _ hA, ← lintegral_indicator hA]
    refine lintegral_congr fun e => ?_
    by_cases he : e ∈ A
    · simp [he, hrdef]
    · simp [he]
  have r0 : ∀ e, r e ≠ 0 := fun e h0 => by
    rw [hrdef, lintegral_eq_zero_iff hD.1] at h0
    have : ∀ᵐ y ∂Q0 e, False := h0.mono fun y hy => (hD.2 y).1 hy
    rw [ae_iff] at this
    simp at this
  have r1 : ∀ᵐ e ∂μ0, r e ≠ ∞ := by
    have : ∫⁻ e, r e ∂μ0 ≠ ∞ := by
      have := congrArg (fun m : Measure U => m univ) e1
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
      rw [← this]
      exact measure_ne_top _ _
    exact (ae_lt_top hr this).mono fun e he => he.ne
  have hf : Measurable (Function.uncurry fun (e : U) (y : Y) => (r e)⁻¹ * D y) :=
    (hr.inv.comp measurable_fst).mul hD2
  let Q : Kernel U Y := Q0.withDensity fun e y => (r e)⁻¹ * D y
  have hQ : ∀ e A, MeasurableSet A → Q e A = (r e)⁻¹ * ∫⁻ y in A, D y ∂Q0 e := fun e A hA => by
    show Q0.withDensity _ e A = _
    rw [Kernel.withDensity_apply' _ hf, lintegral_const_mul _ hD.1]
  have hQf : IsFiniteKernel Q := ⟨⟨1, ENNReal.one_lt_top, fun e => by
    rw [hQ e _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_le_one _⟩⟩
  have e2 : μ1.compProd Q = μ1.compProd Q1 := by
    ext A hA
    rw [key A hA, Measure.compProd_apply hA, e1,
      lintegral_withDensity_eq_lintegral_mul _ hr (Kernel.measurable_kernel_prodMk_left hA)]
    refine lintegral_congr_ae ?_
    filter_upwards [r1] with e he
    show r e * Q e (Prod.mk e ⁻¹' A) = _
    rw [hQ e _ (measurable_prodMk_left hA), ← mul_assoc, ENNReal.mul_inv_cancel (r0 e) he, one_mul]
  have e3 : ∀ᵐ e ∂μ0, Q e = Q1 e := by
    have h1 := Kernel.ae_eq_of_compProd_eq e2
    have h2 : μ0 ≪ μ1 := by
      rw [e1]
      exact withDensity_absolutelyContinuous' hr.aemeasurable (ae_of_all _ r0)
    exact h2.ae_le h1
  refine ⟨hr, e1, ?_⟩
  filter_upwards [r1, e3] with e he1 he2
  refine ⟨r0 e, he1, ?_⟩
  ext A hA
  rw [← he2, Measure.smul_apply, hQ e A hA, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (r0 e) he1, one_mul, withDensity_apply _ hA]

end Ratio

theorem af_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : X → Y} (hT : Measurable T) :
    af P Q ≤ af (P.map T) (Q.map T) := by
  have : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (Q.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  exact ENNReal.toReal_mono ((aff_le_one _ _).trans_lt ENNReal.one_lt_top).ne (aff_map hT)

theorem af_self {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] :
    af P P = 1 := by
  have e : P = P.withDensity fun _ => ((1 : ℝ≥0) : ℝ≥0∞) := by simp
  have h := af_density (μ := P) (p := fun _ => 1) (q := fun _ => 1) measurable_const measurable_const
    (by simp) (by simp)
  rw [← e] at h
  rw [h.2]
  simp

end IGBlueprint.Lib.N11_1FinAff

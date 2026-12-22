import IGBlueprint.Lib.N11_1FinFac
import InteractingSLE.Spec.Exist.Param12BorelTest

/-! # Node 11.1, `Step`: from the full stopped past to a record

`cond_of_record`: if the conditional law of `Y` given a past `m` is a function of an `m`-measurable record `g`
on an event `g ⁻¹' C`, then it is there the conditional law given `g`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinStpMar

variable {Ω S E : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]

/-- One event. -/
theorem cond_event (hm : m ≤ mΩ) {g : Ω → S} (hg : Measurable[m] g) {C : Set S} (hC : MeasurableSet C)
    {A : Set Ω} (hA : ∀ᵐ ω ∂P, ω ∈ A) {D : Set Ω} (hD : MeasurableSet D)
    (h : ∀ x ∈ A, ∀ y ∈ A, g x ∈ C → g x = g y → condExpKernel P m x D = condExpKernel P m y D) :
    ∀ᵐ ω ∂P, g ω ∈ C → condDistrib id g P (g ω) D = condExpKernel P m ω D := by
  have hg' : Measurable g := hg.mono hm le_rfl
  have hCm : MeasurableSet[m] (g ⁻¹' C) := hg hC
  have hCg : MeasurableSet[MeasurableSpace.comap g inferInstance] (g ⁻¹' C) := ⟨C, hC, rfl⟩
  set c : Ω → ℝ := (g ⁻¹' C).indicator fun ω => (condExpKernel P m ω).real D with hc
  have hcm : Measurable c :=
    (((measurable_condExpKernel hD).mono hm le_rfl).ennreal_toReal).indicator (hg' hC)
  obtain ⟨φ, hφ, hcφ⟩ := N11_1FinFac.factor (P := P) hg' hcm hA fun x hx y hy hxy => by
    by_cases hxC : g x ∈ C
    · have hyC : g y ∈ C := hxy ▸ hxC
      simp only [hc]
      rw [indicator_of_mem (show x ∈ g ⁻¹' C from hxC), indicator_of_mem (show y ∈ g ⁻¹' C from hyC),
        measureReal_def, measureReal_def, h x hx y hy hxC hxy]
    · have hyC : g y ∉ C := hxy ▸ hxC
      simp only [hc]
      rw [indicator_of_notMem (show x ∉ g ⁻¹' C from hxC), indicator_of_notMem (show y ∉ g ⁻¹' C from hyC)]
  have hle : MeasurableSpace.comap g inferInstance ≤ m := measurable_iff_comap_le.1 hg
  have hle' : MeasurableSpace.comap g inferInstance ≤ mΩ := hle.trans hm
  set f : Ω → ℝ := D.indicator fun _ => (1 : ℝ) with hf
  have hfi : Integrable f P := (integrable_const _).indicator hD
  have hci : Integrable c P := by
    refine Integrable.of_bound hcm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    simp only [hc, indicator]
    split_ifs
    · rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · simp
  have e1 : (g ⁻¹' C).indicator (P[f|m]) =ᵐ[P] c := by
    filter_upwards [condExpKernel_ae_eq_condExp (μ := P) hm hD] with ω hω
    simp only [hc, indicator]
    split_ifs
    · exact hω.symm
    · rfl
  have e2 : P[(g ⁻¹' C).indicator f|MeasurableSpace.comap g inferInstance] =ᵐ[P]
      (g ⁻¹' C).indicator (P[f|MeasurableSpace.comap g inferInstance]) := condExp_indicator hfi hCg
  have e3 : P[(g ⁻¹' C).indicator f|m] =ᵐ[P] c := (condExp_indicator hfi hCm).trans e1
  have e4 : P[P[(g ⁻¹' C).indicator f|m]|MeasurableSpace.comap g inferInstance] =ᵐ[P]
      P[(g ⁻¹' C).indicator f|MeasurableSpace.comap g inferInstance] := condExp_condExp_of_le hle hm
  have e5 : P[c|MeasurableSpace.comap g inferInstance] =ᵐ[P] fun ω => φ (g ω) := by
    refine (condExp_congr_ae hcφ).trans (Eventually.of_forall fun ω => ?_)
    refine congrFun (condExp_of_stronglyMeasurable hle' ?_ (hci.congr hcφ)) ω
    exact (hφ.comp (comap_measurable g)).stronglyMeasurable
  have e6 := condDistrib_ae_eq_condExp (μ := P) hg' measurable_id hD
  rw [preimage_id] at e6
  filter_upwards [e2, e4, e5, e6, condExp_congr_ae (m := MeasurableSpace.comap g inferInstance) e3, hcφ]
    with ω h2 h4 h5 h6 h7 h8 hω
  have h9 : (condDistrib id g P (g ω)).real D = (condExpKernel P m ω).real D := by
    have a1 : (condDistrib id g P (g ω)).real D = P[f|MeasurableSpace.comap g inferInstance] ω := h6
    have a2 : (g ⁻¹' C).indicator (P[f|MeasurableSpace.comap g inferInstance]) ω =
        P[f|MeasurableSpace.comap g inferInstance] ω := indicator_of_mem (show ω ∈ g ⁻¹' C from hω) _
    have a3 : c ω = (condExpKernel P m ω).real D := indicator_of_mem (show ω ∈ g ⁻¹' C from hω) _
    rw [a1, ← a2, ← h2, ← h4, h7, h5, ← h8, a3]
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h9

/-- **The conditional law given a record.** -/
theorem cond_of_record [StandardBorelSpace E] (hm : m ≤ mΩ) {g : Ω → S} (hg : Measurable[m] g) {C : Set S}
    (hC : MeasurableSet C) {A : Set Ω} (hA : ∀ᵐ ω ∂P, ω ∈ A) {Y : Ω → E} (hY : Measurable Y)
    (h : ∀ x ∈ A, ∀ y ∈ A, g x ∈ C → g x = g y →
      (condExpKernel P m x).map Y = (condExpKernel P m y).map Y) :
    ∀ᵐ ω ∂P, g ω ∈ C → (condDistrib id g P (g ω)).map Y = (condExpKernel P m ω).map Y := by
  obtain ⟨b, hbc, hbpi, hbe⟩ := InteractingSLE.Exist.Param12.exists_countable_isPiSystem_generate E
  have hbm : ∀ B ∈ b, MeasurableSet B := fun B hB => by
    rw [hbe]; exact MeasurableSpace.measurableSet_generateFrom hB
  have h1 : ∀ᵐ ω ∂P, ∀ B ∈ b, g ω ∈ C →
      condDistrib id g P (g ω) (Y ⁻¹' B) = condExpKernel P m ω (Y ⁻¹' B) := by
    refine (ae_ball_iff hbc).2 fun B hB => cond_event hm hg hC hA (hY (hbm B hB)) fun x hx y hy hxC hxy => ?_
    rw [← Measure.map_apply hY (hbm B hB), h x hx y hy hxC hxy, Measure.map_apply hY (hbm B hB)]
  filter_upwards [h1] with ω hω hωC
  have p1 : IsProbabilityMeasure ((condDistrib id g P (g ω)).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure ((condExpKernel P m ω).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  refine ext_of_generate_finite b hbe hbpi (fun B hB => ?_) (by rw [measure_univ, measure_univ])
  rw [Measure.map_apply hY (hbm B hB), Measure.map_apply hY (hbm B hB)]
  exact hω B hB hωC

end IGBlueprint.Lib.N11_1FinStpMar

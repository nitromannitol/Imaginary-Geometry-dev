import IGBlueprint.Lib.N4_5ZT
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Transfer a localized conditional character to the paired-law kernel. The support event may
be measurable only in the completion of the chord law. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.Lib.N4_5ZW

open IGBlueprint

/-- A conditional value given a larger observation transfers to the chord kernel on a
null-measurable chord event if that value is already a measurable function of the chord there. -/
theorem ae_condKernel_on {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} {w : Word} [IsFiniteMeasure (paired k w)]
    {A : MeasurableSpace Ω} (hA : A ≤ mΩ) {Z : Ω → Curve} (hZ : Measurable[A] Z)
    {Y : Ω → HField} (hY : Measurable[mΩ] Y)
    (hlaw : @Measure.map _ _ mΩ _ (fun ω => (Z ω, Y ω)) P = paired k w)
    {E : Set Curve} (hE : NullMeasurableSet E ((paired k w).map Prod.fst))
    {f : HField → ℂ} (hf : Measurable f) (hi : Integrable (f ∘ Y) P)
    {g : Curve → ℂ} (hg : Measurable g) (hgi : Integrable (g ∘ Z) P)
    (h : ∀ᵐ ω ∂P, Z ω ∈ E → P[f ∘ Y | A] ω = g (Z ω)) :
    ∀ᵐ c ∂(paired k w).map Prod.fst, c ∈ E → ∫ y, f y ∂(paired k w).condKernel c = g c := by
  let ρ := paired k w
  let C : MeasurableSpace Ω := MeasurableSpace.comap Z inferInstance
  letI : MeasurableSpace Ω := mΩ
  have hCA : C ≤ A := hZ.comap_le
  have hCm : C ≤ mΩ := hCA.trans hA
  have hZm : Measurable Z := hZ.mono hA le_rfl
  have hmap : P.map Z = ρ.map Prod.fst := by
    change P.map Z = (paired k w).map Prod.fst
    rw [← hlaw, Measure.map_map measurable_fst (hZm.prodMk hY)]
    rfl
  let V := toMeasurable (ρ.map Prod.fst) E
  have hV : MeasurableSet V := measurableSet_toMeasurable _ _
  have hVE : V =ᵐ[ρ.map Prod.fst] E := hE.toMeasurable_ae_eq
  have hVE' : V =ᵐ[P.map Z] E := by rwa [hmap]
  have hVEZ : ∀ᵐ ω ∂P, (Z ω ∈ V) = (Z ω ∈ E) :=
    ae_of_ae_map hZm.aemeasurable hVE'
  let D := Z ⁻¹' V
  have hDC : MeasurableSet[C] D := ⟨V, hV, rfl⟩
  have hDA : MeasurableSet[A] D := hCA _ hDC
  have hgc : Measurable[C] (g ∘ Z) := hg.comp (comap_measurable Z)
  have hEq : D.indicator (P[f ∘ Y | A]) =ᵐ[P] D.indicator (g ∘ Z) := by
    filter_upwards [h, hVEZ] with ω hω hVω
    by_cases hd : ω ∈ D
    · simpa only [indicator_of_mem hd, Function.comp_apply] using hω (hVω.mp hd)
    · simp only [indicator_of_notMem hd]
  have hG : P[D.indicator (g ∘ Z) | C] = D.indicator (g ∘ Z) :=
    condExp_of_stronglyMeasurable hCm (hgc.indicator hDC).stronglyMeasurable
      (hgi.indicator (hCm _ hDC))
  have hI : D.indicator (P[f ∘ Y | C]) =ᵐ[P] D.indicator (g ∘ Z) := by
    calc
      D.indicator (P[f ∘ Y | C]) =ᵐ[P] P[D.indicator (f ∘ Y) | C] :=
        (condExp_indicator (m := C) hi hDC).symm
      _ =ᵐ[P] P[P[D.indicator (f ∘ Y) | A] | C] :=
        (condExp_condExp_of_le hCA hA).symm
      _ =ᵐ[P] P[D.indicator (P[f ∘ Y | A]) | C] :=
        condExp_congr_ae (condExp_indicator hi hDA)
      _ =ᵐ[P] P[D.indicator (g ∘ Z) | C] := condExp_congr_ae hEq
      _ =ᵐ[P] D.indicator (g ∘ Z) := EventuallyEq.of_eq hG
  have hK := condExp_ae_eq_integral_condDistrib hZm hY.aemeasurable hf.stronglyMeasurable hi
  have hKD (μ ν : Measure (Curve × HField)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (e : μ = ν) : μ.condKernel = ν.condKernel := by
    subst ν
    rfl
  have hkernel : condDistrib Y Z P = ρ.condKernel := by
    rw [condDistrib]
    exact hKD _ _ hlaw
  rw [hkernel] at hK
  let J := fun c => ∫ y, f y ∂ρ.condKernel c
  have hJ : Measurable J := (hf.stronglyMeasurable.integral_kernel (κ := ρ.condKernel)).measurable
  have hJV : ∀ᵐ c ∂ρ.map Prod.fst, c ∈ V → J c = g c := by
    rw [← hmap]
    have hm : MeasurableSet {c : Curve | c ∈ V → J c = g c} := by
      have e : {c : Curve | c ∈ V → J c = g c} = Vᶜ ∪ {c : Curve | J c = g c} := by
        ext c
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
        exact imp_iff_not_or
      rw [e]
      exact hV.compl.union (measurableSet_eq_fun hJ hg)
    refine (ae_map_iff hZm.aemeasurable hm).2 ?_
    filter_upwards [hI, hK] with ω hω hKω hVω
    have hDω : ω ∈ D := hVω
    have e : P[f ∘ Y | C] ω = g (Z ω) := by
      simpa only [indicator_of_mem hDω, Function.comp_apply] using hω
    exact (show P[f ∘ Y | C] ω = J (Z ω) from hKω).symm.trans e
  filter_upwards [hJV, hVE] with c hc he hcE
  exact hc (he.mpr hcE)

end IGBlueprint.Lib.N4_5ZW

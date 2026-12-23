import IGBlueprint.Lib.N22_1FinGlue

/-!
# Node 72.8, `CarryStep`: a coupling is glued to a bigger space

`ν` is a law on `Ω`, with a past `ρ` which is independent of `u`. `P` is a coupling of the law of `u` with a second variable in `Γ`. Then there is a law `Q` on `Ω × Γ` over `ν`, for which
`(u, second variable)` has the law `P`, and the past is independent of the second variable. A property of the first variable which holds `Q`-almost surely holds `ν`-almost surely; no
measurability is asked of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Wca

theorem exists_glue {Ω X U Γ : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Γ] [StandardBorelSpace Γ] [Nonempty Γ]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ρ : Ω → X} {u : Ω → U} (hρ : AEMeasurable ρ ν) (hu : AEMeasurable u ν) (hi : IndepFun ρ u ν)
    {P : Measure (U × Γ)} [IsProbabilityMeasure P] (hP : P.map Prod.fst = ν.map u) :
    ∃ Q : Measure (Ω × Γ), IsProbabilityMeasure Q ∧ Q.map Prod.fst = ν ∧ (∀ B : Set (U × Γ), (∀ᵐ y ∂P, y ∈ B) → ∀ᵐ ω ∂Q, (u ω.1, ω.2) ∈ B) ∧
      Q.map Prod.snd = P.map Prod.snd ∧ IndepFun (fun ω : Ω × Γ => ρ ω.1) Prod.snd Q ∧ ∀ C : Ω → Prop, (∀ᵐ ω ∂Q, C ω.1) → ∀ᵐ x ∂ν, C x := by
  set v := hu.mk u with hv
  have mv : Measurable v := hu.measurable_mk
  have ev : u =ᵐ[ν] v := hu.ae_eq_mk
  set κ : Kernel U Γ := P.condKernel with hκ
  have hPc : (ν.map v) ⊗ₘ κ = P := by
    rw [← Measure.map_congr ev, ← hP]
    exact P.disintegrate P.condKernel
  set Q : Measure (Ω × Γ) := ν ⊗ₘ (κ.comap v mv) with hQ
  have h1 : Q.map Prod.fst = ν := Measure.fst_compProd _ _
  have mm : Measurable fun ω : Ω × Γ => (v ω.1, ω.2) := (mv.comp measurable_fst).prodMk measurable_snd
  have h2 : Q.map (fun ω : Ω × Γ => (v ω.1, ω.2)) = P := by
    rw [← hPc]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have a1 := Measure.lintegral_compProd (μ := ν) (κ := κ.comap v mv) (hf.comp mm)
    rw [lintegral_map hf mm, Measure.lintegral_compProd hf, lintegral_map hf.lintegral_kernel_prod_right' mv]
    exact a1
  have evQ : ∀ᵐ ω ∂Q, u ω.1 = v ω.1 := by
    have : ∀ᵐ x ∂Q.map Prod.fst, u x = v x := by rw [h1]; exact ev
    exact ae_of_ae_map measurable_fst.aemeasurable this
  refine ⟨Q, inferInstance, h1, fun B hB => ?_, ?_, ?_, fun C hC => ?_⟩
  · rw [← h2] at hB
    filter_upwards [ae_of_ae_map mm.aemeasurable hB, evQ] with ω a b
    rwa [b]
  · rw [← h2, Measure.map_map measurable_snd mm]; rfl
  · -- the past and the second variable
    have hi' : IndepFun ρ v ν := hi.congr (ae_eq_refl _) ev
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B mA mB
    set f : U → ℝ≥0∞ := fun y => κ y B with hf
    have mf : Measurable f := κ.measurable_coe mB
    set ρ' := hρ.mk ρ with hρ'
    have eρ : ρ =ᵐ[ν] ρ' := hρ.ae_eq_mk
    have eQ : ∀ᵐ ω ∂Q, ρ ω.1 = ρ' ω.1 := by
      have : ∀ᵐ x ∂Q.map Prod.fst, ρ x = ρ' x := by rw [h1]; exact eρ
      exact ae_of_ae_map measurable_fst.aemeasurable this
    have mA' : MeasurableSet (ρ' ⁻¹' A) := hρ.measurable_mk mA
    have e1 : Q ((fun ω : Ω × Γ => ρ ω.1) ⁻¹' A ∩ Prod.snd ⁻¹' B) = Q ((ρ' ⁻¹' A) ×ˢ B) := by
      refine measure_congr ?_
      filter_upwards [eQ] with ω h
      refine propext ?_
      show (ρ ω.1 ∈ A ∧ ω.2 ∈ B) ↔ (ρ' ω.1 ∈ A ∧ ω.2 ∈ B)
      rw [h]
    have e2 : Q ((fun ω : Ω × Γ => ρ ω.1) ⁻¹' A) = ν (ρ' ⁻¹' A) := by
      rw [← h1, Measure.map_apply measurable_fst mA']
      refine measure_congr ?_
      filter_upwards [eQ] with ω h
      refine propext ?_
      show ρ ω.1 ∈ A ↔ ρ' ω.1 ∈ A
      rw [h]
    have e3 : ∀ S : Set Ω, MeasurableSet S → Q (S ×ˢ B) = ∫⁻ x in S, f (v x) ∂ν := fun S mS => by
      rw [hQ, Measure.compProd_apply_prod mS mB]; rfl
    have e4 : Q (Prod.snd ⁻¹' B) = ∫⁻ x, f (v x) ∂ν := by
      have := e3 univ MeasurableSet.univ
      rwa [univ_prod, Measure.restrict_univ] at this
    rw [e1, e2, e4, e3 _ mA', ← lintegral_indicator mA']
    have hi2 : IndepFun (fun x => (ρ' ⁻¹' A).indicator (1 : Ω → ℝ≥0∞) x) (fun x => f (v x)) ν := by
      have := (hi'.congr eρ (ae_eq_refl v)).comp (φ := A.indicator (1 : X → ℝ≥0∞)) (ψ := f) (measurable_one.indicator mA) mf
      exact this
    have e5 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (measurable_one.indicator mA') (mf.comp mv) hi2
    have e6 : (fun x => (ρ' ⁻¹' A).indicator (fun x => f (v x)) x) = (fun x => (ρ' ⁻¹' A).indicator (1 : Ω → ℝ≥0∞) x) * fun x => f (v x) := by
      funext x
      simp only [Pi.mul_apply, indicator]
      split_ifs <;> simp
    rw [e6]
    refine e5.trans ?_
    congr 1
    rw [lintegral_indicator_one mA']
  · have h := Measure.ae_ae_of_ae_compProd hC
    filter_upwards [h] with x hx
    exact (hx.exists).choose_spec

end IGBlueprint.Lib.N72_8Fin.Wca

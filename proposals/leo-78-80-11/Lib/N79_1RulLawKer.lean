import IGBlueprint.Lib.AeFactor

/-!
# `LawStep`: an integral against a conditional law, known on each event of the condition

`kernel_eq`: if `g` and `v ∘ ℓ` have the same integral on each event `ℓ ∈ E ∩ T`, then `v x` is the conditional mean of `g` at almost every
`x` in `T`. Neither `T` nor `v` is assumed measurable, only their compositions with `ℓ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Law

variable {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] {Q : Measure Ω}
  [IsFiniteMeasure Q] {ℓ : Ω → X}

theorem aem_factor {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] (hℓ : AEMeasurable ℓ Q) {f : X → Z}
    (h : AEMeasurable (fun ω => f (ℓ ω)) Q) : AEMeasurable f (Q.map ℓ) := by
  rw [Measure.map_congr hℓ.ae_eq_mk]
  refine AeFactor.aemeasurable_of_factor hℓ.measurable_mk h.measurable_mk ?_
  filter_upwards [h.ae_eq_mk, hℓ.ae_eq_mk] with ω h1 h2
  rw [← h1, h2]

theorem null_factor (hℓ : AEMeasurable ℓ Q) {T : Set X} (h : NullMeasurableSet {ω | ℓ ω ∈ T} Q) : NullMeasurableSet T (Q.map ℓ) := by
  have h1 : AEMeasurable (fun ω => T.indicator (fun _ => (1:ℝ)) (ℓ ω)) Q :=
    (aemeasurable_const (b := (1:ℝ))).indicator₀ h
  have h2 := (aem_factor hℓ h1).nullMeasurableSet_preimage (measurableSet_singleton (1:ℝ))
  convert h2 using 1
  ext x
  by_cases hx : x ∈ T <;> simp [hx]

theorem setInt_ind {μ : Measure X} {T E : Set X} (hT : NullMeasurableSet T μ) (f : X → ℂ) :
    ∫ x in E, T.indicator f x ∂μ = ∫ x in E ∩ T, f x ∂μ := by
  have h := hT.mono_ac (Measure.restrict_le_self (s := E)).absolutelyContinuous
  rw [integral_indicator₀ h, Measure.restrict_restrict₀ h, inter_comm]

theorem kernel_eq (hℓ : AEMeasurable ℓ Q) {κ : Kernel X Ω} [IsMarkovKernel κ] (hκ : Q.map (fun ω => (ℓ ω, ω)) = (Q.map ℓ) ⊗ₘ κ)
    {T : Set X} (hT : NullMeasurableSet {ω | ℓ ω ∈ T} Q) {v : X → ℂ} (hv : ∀ x ∈ T, ‖v x‖ ≤ 1)
    (hvm : AEMeasurable (fun ω => T.indicator v (ℓ ω)) Q) {g : Ω → ℂ} (hg : Measurable g) (hg1 : ∀ ω, ‖g ω‖ ≤ 1)
    (h : ∀ E, MeasurableSet E → ∫ ω in {ω | ℓ ω ∈ E ∩ T}, g ω ∂Q = ∫ ω in {ω | ℓ ω ∈ E ∩ T}, v (ℓ ω) ∂Q) :
    ∀ᵐ x ∂Q.map ℓ, x ∈ T → ∫ ω, g ω ∂κ x = v x := by
  set μ := Q.map ℓ with hμ
  have hT' : NullMeasurableSet T μ := null_factor hℓ hT
  have hw : AEMeasurable (T.indicator v) μ := aem_factor hℓ hvm
  have hw1 : ∀ x, ‖T.indicator v x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]; exact hv x hx
    · rw [indicator_of_notMem hx]; simp
  have hpair : AEMeasurable (fun ω => (ℓ ω, ω)) Q := hℓ.prodMk aemeasurable_id
  have hku : StronglyMeasurable fun x => ∫ ω, g ω ∂κ x := hg.stronglyMeasurable.integral_kernel
  have hku1 : ∀ x, ‖∫ ω, g ω ∂κ x‖ ≤ 1 := fun x => by
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall hg1)).trans ?_
    simp
  set u : X → ℂ := T.indicator fun x => ∫ ω, g ω ∂κ x with hu
  have hui : Integrable u μ := Integrable.of_bound (hku.aestronglyMeasurable.indicator₀ hT') 1 (Eventually.of_forall fun x => by
    by_cases hx : x ∈ T
    · rw [hu, indicator_of_mem hx]; exact hku1 x
    · rw [hu, indicator_of_notMem hx]; simp)
  have hwi : Integrable (T.indicator v) μ := Integrable.of_bound hw.aestronglyMeasurable 1 (Eventually.of_forall hw1)
  have hae : u =ᵐ[μ] T.indicator v := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hui hwi fun E hE _ => ?_
    obtain ⟨T₁, hT₁, eT⟩ : ∃ T₁, MeasurableSet T₁ ∧ T₁ =ᵐ[μ] T := ⟨toMeasurable μ T, measurableSet_toMeasurable _ _, hT'.toMeasurable_ae_eq⟩
    have hET : MeasurableSet (E ∩ T₁) := hE.inter hT₁
    have eE : (E ∩ T₁ : Set X) =ᵐ[μ] (E ∩ T : Set X) := by
      filter_upwards [eT.mem_iff] with x hx
      exact propext (and_congr_right fun _ => hx)
    have eS : {ω | ℓ ω ∈ E ∩ T₁} =ᵐ[Q] {ω | ℓ ω ∈ E ∩ T} := eventuallyEqSet_iff.2 (ae_of_ae_map hℓ eE.mem_iff)
    have h1 : ∫ x in E, u x ∂μ = ∫ x in E ∩ T₁, ∫ ω, g ω ∂κ x ∂μ := by
      rw [hu, setInt_ind hT']
      exact setIntegral_congr_set eE.symm
    have h2 : ∫ x in E, T.indicator v x ∂μ = ∫ x in E ∩ T₁, T.indicator v x ∂μ := by
      have : ∫ x in E, T.indicator v x ∂μ = ∫ x in E, T.indicator (T.indicator v) x ∂μ := by rw [indicator_indicator, inter_self]
      rw [this, setInt_ind hT']
      exact setIntegral_congr_set eE.symm
    have h3 : ∫ x in E ∩ T₁, ∫ ω, g ω ∂κ x ∂μ = ∫ ω in {ω | ℓ ω ∈ E ∩ T₁}, g ω ∂Q := by
      have hgm : Measurable fun z : X × Ω => g z.2 := hg.comp measurable_snd
      have a := Measure.setIntegral_compProd (μ := μ) (κ := κ) (f := fun z : X × Ω => g z.2) hET MeasurableSet.univ
        (Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun z => hg1 z.2)).integrableOn
      simp only [Measure.restrict_univ] at a
      rw [← a, ← hκ, setIntegral_map (hET.prod MeasurableSet.univ) hgm.aestronglyMeasurable hpair]
      congr 2
      ext ω; simp
    have h4 : ∫ x in E ∩ T₁, T.indicator v x ∂μ = ∫ ω in {ω | ℓ ω ∈ E ∩ T₁}, T.indicator v (ℓ ω) ∂Q :=
      setIntegral_map hET hw.aestronglyMeasurable hℓ
    have h5 : ∫ ω in {ω | ℓ ω ∈ E ∩ T}, T.indicator v (ℓ ω) ∂Q = ∫ ω in {ω | ℓ ω ∈ E ∩ T}, v (ℓ ω) ∂Q := by
      refine setIntegral_congr_ae₀ ?_ (Eventually.of_forall fun ω hω => indicator_of_mem hω.2 v)
      exact ((hℓ.nullMeasurable hE).inter hT)
    rw [h1, h2, h3, h4, setIntegral_congr_set eS, setIntegral_congr_set eS, h5]
    exact h E hE
  filter_upwards [hae] with x hx hxT
  rwa [hu, indicator_of_mem hxT, indicator_of_mem hxT] at hx

end IGBlueprint.Lib.N79_1Rul.Law

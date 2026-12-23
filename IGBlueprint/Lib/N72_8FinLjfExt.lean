import IGBlueprint.Lib.N72_8FinLstExt

/-!
# Node 72.8, `CutFam` and `LandAcc`: the joint law of the past and the field of a stage

`joint_ac`: `ρ` is independent of `g`. If for each value `r` of `ρ` in `E` the law of `Ψ (r, g)` is absolutely continuous with respect to `ν`, then the joint law of `ρ` and
`Ψ (ρ, g)` on `{ρ ∈ E}` is absolutely continuous with respect to the product. `exists_two`: the form of `Lst.exists_ext` for the pair of the past and the field: the new field `g`
of the word agrees with `h₀` in the window, and the joint law of `ρ` and `g` is absolutely continuous with respect to the product.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ljf

open IGBlueprint IGBlueprint.Lib

/-- **The joint law with a function of the past and an independent variable.** -/
theorem joint_ac {Ω X Γ Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Γ] [MeasurableSpace Y] {M : Measure Ω} [IsProbabilityMeasure M]
    {ρ : Ω → X} {g : Ω → Γ} (hρ : Measurable ρ) (hg : AEMeasurable g M) (hi : IndepFun ρ g M) {Ψ : X × Γ → Y} (hΨ : Measurable Ψ) {E : Set X} (hE : MeasurableSet E)
    {ν : Measure Y} [IsFiniteMeasure ν] (h : ∀ r ∈ E, (M.map g).map (fun y => Ψ (r, y)) ≪ ν) :
    (M.restrict (ρ ⁻¹' E)).map (fun x => (ρ x, Ψ (ρ x, g x))) ≪ (M.map ρ).prod ν := by
  have p1 : IsProbabilityMeasure (M.map ρ) := (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (M.map g) := (Measure.isProbabilityMeasure_map_iff hg).2 inferInstance
  have mp : AEMeasurable (fun x => (ρ x, g x)) M := hρ.aemeasurable.prodMk hg
  have hj : M.map (fun x => (ρ x, g x)) = (M.map ρ).prod (M.map g) := (indepFun_iff_map_prod_eq_prod_map_map hρ.aemeasurable hg).1 hi
  have mF : AEMeasurable (fun x => (ρ x, Ψ (ρ x, g x))) (M.restrict (ρ ⁻¹' E)) := (hρ.aemeasurable.prodMk (hΨ.comp_aemeasurable mp)).mono_measure Measure.restrict_le_self
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have h1 : ∀ᵐ r ∂M.map ρ, ν (Prod.mk r ⁻¹' A) = 0 := Measure.measure_ae_null_of_prod_null h0
  have mC : MeasurableSet {q : X × Γ | q.1 ∈ E ∧ (q.1, Ψ q) ∈ A} := (measurable_fst hE).inter ((measurable_fst.prodMk hΨ) hA)
  rw [Measure.map_apply_of_aemeasurable mF hA]
  have h2 : (M.restrict (ρ ⁻¹' E)) ((fun x => (ρ x, Ψ (ρ x, g x))) ⁻¹' A) = M ((fun x => (ρ x, g x)) ⁻¹' {q : X × Γ | q.1 ∈ E ∧ (q.1, Ψ q) ∈ A}) := by
    rw [Measure.restrict_apply' (hρ hE)]
    congr 1
    ext x
    exact and_comm
  rw [h2, ← Measure.map_apply_of_aemeasurable mp mC, hj, Measure.measure_prod_null mC]
  filter_upwards [h1] with r hr
  by_cases hrE : r ∈ E
  · have mr : Measurable fun y : Γ => Ψ (r, y) := hΨ.comp measurable_prodMk_left
    have h3 := h r hrE hr
    rw [Measure.map_apply mr (measurable_prodMk_left hA)] at h3
    exact measure_mono_null (fun y hy => hy.2) h3
  · have : Prod.mk r ⁻¹' {q : X × Γ | q.1 ∈ E ∧ (q.1, Ψ q) ∈ A} = ∅ := eq_empty_of_forall_notMem fun y hy => hrE hy.1
    rw [this]; exact measure_empty

/-- **The field of the word over a known field, jointly with the past.** -/
theorem exists_two {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {k : ℝ} {W : Word} (N : Window) (hπ : Measurable (restrictField N : HField → Fld N))
    {M : Measure Ω} [IsFiniteMeasure M] {l : Measure X} [IsFiniteMeasure l] {ρ : Ω → X} (hρ : Measurable ρ) {h₀ : Ω → Fld N} (hh : AEMeasurable h₀ M)
    (hac : M.map (fun x => (ρ x, h₀ x)) ≪ l.prod ((W.field k).map (restrictField N))) :
    ∃ P : Measure (Ω × HField), IsFiniteMeasure P ∧ P.map Prod.fst = M ∧ P.map (fun y => (ρ y.1, y.2)) ≪ l.prod (W.field k) ∧
      ∀ G : Set (Ω × HField), (∀ᵐ y ∂P, y ∈ G) → ∀ᵐ x ∂M, ∃ g, (x, g) ∈ G ∧ restrictField N g = h₀ x := by
  have hp : IsProbabilityMeasure (W.field k) := N7_1F.isProb_word k W
  set μ := W.field k with hμ
  set ν := μ.map (restrictField N : HField → Fld N) with hν
  have hpν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  set κ : Kernel (Fld N) HField := condDistrib id (restrictField N : HField → Fld N) μ with hκ
  have m2 : Measurable fun g : HField => (restrictField N g, g) := hπ.prodMk measurable_id
  have hj : ν ⊗ₘ κ = μ.map fun g => (restrictField N g, g) := compProd_map_condDistrib hπ.aemeasurable aemeasurable_id
  set h₁ := hh.mk h₀ with hh₁
  have m1 : Measurable h₁ := hh.measurable_mk
  set η : Kernel Ω HField := κ.comap h₁ m1 with hη
  have e1 : M.map (fun x => (ρ x, h₀ x)) = M.map fun x => (ρ x, h₁ x) := Measure.map_congr (hh.ae_eq_mk.mono fun x hx => by show (ρ x, h₀ x) = (ρ x, h₁ x); rw [hx])
  rw [e1] at hac
  have mr : Measurable fun x => (ρ x, h₁ x) := hρ.prodMk m1
  -- the second marginal of the kernel
  have hbar : ∀ B : Set HField, MeasurableSet B → ∫⁻ ξ, κ ξ B ∂ν = μ B := fun B hB => by
    have h2 : (ν ⊗ₘ κ) (univ ×ˢ B) = μ B := by
      rw [hj, Measure.map_apply m2 (MeasurableSet.univ.prod hB)]
      congr 1; ext g; simp
    rw [← h2, Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ]
  have hsup : ∀ᵐ x ∂M, ∀ᵐ g ∂η x, restrictField N g = h₁ x := by
    have mD : MeasurableSet {q : Fld N × HField | restrictField N q.2 = q.1} := measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
    have h2 : ∀ᵐ q ∂ν ⊗ₘ κ, restrictField N q.2 = q.1 := by
      rw [hj]; exact (ae_map_iff m2.aemeasurable mD).2 (ae_of_all _ fun _ => rfl)
    have h3 : ∀ᵐ q ∂l.prod ν, ∀ᵐ g ∂κ q.2, restrictField N g = q.2 := Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ae_of_ae_compProd h2)
    exact ae_of_ae_map mr.aemeasurable (hac.ae_le h3)
  refine ⟨M ⊗ₘ η, inferInstance, Measure.fst_compProd _ _, ?_, fun G hG => ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have mm : Measurable fun y : Ω × HField => (ρ y.1, y.2) := (hρ.comp measurable_fst).prodMk measurable_snd
    have mF : Measurable fun q : X × Fld N => κ q.2 (Prod.mk q.1 ⁻¹' A) :=
      Kernel.measurable_kernel_prodMk_left (κ := κ.comap (Prod.snd : X × Fld N → Fld N) measurable_snd) (t := {z : (X × Fld N) × HField | (z.1.1, z.2) ∈ A})
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hA)
    have h2 : ∀ᵐ q ∂l.prod ν, κ q.2 (Prod.mk q.1 ⁻¹' A) = 0 := by
      refine (lintegral_eq_zero_iff mF).1 ?_
      rw [lintegral_prod _ mF.aemeasurable]
      have h3 : ∀ r, ∫⁻ ξ, κ ξ (Prod.mk r ⁻¹' A) ∂ν = μ (Prod.mk r ⁻¹' A) := fun r => hbar _ (measurable_prodMk_left hA)
      simp only [h3]
      rw [← Measure.prod_apply hA]; exact h0
    rw [Measure.map_apply mm hA, Measure.compProd_apply (mm hA)]
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (mm hA))).2 (ae_of_ae_map mr.aemeasurable (hac.ae_le h2))
  · filter_upwards [Measure.ae_ae_of_ae_compProd hG, hsup, hh.ae_eq_mk] with x a a' b
    obtain ⟨g, h3, h4⟩ := (a.and a').exists
    exact ⟨g, h3, h4.trans b.symm⟩

end IGBlueprint.Lib.N72_8Fin.Ljf

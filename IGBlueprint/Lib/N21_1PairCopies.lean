import IGBlueprint.Lib.N21_1PairConditionalPast

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N21_1Pair

variable {E C : Type*} [MeasurableSpace E] [MeasurableSpace C]

/-- Two conditionally independent samples with the same observed input. -/
def copyLaw (μ : Measure E) (κ : Kernel E C) : Measure (E × C × C) :=
  μ ⊗ₘ (κ ×ₖ κ)

instance copyLaw_probability (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel E C) [IsMarkovKernel κ] :
    IsProbabilityMeasure (copyLaw μ κ) := by unfold copyLaw; infer_instance

theorem copyLaw_left (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel E C) [IsMarkovKernel κ] :
    (copyLaw μ κ).map (fun p : E × C × C => (p.1,p.2.1))=μ ⊗ₘ κ := by
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.map_apply (measurable_fst.prodMk measurable_snd.fst) (hS.prod hT)]
  have he : (fun p : E × C × C => (p.1,p.2.1)) ⁻¹' (S ×ˢ T) = S ×ˢ (T ×ˢ (Set.univ:Set C)) := by ext p; simp
  rw [he,copyLaw,Measure.compProd_apply_prod hS (hT.prod MeasurableSet.univ),Measure.compProd_apply_prod hS hT]
  simp only [Kernel.prod_apply_prod,measure_univ,mul_one]

theorem copyLaw_right (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel E C) [IsMarkovKernel κ] :
    (copyLaw μ κ).map (fun p : E × C × C => (p.1,p.2.2))=μ ⊗ₘ κ := by
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.map_apply (measurable_fst.prodMk measurable_snd.snd) (hS.prod hT)]
  have he : (fun p : E × C × C => (p.1,p.2.2)) ⁻¹' (S ×ˢ T) = S ×ˢ ((Set.univ:Set C) ×ˢ T) := by ext p; simp
  rw [he,copyLaw,Measure.compProd_apply_prod hS (MeasurableSet.univ.prod hT),Measure.compProd_apply_prod hS hT]
  simp only [Kernel.prod_apply_prod,measure_univ,one_mul]

/-- If the one-copy past kernel depends only on past input, the past of
both conditionally independent copies is jointly independent of every
future observation independent of past input. -/
theorem copyLaw_indep_past {A D H : Type*} [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace H]
    {μ : Measure E} [IsProbabilityMeasure μ] {κ : Kernel E C} [IsMarkovKernel κ]
    {U : E → A} {Y : C → D} {G : E → H} (hU : Measurable U) (hY : Measurable Y) (hG : Measurable G)
    {η : Kernel A D} [IsMarkovKernel η]
    (hκ : κ.map Y =ᵐ[μ] η.comap U hU) (hi : IndepFun U G μ) :
    IndepFun (fun p : E × C × C => (U p.1,Y p.2.1,Y p.2.2)) (fun p => G p.1) (copyLaw μ κ) := by
  let Q := copyLaw μ κ
  let F (p : E × C × C) := (U p.1,Y p.2.1,Y p.2.2)
  let Z (p : E × C × C) := G p.1
  have hF : Measurable F := (hU.comp measurable_fst).prodMk
    ((hY.comp measurable_snd.fst).prodMk (hY.comp measurable_snd.snd))
  have hZ : Measurable Z := hG.comp measurable_fst
  have hmapZ : Q.map Z=μ.map G := by
    have he : Q.map (Prod.fst : E × C × C → E)=μ := by unfold Q copyLaw; exact Measure.fst_compProd μ (κ ×ₖ κ)
    change Q.map (G ∘ Prod.fst)=μ.map G
    rw [← Measure.map_map hG measurable_fst,he]
  have hprob (S : Set A) (T R : Set D) (L : Set H) (hS : MeasurableSet S) (hT : MeasurableSet T)
      (hR : MeasurableSet R) (hL : MeasurableSet L) :
      Q (F ⁻¹' (S ×ˢ T ×ˢ R) ∩ Z ⁻¹' L) =
        (∫⁻ a in U ⁻¹' S ∩ G ⁻¹' L, (η (U a)) T * (η (U a)) R ∂μ) := by
    have he : F ⁻¹' (S ×ˢ T ×ˢ R) ∩ Z ⁻¹' L =
        (U ⁻¹' S ∩ G ⁻¹' L) ×ˢ ((Y ⁻¹' T) ×ˢ (Y ⁻¹' R)) := by
      ext p; simp [F,Z,and_assoc,and_left_comm,and_comm]
    rw [he]
    unfold Q copyLaw
    rw [Measure.compProd_apply_prod ((hU hS).inter (hG hL)) ((hY hT).prod (hY hR))]
    simp only [Kernel.prod_apply_prod]
    apply lintegral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self hκ] with e he
    have hT' := congrArg (fun k : Measure D => k T) he
    have hR' := congrArg (fun k : Measure D => k R) he
    rw [Kernel.map_apply' _ hY _ hT,Kernel.comap_apply] at hT'
    rw [Kernel.map_apply' _ hY _ hR,Kernel.comap_apply] at hR'
    rw [hT',hR']
  have hprob₀ (S : Set A) (T R : Set D) (hS : MeasurableSet S) (hT : MeasurableSet T) (hR : MeasurableSet R) :
      Q (F ⁻¹' (S ×ˢ T ×ˢ R)) = ∫⁻ e in U ⁻¹' S, (η (U e)) T * (η (U e)) R ∂μ := by
    simpa only [Set.preimage_univ,inter_univ] using hprob S T R univ hS hT hR MeasurableSet.univ
  apply (indepFun_iff_measure_inter_preimage_eq_mul).2
  intro S L hS hL
  have hlaw : (Q.restrict (Z ⁻¹' L)).map F=(Q.map Z L) • (Q.map F) := by
    apply Measure.ext_prod₃
    intro A₁ D₁ D₂ hA₁ hD₁ hD₂
    rw [Measure.map_apply hF (hA₁.prod (hD₁.prod hD₂)),Measure.restrict_apply (hF (hA₁.prod (hD₁.prod hD₂))),
      Measure.smul_apply,Measure.map_apply hF (hA₁.prod (hD₁.prod hD₂)),hprob _ _ _ _ hA₁ hD₁ hD₂ hL,
      hprob₀ _ _ _ hA₁ hD₁ hD₂,hmapZ,Measure.map_apply hG hL]
    let f (a : A) := A₁.indicator (fun a => η a D₁ * η a D₂) a
    let g (l : H) := L.indicator (fun _ => (1:ℝ≥0∞)) l
    have hf : Measurable f := ((η.measurable_coe hD₁).mul (η.measurable_coe hD₂)).indicator hA₁
    have hg : Measurable g := measurable_const.indicator hL
    have hfg := hi.comp hf hg
    have hh := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf.comp hU) (hg.comp hG) hfg
    have he : (fun e => f (U e)*g (G e)) =
        (U ⁻¹' A₁ ∩ G ⁻¹' L).indicator (fun e => η (U e) D₁*η (U e) D₂) := by
      funext e
      by_cases h₁ : U e ∈ A₁ <;> by_cases h₂ : G e ∈ L <;> simp [f,g,h₁,h₂]
    have he₁ : f ∘ U=(U ⁻¹' A₁).indicator (fun e => η (U e) D₁*η (U e) D₂) := by
      funext e; by_cases he : U e ∈ A₁ <;> simp [f,he]
    have he₂ : g ∘ G=(G ⁻¹' L).indicator (fun _ => (1:ℝ≥0∞)) := by
      funext e; by_cases he : G e ∈ L <;> simp [g,he]
    change (∫⁻ e, f (U e)*g (G e) ∂μ)=(∫⁻ e, (f ∘ U) e ∂μ)*(∫⁻ e, (g ∘ G) e ∂μ) at hh
    rw [he,he₁,he₂,lintegral_indicator ((hU hA₁).inter (hG hL)),
      lintegral_indicator (hU hA₁),lintegral_indicator (hG hL),lintegral_const,Measure.restrict_apply_univ,one_mul] at hh
    exact hh.trans (mul_comm _ _)
  have hh := congrArg (fun m : Measure (A × D × D) => m S) hlaw
  rw [Measure.map_apply hF hS,Measure.restrict_apply (hF hS),Measure.smul_apply,Measure.map_apply hF hS,Measure.map_apply hZ hL] at hh
  exact hh.trans (mul_comm _ _)

end IGBlueprint.Lib.N21_1Pair

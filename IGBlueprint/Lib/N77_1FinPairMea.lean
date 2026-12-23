import IGBlueprint.Lib.N29_8PlaneFib
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N27_1FinRdF
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N26_1FinBank
import IGBlueprint.Lib.RMkGiven

/-!
# Node 77.1: laws on images, and null sets in the fibres

`aem_of_comp`: a map is a.e. measurable for an image law if the composition is. `law_of_comp`, `indep_of_comp`: laws and independence
pass to an image law. `given_fibre`: an almost sure relation of the two data holds in almost every fibre.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe ae_map_of_ae')

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- **A map is a.e. measurable for an image law if the composition is.** -/
theorem aem_of_comp [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z] {μ : Measure Ω} [IsFiniteMeasure μ] (hμ : StdAe μ)
    {f : Ω → Y} (hf : AEMeasurable f μ) {g : Y → Z} (h : AEMeasurable (fun x => g (f x)) μ) : AEMeasurable g (μ.map f) := by
  obtain ⟨k,hk,hke⟩ := N26_1Fin.inj_factor hμ hf h (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl)
    (E := univ) (ae_of_all _ fun _ => mem_univ _) fun x _ y _ hxy => congrArg g hxy
  exact ⟨k,hk,N26_1Fin.ae_push hμ hf (q := fun y => g y = k y) hke⟩

theorem law_of_comp [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z] {μ : Measure Ω} [IsFiniteMeasure μ] (hμ : StdAe μ)
    {f : Ω → Y} (hf : AEMeasurable f μ) {g : Y → Z} {ν : Measure Z} (h : HasLawOn μ (fun x => g (f x)) ν) : HasLawOn (μ.map f) g ν := by
  have h1 := aem_of_comp hμ hf h.1
  exact ⟨h1,by rw [AEMeasurable.map_map_of_aemeasurable h1 hf]; exact h.2⟩

theorem indep_of_comp [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : StdAe μ)
    {f : Ω → Y} (hf : AEMeasurable f μ) {n : ℕ} {g : Fin n → Y → Z} (hg : ∀ i, AEMeasurable (fun x => g i (f x)) μ)
    (h : iIndepFun (fun i x => g i (f x)) μ) : iIndepFun g (μ.map f) := by
  have hp : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  have h1 := fun i => aem_of_comp hμ hf (hg i)
  rw [iIndepFun_iff_map_fun_eq_pi_map h1]
  rw [iIndepFun_iff_map_fun_eq_pi_map hg] at h
  rw [AEMeasurable.map_map_of_aemeasurable (AEMeasurable.of_eval h1) hf]
  refine h.trans (congrArg _ (funext fun i => ?_))
  exact (AEMeasurable.map_map_of_aemeasurable (h1 i) hf).symm

/-- **An almost sure relation in the fibres.** The second space is standard on a Borel set of full measure. -/
theorem given_fibre [StandardBorelSpace X] {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {c : Y → S} {d : S → Y}
    (hc : Measurable c) (hd : Measurable d) {P : Measure Ω} [IsProbabilityMeasure P] (hP : StdAe P) {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) {E : Set Y} (hE : MeasurableSet E) (hdc : ∀ y ∈ E, d (c y) = y)
    (hG : ∀ᵐ x ∂P, G x ∈ E) {q : X → Y → Prop} (hq : ∀ᵐ x ∂P, q (F x) (G x)) :
    ∀ᵐ x ∂P, StdAe (K (F x)) ∧ ∀ᵐ y ∂K (F x), y ∈ E ∧ q (F x) y := by
  -- the good set
  have a1 : ∀ᵐ x ∂P, ∀ᵐ y ∂K (F x), y ∈ E := by
    have h1 := h.2.2.2.2 univ Eᶜ MeasurableSet.univ hE.compl
    have h2 : P {ω | F ω ∈ univ ∧ G ω ∈ Eᶜ} = 0 := measure_mono_null (fun x hx => hx.2) (ae_iff.1 hG)
    rw [h2,preimage_univ,Measure.restrict_univ] at h1
    have h3 : AEMeasurable (fun ω => K (F ω) Eᶜ) P :=
      ((Measure.measurable_coe hE.compl).comp_aemeasurable h.2.2.1).comp_aemeasurable h.1
    filter_upwards [(lintegral_eq_zero_iff' h3).1 h1.symm] with x hx using hx
  -- the coded pair
  have hn : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty S := hn.map fun x => c (G x)
  have : Nonempty X := hn.map F
  have hY : AEMeasurable (fun x => (F x,c (G x))) P := h.1.prodMk (hc.comp_aemeasurable h.2.1)
  have hQ : IsProbabilityMeasure (P.map fun x => (F x,c (G x))) := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  obtain ⟨ν,κ,hν,hκ,hdis⟩ := N29_8Plane.exists_disint (P.map fun x => (F x,c (G x)))
  have g0 : Given (P.map fun x => (F x,c (G x))) (fun z => (id z).1) (fun z => (id z).2) κ :=
    N29_8Plane.given_of_disint measurable_id (by rw [Measure.map_id]; exact hdis)
  have g1 : Given P F (fun x => c (G x)) κ := N73_1Fin.given_pull hY g0
  have g2 := N73_1Fin.given_map_right h hc
  have a2 := N27_1Fin.given_unique g1 g2 (N24_2Fin.stdAe_std _)
  have a3 : ∀ᵐ z ∂P.map fun x => (F x,c (G x)), q z.1 (d z.2) := by
    refine N26_1Fin.ae_push hP hY (q := fun z => q z.1 (d z.2)) ?_
    filter_upwards [hq,hG] with x h1 h2
    show q (F x) (d (c (G x)))
    rwa [hdc _ h2]
  have hfst : ν = P.map F := by
    have h1 : (P.map fun x => (F x,c (G x))).map Prod.fst = ν := by rw [hdis]; exact Measure.fst_compProd ν κ
    rw [←h1,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hY]; rfl
  rw [hdis] at a3
  have a4 := Measure.ae_ae_of_ae_compProd a3
  rw [hfst] at a4
  filter_upwards [a1,a2,ae_of_ae_map h.1 a4] with x b1 b2 b3
  refine ⟨⟨S,inferInstance,inferInstance,c,d,hc,hd,b1.mono hdc⟩,?_⟩
  rw [b2] at b3
  filter_upwards [b1,ae_of_ae_map hc.aemeasurable b3] with y h1 h2
  refine ⟨h1,?_⟩
  rwa [hdc _ h1] at h2

/-- A disintegration has a Borel version with probability values. -/
theorem given_borel {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) :
    ∃ K' : X → Measure Y, Measurable K' ∧ (∀ a, IsProbabilityMeasure (K' a)) ∧ Given P F G K' ∧ ∀ᵐ x ∂P, K' (F x) = K (F x) := by
  classical
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P
  have hm := h.2.2.1
  have hS : MeasurableSet {a | IsProbabilityMeasure (hm.mk K a)} := by
    have : {a | IsProbabilityMeasure (hm.mk K a)} = (fun a => hm.mk K a univ) ⁻¹' {1} := by
      ext a; exact isProbabilityMeasure_iff
    rw [this]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hm.measurable_mk) (measurableSet_singleton 1)
  let K' : X → Measure Y := fun a => if IsProbabilityMeasure (hm.mk K a) then hm.mk K a else Measure.dirac (G x₀)
  have hK' : Measurable K' := Measurable.ite hS hm.measurable_mk measurable_const
  have he : ∀ᵐ a ∂P.map F, K a = K' a := by
    filter_upwards [hm.ae_eq_mk,h.2.2.2.1] with a h1 h2
    have h3 : IsProbabilityMeasure (hm.mk K a) := h1 ▸ h2
    show K a = if _ then _ else _
    rw [ite_eq_left h3,h1]
  have hKp : ∀ a, IsProbabilityMeasure (K' a) := fun a => by
    show IsProbabilityMeasure (if _ then _ else _)
    split_ifs with h1
    · exact h1
    · exact Measure.dirac.isProbabilityMeasure
  have he' : ∀ᵐ x ∂P, K' (F x) = K (F x) := (ae_of_ae_map h.1 he).mono fun x hx => hx.symm
  refine ⟨K',hK',hKp,⟨h.1,h.2.1,hK'.aemeasurable,ae_of_all _ hKp,fun A B hA hB => ?_⟩,he'⟩
  refine (h.2.2.2.2 A B hA hB).trans (lintegral_congr_ae (ae_restrict_of_ae (he'.mono fun x hx => ?_)))
  show K (F x) B = K' (F x) B
  rw [hx]

end IGBlueprint.Lib.N77_1Fin

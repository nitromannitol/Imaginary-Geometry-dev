import IGBlueprint.Lib.N14_4Persist
import IGBlueprint.Lib.N14_4Coarsen

/-!
# Node 14.4: conditional laws of glued measures

`given_of_pull`: a conditional law whose kernel is only measurable along the sample space. `given_of_fib`: a conditional law
in almost every fibre of `m ⊗ₘ β` is one for the whole law. `given_add`: an addition drawn from a kernel of the
conditioning data leaves a conditional law unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4FinEx
open IGBlueprint IGBlueprint.Lib.N14_4

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem given_of_pull [StandardBorelSpace Ω] [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsFiniteMeasure P] {U : Ω → X} {G : Ω → Y} (hU : Measurable U) (hG : Measurable G) {K : X → Measure Y}
    (hA : AEMeasurable (fun ω => K (U ω)) P)
    (hr : ∀ (E : Set X) (B : Set Y), MeasurableSet E → MeasurableSet B →
      P {ω | U ω ∈ E ∧ G ω ∈ B} = ∫⁻ ω in U ⁻¹' E, K (U ω) B ∂P) : Given P U G K := by
  let Q := hA.mk (fun ω => K (U ω))
  have hQ : Measurable Q := hA.measurable_mk
  have heq : ∀ᵐ ω ∂P, Q ω = K (U ω) := hA.ae_eq_mk.symm
  have hrect (A : Set X) (B : Set Y) (hA' : MeasurableSet A) (hB : MeasurableSet B) :
      P {ω | U ω ∈ A ∧ G ω ∈ B} = ∫⁻ ω in U ⁻¹' A, Q ω B ∂P := by
    rw [hr A B hA' hB]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae heq] with ω hω
    rw [hω]
  have hcond := AeFactor.conditional_of_ae (π := id) measurable_id hU (G := G) hG
    (Eventually.of_forall fun _ => rfl) (fun B hB => (Measure.measurable_coe hB).comp hQ)
    heq hrect (R := fun z Q => Q = K z) heq
  simp only [Measure.map_id] at hcond
  obtain ⟨κ, hκ, hκK⟩ := hcond
  exact N14_1.given_kernel_congr hκ hκK

/-- **From the fibres to the glued law.** -/
theorem given_of_fib [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] {m : Measure X}
    [IsFiniteMeasure m] (β : Kernel X (Y × Z)) [IsMarkovKernel β] {K : X × Z → Measure Y}
    (hA : AEMeasurable (fun ω : X × (Y × Z) => K (ω.1, ω.2.2)) (m ⊗ₘ β))
    (h : ∀ᵐ x ∂m, Given (β x) Prod.snd Prod.fst fun z => K (x, z)) :
    Given (m ⊗ₘ β) (fun ω => (ω.1, ω.2.2)) (fun ω => ω.2.1) K := by
  have hU : Measurable fun ω : X × (Y × Z) => (ω.1, ω.2.2) := by fun_prop
  have hG : Measurable fun ω : X × (Y × Z) => ω.2.1 := by fun_prop
  refine given_of_pull hU hG hA fun E B hE hB => ?_
  let Q := hA.mk
  have hQ : Measurable Q := hA.measurable_mk
  have heq : ∀ᵐ ω ∂m ⊗ₘ β, K (ω.1, ω.2.2) = Q ω := hA.ae_eq_mk
  have hS : MeasurableSet ((fun ω : X × (Y × Z) => (ω.1, ω.2.2)) ⁻¹' E) := hU hE
  have hQB : Measurable fun ω => Q ω B := (Measure.measurable_coe hB).comp hQ
  have e1 : ∫⁻ ω in (fun ω : X × (Y × Z) => (ω.1, ω.2.2)) ⁻¹' E, K (ω.1, ω.2.2) B ∂(m ⊗ₘ β) =
      ∫⁻ x, ∫⁻ yz, ((fun ω : X × (Y × Z) => (ω.1, ω.2.2)) ⁻¹' E).indicator (fun ω => Q ω B) (x, yz) ∂β x ∂m := by
    rw [← Measure.lintegral_compProd (hQB.indicator hS), lintegral_indicator hS]
    exact lintegral_congr_ae ((ae_restrict_of_ae heq).mono fun ω hω => by show K _ B = _; rw [hω])
  rw [e1]
  refine (Measure.compProd_apply (hS.inter (hG hB))).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [h, Measure.ae_ae_of_ae_compProd heq] with x hx hq
  have hEx : MeasurableSet {z | (x, z) ∈ E} := measurable_prodMk_left hE
  refine (hx.2.2.2.2 _ B hEx hB).trans ?_
  rw [← lintegral_indicator (measurable_snd hEx)]
  refine lintegral_congr_ae (hq.mono fun yz hyz => ?_)
  show (Prod.snd ⁻¹' {z | (x, z) ∈ E}).indicator (fun yz : Y × Z => K (x, yz.2) B) yz =
    ((fun ω : X × (Y × Z) => (ω.1, ω.2.2)) ⁻¹' E).indicator (fun ω => Q ω B) (x, yz)
  by_cases hm : (x, yz.2) ∈ E
  · rw [indicator_of_mem (show yz ∈ Prod.snd ⁻¹' {z | (x, z) ∈ E} from hm),
      indicator_of_mem (show (x, yz) ∈ (fun ω : X × (Y × Z) => (ω.1, ω.2.2)) ⁻¹' E from hm)]
    exact congrArg (fun q : Measure Y => q B) hyz
  · rw [indicator_of_notMem (show yz ∉ Prod.snd ⁻¹' {z | (x, z) ∈ E} from hm),
      indicator_of_notMem (show (x, yz) ∉ (fun ω : X × (Y × Z) => (ω.1, ω.2.2)) ⁻¹' E from hm)]

/-- **An addition which depends only on the conditioning data** does not change a conditional law. -/
theorem given_add [StandardBorelSpace Ω] [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G) {K : X → Measure Y}
    (h : Given P F G K) (η : Kernel X Z) [IsMarkovKernel η] :
    Given (P ⊗ₘ (η.comap F hF)) (fun p => (F p.1, p.2)) (fun p => G p.1) (fun q => K q.1) := by
  have hU : Measurable fun p : Ω × Z => (F p.1, p.2) := (hF.comp measurable_fst).prodMk measurable_snd
  have hfst : (P ⊗ₘ (η.comap F hF)).map Prod.fst = P := Measure.fst_compProd P _
  have hA0 : AEMeasurable (fun ω => K (F ω)) P := h.2.2.1.comp_measurable hF
  have hA : AEMeasurable (fun p : Ω × Z => K (F p.1)) (P ⊗ₘ (η.comap F hF)) := by
    rw [← hfst] at hA0; exact hA0.comp_measurable measurable_fst
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd h
  have hκP : ∀ᵐ p ∂(P ⊗ₘ (η.comap F hF)), κ (F p.1) = K (F p.1) := by
    have h1 : ∀ᵐ ω ∂P, κ (F ω) = K (F ω) := ae_of_ae_map hF.aemeasurable hκK
    rw [← hfst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  refine given_of_pull hU (hG.comp measurable_fst) hA fun E B hE hB => ?_
  have hs : MeasurableSet ((fun p : Ω × Z => (F p.1, p.2)) ⁻¹' E) := hU hE
  have hη : Measurable fun x => η x (Prod.mk x ⁻¹' E) := Kernel.measurable_kernel_prodMk_left hE
  have hκB : Measurable fun x => κ x B := κ.measurable_coe hB
  have hg : Measurable fun q : X × Y => η q.1 (Prod.mk q.1 ⁻¹' E) * B.indicator 1 q.2 :=
    (hη.comp measurable_fst).mul ((measurable_one.indicator hB).comp measurable_snd)
  have e1 : ∫⁻ p in (fun p : Ω × Z => (F p.1, p.2)) ⁻¹' E, K (F p.1) B ∂(P ⊗ₘ (η.comap F hF)) =
      ∫⁻ ω, κ (F ω) B * η (F ω) (Prod.mk (F ω) ⁻¹' E) ∂P := by
    have hf : Measurable fun p : Ω × Z => κ (F p.1) B := hκB.comp (hF.comp measurable_fst)
    rw [lintegral_congr_ae ((ae_restrict_of_ae hκP).mono fun p hp => by rw [← hp]), ← lintegral_indicator hs,
      Measure.lintegral_compProd (hf.indicator hs)]
    refine lintegral_congr fun ω => ?_
    have : ∀ z, ((fun p : Ω × Z => (F p.1, p.2)) ⁻¹' E).indicator (fun p => κ (F p.1) B) (ω, z) =
        (Prod.mk (F ω) ⁻¹' E).indicator (fun _ => κ (F ω) B) z := fun z => rfl
    simp_rw [this]
    rw [lintegral_indicator (measurable_prodMk_left hE), setLIntegral_const]
    rfl
  have e2 : (P ⊗ₘ (η.comap F hF)) {p | (F p.1, p.2) ∈ E ∧ G p.1 ∈ B} =
      ∫⁻ ω, η (F ω) (Prod.mk (F ω) ⁻¹' E) * B.indicator 1 (G ω) ∂P := by
    refine (Measure.compProd_apply (hs.inter ((hG.comp measurable_fst) hB))).trans ?_
    refine lintegral_congr fun ω => ?_
    show η (F ω) {z | (F ω, z) ∈ E ∧ G ω ∈ B} = _
    by_cases hm : G ω ∈ B
    · rw [indicator_of_mem hm, Pi.one_apply, mul_one]
      congr 1; ext z; simp [hm]
    · rw [indicator_of_notMem hm, mul_zero]
      have : {z | (F ω, z) ∈ E ∧ G ω ∈ B} = ∅ := by ext z; simp [hm]
      rw [this, measure_empty]
  show (P ⊗ₘ (η.comap F hF)) {p | (F p.1, p.2) ∈ E ∧ G p.1 ∈ B} = _
  rw [e1, e2]
  have e3 := lintegral_map (μ := P) hg (hF.prodMk hG)
  rw [← e3, hpair, Measure.lintegral_compProd hg]
  refine Eq.trans ?_ (lintegral_map (μ := P) (hκB.mul hη) hF)
  refine lintegral_congr fun x => ?_
  show ∫⁻ y, η x (Prod.mk x ⁻¹' E) * B.indicator 1 y ∂κ x = κ x B * η x (Prod.mk x ⁻¹' E)
  rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB, mul_comm]

end IGBlueprint.Lib.N14_4FinEx

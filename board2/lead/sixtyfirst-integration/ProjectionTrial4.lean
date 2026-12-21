import IGBlueprint.Lib.N4_1Graph
import IGBlueprint.Lib.N4_1Gauss
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ConditionalExpectation
import IGBlueprint.Lib.N4_1Proj
import IGBlueprint.Lib.N2_2PTest3
import IGBlueprint.Lib.N21_3Char


/-! In a projection test the discarded coordinates are independent of
both the safe record and its avoidance marker. An independent extra
coordinate can then be removed from the deterministic record graph. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N42_1MarkedProjection

variable {Ω E R Y : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace R] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A characteristic-function equality on every observation event
identifies the independent law of the coordinate on that event. -/
theorem indep_of_character_integrals {A : Ω → E} {Z : Ω → Y} (hA : Measurable A) (hZ : Measurable Z)
    (h : ∀ B : Set Y, MeasurableSet B → ∀ t : E,
      ∫ ω in Z ⁻¹' B, cexp (((⟪A ω,t⟫ : ℝ) : ℂ)*I) ∂P =
        ∫ _ω in Z ⁻¹' B, charFun (P.map A) t ∂P) : IndepFun Z A P := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun B C hB hC => ?_
  have he : (P.restrict (Z ⁻¹' B)).map A = P (Z ⁻¹' B) • P.map A := by
    haveI : IsFiniteMeasure (P (Z ⁻¹' B) • P.map A) := ⟨by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply,integral_map hA.aemeasurable (N4_1.continuous_char t).aestronglyMeasurable,
      charFun_apply,integral_smul_measure,← charFun_apply]
    simpa only [setIntegral_const,Complex.real_smul,measureReal_def] using h B hB t
  have hc := congrArg (fun μ : Measure E => μ C) he
  rwa [Measure.map_apply hA hC,Measure.restrict_apply (hA hC),inter_comm,
    Measure.smul_apply,smul_eq_mul,Measure.map_apply hA hC] at hc

/-- If the observation discloses the safe record on `S` and a function
of the retained coordinates on the complement, then the safe conditional
character and the unconditional retained-coordinate character imply
independence of the whole marked observation from the discarded coordinate. -/
theorem indep_marked_of_safe_character {A : Ω → E} {r : Ω → R} {Z : Ω → Y}
    (hA : Measurable A) (hr : Measurable r) {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) (hR : Measurable[G] r) (hZ : Measurable[G] Z)
    {S : Set Ω} (hS : MeasurableSet[G] S) {fallback : R → Y} (hf : Measurable fallback)
    (hfall : ∀ ω ∉ S, Z ω = fallback (r ω))
    (hχ : letI := mΩ; ∀ t : E, ∀ᵐ ω ∂P, ω ∈ S →
      P[fun ω' => cexp (((⟪A ω',t⟫ : ℝ) : ℂ)*I) | G] ω = charFun (P.map A) t)
    (hχR : letI := mΩ; ∀ t : E, P[fun ω => cexp (((⟪A ω,t⟫ : ℝ) : ℂ)*I) | MeasurableSpace.comap r inferInstance] =ᵐ[P]
      fun _ => charFun (P.map A) t) : letI := mΩ; IndepFun Z A P := by
  letI := mΩ
  refine indep_of_character_integrals hA (hZ.mono hG le_rfl) fun B hB t => ?_
  let χ : Ω → ℂ := fun ω => cexp (((⟪A ω,t⟫ : ℝ) : ℂ)*I)
  let c := charFun (P.map A) t
  have hint : Integrable χ P := N4_1.integrable_char hA t
  have hc : Integrable (fun _ : Ω => c) P := integrable_const _
  have hsafe (D : Set Ω) (hD : MeasurableSet[G] D) (hDS : D ⊆ S) :
      ∫ ω in D, χ ω ∂P = ∫ _ω in D, c ∂P := by
    rw [← setIntegral_condExp hG hint hD]
    refine setIntegral_congr_ae (hG _ hD) ?_
    filter_upwards [hχ t] with ω hω hDω
    exact hω (hDS hDω)
  let D := Z ⁻¹' B
  let C := (fallback ∘ r) ⁻¹' B
  have hD : MeasurableSet[G] D := hZ hB
  have hC : MeasurableSet[MeasurableSpace.comap r inferInstance] C := ⟨fallback ⁻¹' B,hf hB,rfl⟩
  have hCG : MeasurableSet[G] C := (hf.comp hR) hB
  have hCeq : ∫ ω in C, χ ω ∂P = ∫ _ω in C, c ∂P := by
    rw [← setIntegral_condExp hr.comap_le hint hC]
    exact setIntegral_congr_ae (hr.comap_le _ hC) ((hχR t).mono fun ω hω _ => hω)
  have hDS := hsafe (D ∩ S) (hD.inter hS) inter_subset_right
  have hCS := hsafe (C ∩ S) (hCG.inter hS) inter_subset_right
  have hdiff : D \ S = C \ S := by
    ext ω
    by_cases hω : ω ∈ S
    · simp [hω]
    · simp [D,C,hω,hfall ω hω]
  have hCs : ∫ ω in C \ S, χ ω ∂P = ∫ _ω in C \ S, c ∂P := by
    have h1 := integral_inter_add_sdiff (μ := P) (s := C) (f := χ) (hG _ hS) hint.integrableOn
    have h2 := integral_inter_add_sdiff (μ := P) (s := C) (f := fun _ => c) (hG _ hS) hc.integrableOn
    rw [hCS,hCeq,← h2] at h1
    exact add_left_cancel h1
  change ∫ ω in D, χ ω ∂P = ∫ _ω in D, c ∂P
  rw [← integral_inter_add_sdiff (μ := P) (s := D) (f := χ) (hG _ hS) hint.integrableOn,
    ← integral_inter_add_sdiff (μ := P) (s := D) (f := fun _ => c) (hG _ hS) hc.integrableOn,hDS,hdiff,hCs]

end IGBlueprint.Lib.N42_1MarkedProjection

#print axioms IGBlueprint.Lib.N42_1MarkedProjection.indep_of_character_integrals
#print axioms IGBlueprint.Lib.N42_1MarkedProjection.indep_marked_of_safe_character

/-! Recovery of the marked safe observation from the orthogonal remainder.
The observation on the unsafe event is included in the independent graph. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N42_1ProjectionRecover

open N42_1MarkedProjection

variable {Y : Type} [MeasurableSpace Y] [MeasurableEq Y]

/-- A deterministic record with an initial and stopped projection law can
be recovered on the safe event, with the unsafe outcome also observed. -/
theorem recovers_of_projection {P : Measure HField} [IsProbabilityMeasure P]
    {z : HField → Y} (hz : Measurable z) {A : HField → Set ℂ} {m : ℂ → ℝ}
    (hPT : ProjectionTest P (observed z) id m A)
    (hInit : ProjectionTest P (⊥ : MeasurableSpace HField) id m (fun _ => H))
    {n : ℕ} {v : Fin n → HTest} (hv : OrthonormalTests v)
    (hS : MeasurableSet[observed z] {g | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A g}) :
    Recovers P (remainder v m) (fun g => if ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A g then some (z g) else none) := by
  let mF : MeasurableSpace HField := inferInstance
  let S : Set HField := {g | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A g}
  let r := remainder v m
  let E := EuclideanSpace ℝ (Fin n)
  let e : (Fin n → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let a (g : HField) : E := e (coefficients v m g)
  let Z (g : HField) : Bool × Y := if g ∈ S then (true,z g) else (false,z 0)
  let J := observed z ⊔ observed r
  letI := mF
  let F (g : HField) := (Z g,r g)
  have hr : Measurable r := N4_1.measurable_remainder v m
  have ha : Measurable a := e.measurable.comp (N4_1.measurable_coefficients v m)
  have hJ : J ≤ (inferInstance : MeasurableSpace HField) := sup_le hz.comap_le hr.comap_le
  have hleft : observed z ≤ J := le_sup_left
  have hSJ : MeasurableSet[J] S := hleft S hS
  have hRJ : Measurable[J] r := (comap_measurable r).mono le_sup_right le_rfl
  have hZJ : Measurable[J] Z := by
    letI := J
    exact Measurable.ite hSJ (measurable_const.prodMk ((comap_measurable z).mono hleft le_rfl)) measurable_const
  have hFJ : Measurable[J] F := hZJ.prodMk hRJ
  have hinner (g : HField) (t : E) : ⟪a g,t⟫ = ∑ i, t i * coefficients v m g i := by
    simp only [a,e,PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
    rfl
  let c (t : E) := charGaussian 0 (∑ i, (t i)^2)
  have hi (t : E) : P[fun g => cexp (((⟪a g,t⟫ : ℝ) : ℂ)*I) | observed r] =ᵐ[P] fun _ => c t := by
    have h := hInit n v hv (fun i => t i)
    simp only [id_eq,Function.comp_id,bot_sup_eq] at h
    filter_upwards [h] with g hg
    simpa only [hinner,c,cis] using hg (fun i => (v i).tsupport_subset)
  have hc (t : E) : charFun (P.map a) t = c t := by
    rw [charFun_apply,integral_map ha.aemeasurable (N4_1.continuous_char t).aestronglyMeasurable]
    have he := N4_1.setIntegral_char_eq hr.comap_le ha hi MeasurableSet.univ t
    rwa [Measure.restrict_univ,probReal_univ,ofReal_one,one_mul] at he
  have hχ (t : E) : ∀ᵐ g ∂P, g ∈ S → P[fun g' => cexp (((⟪a g',t⟫ : ℝ) : ℂ)*I) | J] g = charFun (P.map a) t := by
    have h := hPT n v hv (fun i => t i)
    simp only [id_eq,Function.comp_id] at h
    filter_upwards [h] with g hg hs
    simpa only [hinner,hc,c,cis,J,r] using hg hs
  have hχR (t : E) : P[fun g => cexp (((⟪a g,t⟫ : ℝ) : ℂ)*I) | observed r] =ᵐ[P]
      fun _ => charFun (P.map a) t := by rw [hc]; exact hi t
  have hfback : Measurable fun x : HField => ((false,z 0),x) := measurable_const.prodMk measurable_id
  have hind : IndepFun F a P := indep_marked_of_safe_character ha hr hJ hRJ hFJ hSJ hfback
    (fun g hg => by simp [F,Z,hg]) hχ hχR
  have hZm := hZJ.mono hJ le_rfl
  let assemble (p : HField × E) : HField := p.1+∑ i : Fin n, (p.2 i) • regular hWin (v i)
  have hassm : Measurable assemble := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    have he : (fun p => assemble p φ) = fun p : HField × E => p.1 φ + ∑ i : Fin n, p.2 i * regular hWin (v i) φ := by
      funext p
      simp only [assemble,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [he]
    refine ((N25_2.measurable_eval φ).comp measurable_fst).add (Finset.measurable_sum _ fun i _ => ?_)
    exact (((measurable_pi_apply i).comp e.symm.measurable).comp measurable_snd).mul_const _
  have hass (g : HField) : assemble (r g,a g) = g := by
    change g-(∑ i, coefficients v m g i • regular hWin (v i)) +
      (∑ i, coefficients v m g i • regular hWin (v i)) = g
    abel
  haveI : MeasurableEq (Bool × Y) := by
    constructor
    have he : diagonal (Bool × Y) = {p : (Bool × Y) × (Bool × Y) | p.1.1 = p.2.1} ∩
        {p : (Bool × Y) × (Bool × Y) | p.1.2 = p.2.2} := by
      ext p
      simp [Prod.ext_iff]
    rw [he]
    exact (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))
  obtain ⟨G,hG,hGe⟩ := N4_1.exists_graph_of_indepFun hZm hr ha (hZm.comp hassm)
    (ae_of_all P fun g => (congrArg Z (hass g)).symm) hind
  let decode (p : Bool × Y) : Option Y := if p.1 then some p.2 else none
  have hd : Measurable decode := Measurable.ite (measurable_fst (measurableSet_singleton true))
    (N21_3.measurable_some_comp measurable_snd) measurable_const
  refine ⟨hr.aemeasurable,decode ∘ G,hd.comp hG,hGe.mono fun g hg => ?_⟩
  change decode (G (r g)) = _
  rw [← hg]
  by_cases hs : g∈S <;> simp [decode,Z,hs,S] at *

end IGBlueprint.Lib.N42_1ProjectionRecover

#print axioms IGBlueprint.Lib.N42_1ProjectionRecover.recovers_of_projection

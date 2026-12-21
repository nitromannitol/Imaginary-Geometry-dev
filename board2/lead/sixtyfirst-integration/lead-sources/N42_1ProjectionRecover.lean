import IGBlueprint.Lib.N42_1MarkedProjection
import IGBlueprint.Lib.N4_1Proj
import IGBlueprint.Lib.N2_2PTest3
import IGBlueprint.Lib.N21_3Char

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
  by_cases hs : ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A g <;> simp [decode,Z,S,hs]

end IGBlueprint.Lib.N42_1ProjectionRecover

#print axioms IGBlueprint.Lib.N42_1ProjectionRecover.recovers_of_projection

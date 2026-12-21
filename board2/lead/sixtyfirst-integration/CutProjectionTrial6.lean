import IGBlueprint.Boundary
import IGBlueprint.Lib.N25_2GffLaw
import InteractingSLE.Impl.ForceBoundaryData
import Mathlib.Data.List.OfFn
import InteractingSLE.Frozen.Spec.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
import InteractingSLE.Spec.Exist.FlowField
import InteractingSLE.Spec.Restart.RetPlumbLine
import IGBlueprint.Lib.N4_1Graph
import IGBlueprint.Lib.N4_1Gauss
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ConditionalExpectation
import IGBlueprint.Lib.N4_1Proj
import IGBlueprint.Lib.N2_2PTest3
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N21_3TestMean
import IGBlueprint.Lib.N2_2Clause
import IGBlueprint.Lib.N4_1Avoid
import IGBlueprint.Lib.N4_5K

/-! Exact boundary heights and harmonic means for the word of a piecewise
constant field at a translated root and a changed angle. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open InteractingSLE
open scoped Classical

namespace IGBlueprint.Lib.N42_1WordField


/-- The bounded harmonic extension used in `Steps.law` is the actual one. -/
theorem steps_mean_spec {b : Steps} (hb : b.valid) :
    IsBoundedHarmonicExtension b.value b.changes b.mean := by
  obtain ⟨u,hu,-⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  exact Classical.epsilon_spec ⟨u,hu⟩

/-- The `List.ofFn` force word retains the exact boundary data of its indexed
flow-line word. -/
theorem word_heights (b : Steps) (k x θ : ℝ) :
    (b.word k x θ).heights k =
      forceBoundaryData k (flowLineRhoL k b.value b.changes x θ)
        (flowLineRhoR k b.value b.changes x θ) (flowLineXL b.value b.changes x)
        (flowLineXR b.value b.changes x) := by
  funext y
  unfold Word.heights
  refine Restart.RetAux79.forceBoundaryData_eq_of_cast
    (show (b.word k x θ).left.length = flowLineNL b.value b.changes x by simp [Steps.word])
    (show (b.word k x θ).right.length = flowLineNR b.value b.changes x by simp [Steps.word])
    ?_ ?_ ?_ ?_ y
  · intro i
    exact congrArg Prod.snd (List.get_ofFn (fun j => (flowLineXL b.value b.changes x j,
      flowLineRhoL k b.value b.changes x θ j)) i)
  · intro i
    exact congrArg Prod.snd (List.get_ofFn (fun j => (flowLineXR b.value b.changes x j,
      flowLineRhoR k b.value b.changes x θ j)) i)
  · intro i
    exact congrArg Prod.fst (List.get_ofFn (fun j => (flowLineXL b.value b.changes x j,
      flowLineRhoL k b.value b.changes x θ j)) i)
  · intro i
    exact congrArg Prod.fst (List.get_ofFn (fun j => (flowLineXR b.value b.changes x j,
      flowLineRhoR k b.value b.changes x θ j)) i)

/-- The same reindexing preserves every marked vertex, including zero. -/
theorem word_marks (b : Steps) (k x θ : ℝ) : (b.word k x θ).marks =
    forceJumpSet (flowLineXL b.value b.changes x) (flowLineXR b.value b.changes x) := by
  have el : range (b.word k x θ).xL = range (flowLineXL b.value b.changes x) := by
    have h : (b.word k x θ).left.length = flowLineNL b.value b.changes x := by simp [Steps.word]
    have he : (b.word k x θ).xL = fun i => flowLineXL b.value b.changes x (Fin.cast h i) := by
      funext i
      exact congrArg Prod.fst (List.get_ofFn (fun j => (flowLineXL b.value b.changes x j,
        flowLineRhoL k b.value b.changes x θ j)) i)
    rw [he]
    exact (finCongr h).surjective.range_comp _
  have er : range (b.word k x θ).xR = range (flowLineXR b.value b.changes x) := by
    have h : (b.word k x θ).right.length = flowLineNR b.value b.changes x := by simp [Steps.word]
    have he : (b.word k x θ).xR = fun i => flowLineXR b.value b.changes x (Fin.cast h i) := by
      funext i
      exact congrArg Prod.fst (List.get_ofFn (fun j => (flowLineXR b.value b.changes x j,
        flowLineRhoR k b.value b.changes x θ j)) i)
    rw [he]
    exact (finCongr h).surjective.range_comp _
  unfold Word.marks forceJumpSet
  rw [el,er]

private theorem word_mean_spec (k : ℝ) (w : Word) :
    IsBoundedHarmonicExtension (w.heights k) w.marks (w.mean k) := by
  obtain ⟨u,hu,-⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    k w.ρL w.ρR w.xL w.xR
  exact Classical.epsilon_spec ⟨u,hu⟩

/-- The literal mean of the flow-line word agrees with the translated and
angle-shifted original mean throughout the half plane. -/
theorem word_mean {b : Steps} (hb : b.valid) {k : ℝ} (hk : 0 < k) (x θ : ℝ) :
    EqOn ((b.word k x θ).mean k) (fun z => b.mean (z+x)+θ*chi k) H := by
  have h := word_mean_spec k (b.word k x θ)
  rw [word_heights,word_marks] at h
  exact Exist.eqOn_flowLine_harmonicExtension hk hb x θ (steps_mean_spec hb) h

/-- At the initial root, the zero-angle word has precisely the prescribed
original field law. -/
theorem initial_word_law {b : Steps} (hb : b.valid) {k : ℝ} (hk : 0 < k) :
    (b.word k 0 0).field k = b.law := by
  have hm : EqOn ((b.word k 0 0).mean k) b.mean H := by
    simpa using word_mean hb hk 0 0
  have e : ∀ φ : HTest, ∫ z, (b.word k 0 0).mean k z * φ z = ∫ z, b.mean z * φ z := by
    intro φ
    congr 1
    funext z
    by_cases hz : z ∈ H
    · rw [hm hz]
    · have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      rw [hzero,mul_zero,mul_zero]
  unfold Word.field Steps.law gffLaw GFF
  simp_rw [e]

/-- The literal GFF law of a bounded harmonic extension satisfies the
upstream boundary-field specification for every bounded extension. -/
theorem gffLaw_boundary {g : ℝ → ℝ} {J : Set ℝ} (hJ : J.Finite)
    {m : ℂ → ℝ} (hm : IsBoundedHarmonicExtension g J m) :
    IsGFFWithBoundaryData (gffLaw hWin m) id g J := by
  have hmi : LocallyIntegrableOn m (points hWin) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hG := N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  refine ⟨hG.2.1, fun u hu => ?_⟩
  have he := InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hJ hm hu
  have e : ∀ φ : HTest, ∫ z, u z * φ z = ∫ z, m z * φ z := by
    intro φ
    congr 1
    funext z
    by_cases hz : z ∈ H
    · rw [he hz]
    · have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      rw [hzero,mul_zero,mul_zero]
  simpa only [e] using hG.2.2

/-- The actual field after translation and angle shift has the law of the
word formed from the original finite boundary data at that root. -/
theorem word_flow_field_law {b : Steps} (hb : b.valid) {k : ℝ} (hk : 0 < k) (x θ : ℝ) :
    b.law.map (Exist.flowField x (θ*chi k)) = (b.word k x θ).field k := by
  have hB := gffLaw_boundary b.changes.finite_toSet (steps_mean_spec hb)
  have h := Exist.isGFFWithBoundaryData_flowField hk hb x θ hB
  rw [← word_heights, ← word_marks] at h
  let w := b.word k x θ
  have hF : w.marks.Finite := ((finite_range _).union (finite_range _)).insert 0
  have hw := gffLaw_boundary hF (word_mean_spec k w)
  have he := Exist.map_eq_of_isGFFWithBoundaryData h hw (word_mean_spec k w)
  rw [Measure.map_id] at he
  exact he

end IGBlueprint.Lib.N42_1WordField

#print axioms IGBlueprint.Lib.N42_1WordField.steps_mean_spec
#print axioms IGBlueprint.Lib.N42_1WordField.word_heights
#print axioms IGBlueprint.Lib.N42_1WordField.word_marks
#print axioms IGBlueprint.Lib.N42_1WordField.word_mean
#print axioms IGBlueprint.Lib.N42_1WordField.initial_word_law

#print axioms IGBlueprint.Lib.N42_1WordField.gffLaw_boundary
#print axioms IGBlueprint.Lib.N42_1WordField.word_flow_field_law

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
  by_cases hs : ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A g <;> simp [decode,Z,S,hs]

end IGBlueprint.Lib.N42_1ProjectionRecover

#print axioms IGBlueprint.Lib.N42_1ProjectionRecover.recovers_of_projection

/-! Recovery from finite orthogonal projections for the outward record.
The safe event is determined by the observed physical curve, and the
unconditional projection law is that of the original Dirichlet field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N42_1CutProjection

open InteractingSLE N2_2Integrand N42_1ProjectionRecover

/-- The initial field has the projection test on the whole half-plane. -/
theorem initial_projection {b : Steps} (hb : b.valid) :
    ProjectionTest b.law (⊥ : MeasurableSpace HField) id b.mean (fun _ => H) := by
  have hmean := N42_1WordField.steps_mean_spec hb
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn hmean.1.continuousOn QuantumZipper.isOpen_H.measurableSet
  have hGFF : GFF b.law id b.mean :=
    N25_2.gff_gffLaw (zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  haveI : IsProbabilityMeasure b.law := hGFF.1
  let M := regular hWin b.mean
  have hMH : IsHarmonicDistOn M H := ⟨b.mean,hmean.1,fun φ _ => N25_2.regular_apply hmi φ⟩
  apply projectionTest_of bot_le measurable_id hMH
  · exact ae_of_all _ fun _ => ⟨QuantumZipper.isOpen_H,subset_rfl,hMH⟩
  · intro φ
    rw [condExp_bot]
    filter_upwards with g
    have he := Exist.StagedLaw.integral_cexp_of_isZBGFFProcess hGFF.2.2 φ
    rw [show M φ = ∫ z,b.mean z*φ z from N25_2.regular_apply hmi φ]
    unfold charGaussian
    rw [he]
    change cexp (I * (↑(∫ z, b.mean z * φ z):ℂ) - ↑(1/2 * greenCov H φ φ)) = _
    congr 1
    push_cast
    ring

/-- Compactly supported probes avoid a record's trace by a measurable
condition on the record alone. -/
theorem measurable_safe {Y : Type} [MeasurableSpace Y] {Z : HField → Y}
    {q : Y → Curve} (hq : Measurable q) {n : ℕ} (v : Fin n → HTest) :
    MeasurableSet[observed Z] {g | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ H \ (q (Z g)).finiteTrace} := by
  have he : {g | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ H \ (q (Z g)).finiteTrace} =
      ⋂ i : Fin n, (q ∘ Z) ⁻¹' {c | Disjoint c.finiteTrace (tsupport (v i : ℂ → ℝ))} := by
    ext g
    simp only [mem_setOf_eq,mem_iInter,mem_preimage,Function.comp_apply]
    constructor
    · intro h i
      exact Set.disjoint_left.2 fun z htr hz => (h i hz).2 htr
    · intro h i z hz
      exact ⟨(v i).tsupport_subset hz,fun htr => Set.disjoint_left.1 (h i) htr hz⟩
  rw [he]
  exact MeasurableSet.iInter fun i => (hq.comp (comap_measurable Z))
    (N4_1.measurableSet_disjoint_finiteTrace (isClosed_tsupport (v i : ℂ → ℝ)))

/-- An actual observed Gaussian law with harmonic conditional mean
yields the marked recovery asserted in the frozen cut law. -/
theorem recovers_of_greenGiven {b : Steps} (hb : b.valid) [IsProbabilityMeasure b.law]
    {Y : Type} [MeasurableSpace Y] [MeasurableEq Y] {Z : HField → Y} (hZ : Measurable Z)
    {q : Y → Curve} (hq : Measurable q) {M : HField → HField}
    (hG : GreenGiven b.law (readSigma b.law Z) id M (fun g => H \ (q (Z g)).finiteTrace))
    (hM : ∀ᵐ g ∂b.law, HarmonicDist (M g) (H \ (q (Z g)).finiteTrace))
    {n : ℕ} (v : Fin n → HTest) (hv : OrthonormalTests v) :
    Recovers b.law (remainder v b.mean)
      (fun g => if ∀ i, tsupport (v i : ℂ → ℝ) ⊆ H \ (q (Z g)).finiteTrace then some (Z g) else none) := by
  have hmean := N42_1WordField.steps_mean_spec hb
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn hmean.1.continuousOn QuantumZipper.isOpen_H.measurableSet
  have hMH : IsHarmonicDistOn (regular hWin b.mean) H :=
    ⟨b.mean,hmean.1,fun φ _ => N25_2.regular_apply hmi φ⟩
  have hPT : ProjectionTest b.law (observed Z) id b.mean (fun g => H \ (q (Z g)).finiteTrace) := by
    apply projectionTest_of hZ.comap_le measurable_id hMH
    · filter_upwards [hM] with g hg
      exact ⟨QuantumZipper.isOpen_H.sdiff (N4_5K.isClosed_finiteTrace _),sdiff_subset,hg⟩
    · intro φ
      have hfun : (fun g : HField => cexp (I*(g φ:ℂ))) = fun g => cis (g φ) := by
        funext g
        unfold cis
        rw [mul_comm]
      change b.law[fun g : HField => cexp (I * (g φ:ℂ)) | observed Z] =ᵐ[b.law] _
      rw [hfun]
      have hi : Integrable (fun g : HField => cis (g φ)) b.law :=
        (integrable_const (1:ℝ)).mono'
          (((show Continuous cis from by unfold cis; fun_prop).measurable.comp
            (measurable_distOn_apply φ)).aestronglyMeasurable) (ae_of_all _ fun _ => (norm_cis _).le)
      exact (N21_3.condExp_read_eq_observed hZ hi).symm.trans (hG.2.2 φ)
  exact recovers_of_projection hZ hPT (initial_projection hb) hv (measurable_safe hq v)

end IGBlueprint.Lib.N42_1CutProjection

#print axioms IGBlueprint.Lib.N42_1CutProjection.initial_projection
#print axioms IGBlueprint.Lib.N42_1CutProjection.measurable_safe
#print axioms IGBlueprint.Lib.N42_1CutProjection.recovers_of_greenGiven

import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodeRelation
import IGBlueprint.Lib.N21_1PairCodeAtom
import IGBlueprint.Lib.N21_1PairAllPathwise
import IGBlueprint.Lib.RMkStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

theorem copyNoise_isBrownian {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω=0)
    {Q : Measure RadialCopies} [IsProbabilityMeasure Q]
    (hlaw : Q.map Prod.fst=P.map (fun ω => enc (B · ω))) :
    IsBrownianReal copyNoise Q := by
  let b (ω : Ω) := enc (B · ω)
  have hb : Measurable b := IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval
    fun t => (hB.2.1 t).mono (F.le t) le_rfl)
  refine ⟨?_,ae_of_all _ continuous_copyNoise⟩
  constructor
  intro I
  let h (c : PCode) : I → ℝ := I.restrict (fun t => decodeAngle c t-decodeAngle c 0)
  have hhm : Measurable h := Measurable.of_eval fun i =>
    ((measurable_pi_apply i.val).comp measurable_decodeAngle).sub ((measurable_pi_apply 0).comp measurable_decodeAngle)
  refine ⟨(hhm.comp measurable_fst).aemeasurable,?_⟩
  change Q.map (h ∘ Prod.fst)=_
  rw [← Measure.map_map hhm measurable_fst,hlaw,Measure.map_map hhm hb]
  have he : h ∘ b=fun ω => I.restrict (B · ω) := by
    funext ω i
    simp [h,b,decodeAngle_enc (hBc ω),hB0 ω]
  rw [he]
  exact (hB.1.hasLaw I).map_eq

/-- Every future increment of the shared Brownian input is independent of
the joint past filtration, because the two conditional past kernels are
read from the stopped input alone. -/
theorem copyNoise_isFilteredBrownian {B : ℝ≥0 → Ω → ℝ} {X : Ω → Radial}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω=0)
    (hX : Adapted F (fun t ω => (X ω).past t)) (hXm : Measurable X)
    (hXc : ∀ᵐ ω ∂P, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i)) :
    let b (ω : Ω) := enc (B · ω)
    let x (ω : Ω) := encodeRadial (X ω)
    let Q := copyLaw (P.map b) (condDistrib x b P)
    IsFilteredBrownianReal copyFiltration copyNoise Q := by
  let b (ω : Ω) := enc (B · ω)
  let x (ω : Ω) := encodeRadial (X ω)
  let κ := condDistrib x b P
  let μ := P.map b
  let Q := copyLaw μ κ
  have hb : Measurable b := IGBlueprint.Lib.OneStrong.measurable_enc.comp
    (Measurable.of_eval fun t => (hB.2.1 t).mono (F.le t) le_rfl)
  have hx : Measurable x := measurable_encodeRadial.comp hXm
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  letI : IsProbabilityMeasure Q := copyLaw_probability μ κ
  have hfst : Q.map Prod.fst=μ := Measure.fst_compProd μ (κ ×ₖ κ)
  refine ⟨copyNoise_isBrownian hB hBc hB0 hfst,adapted_copyNoise,?_⟩
  intro s t hst
  let u (ω : Ω) := enc (fun v => B (min s v) ω)
  let y (ω : Ω) := encodePast (X ω) s
  let η := condDistrib y u P
  have hκ : κ.map (stopRadialCode s) =ᵐ[μ] η.comap (stopAngleCode s) (measurable_stopAngleCode s) :=
    radialCode_condDistrib_past hB hBc hX hXm hXc s
  let G (c : PCode) := decodeAngle c t-decodeAngle c s
  have hG : Measurable G := ((measurable_pi_apply t).comp measurable_decodeAngle).sub
    ((measurable_pi_apply s).comp measurable_decodeAngle)
  have hu : Measurable[F s] u := by
    letI : MeasurableSpace Ω := F s
    exact IGBlueprint.Lib.OneStrong.measurable_enc.comp
      (Measurable.of_eval fun v => (hB.2.1 (min s v)).mono (F.mono (min_le_left _ _)) le_rfl)
  have he : stopAngleCode s ∘ b=u := by
    funext ω
    simp [stopAngleCode,b,u,decodeAngle_enc (hBc ω)]
  have hg : G ∘ b=fun ω => B t ω-B s ω := by
    funext ω; simp [G,b,decodeAngle_enc (hBc ω)]
  have hiOriginal : IndepFun (stopAngleCode s ∘ b) (G ∘ b) P := by
    rw [he,hg,IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (hB.2.2 s t hst).symm hu.comap_le
  have hi : IndepFun (stopAngleCode s) G μ := by
    apply (indepFun_iff_measure_inter_preimage_eq_mul).2
    intro A C hA hC
    unfold μ
    rw [Measure.map_apply hb (((measurable_stopAngleCode s) hA).inter (hG hC)),
      Measure.map_apply hb ((measurable_stopAngleCode s) hA),Measure.map_apply hb (hG hC)]
    exact hiOriginal.measure_inter_preimage_eq_mul A C hA hC
  have hcopy := copyLaw_indep_past (measurable_stopAngleCode s) (measurable_stopRadialCode s) hG hκ hi
  have hinc : (fun p : RadialCopies => copyNoise t p-copyNoise s p)=fun p => G p.1 := by
    funext p; dsimp [copyNoise,G]; ring
  rw [hinc]
  exact ((IndepFun_iff_Indep _ _ _).1 hcopy).symm

/-- Initial completion within the ambient measurable space preserves a
filtered Brownian motion and supplies all initial null events. -/
theorem filteredBrownian_hull {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P) :
    IsFilteredBrownianReal (IGBlueprint.Lib.RMk.hullFilt F P) B P := by
  refine ⟨hB.1,fun t => (hB.2.1 t).mono (IGBlueprint.Lib.RMk.le_hullFilt F P t) le_rfl,?_⟩
  intro s t hs
  exact (IGBlueprint.Lib.RMk.indep_hull (hB.2.2 s t hs).symm).symm

theorem hullFilt_initial_null (F : Filtration ℝ≥0 mΩ) (S : Set Ω) (hS : MeasurableSet S) (hS0 : P S=0) :
    MeasurableSet[IGBlueprint.Lib.RMk.hullFilt F P 0] S :=
  MeasurableSpace.measurableSet_inf.2 ⟨hS,⟨∅,@MeasurableSet.empty _ (F 0),ae_eq_empty.2 hS0⟩⟩

/-- Two conditionally independent canonical radial copies given the
original Brownian input agree almost surely, by the actual arbitrary-word
pathwise uniqueness theorem. -/
theorem coupled_radial_codes_equal {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    {B : ℝ≥0 → Ω → ℝ} {X : Ω → Radial}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω=0)
    (hX : Adapted F (fun t ω => (X ω).past t)) (hXm : Measurable X)
    (hs : ∀ᵐ ω ∂P, (X ω).solves q μ a (B · ω)) :
    let b (ω : Ω) := enc (B · ω)
    let x (ω : Ω) := encodeRadial (X ω)
    let Q := copyLaw (P.map b) (condDistrib x b P)
    ∀ᵐ p ∂Q, p.2.1=p.2.2 := by
  let b (ω : Ω) := enc (B · ω)
  let x (ω : Ω) := encodeRadial (X ω)
  let κ := condDistrib x b P
  let μB := P.map b
  let Q := copyLaw μB κ
  have hb : Measurable b := IGBlueprint.Lib.OneStrong.measurable_enc.comp
    (Measurable.of_eval fun t => (hB.2.1 t).mono (F.le t) le_rfl)
  have hx : Measurable x := measurable_encodeRadial.comp hXm
  letI : IsProbabilityMeasure μB := by dsimp [μB]; infer_instance
  letI : IsProbabilityMeasure Q := copyLaw_probability μB κ
  have hXc : ∀ᵐ ω ∂P, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i) := hs.mono fun ω hω => ⟨hω.1.1,hω.1.2.1⟩
  let J := P.map (fun ω => (b ω,x ω))
  have hL : Q.map (fun p : RadialCopies => (p.1,p.2.1))=J := (copyLaw_left μB κ).trans (compProd_map_condDistrib hb.aemeasurable hx.aemeasurable)
  have hR : Q.map (fun p : RadialCopies => (p.1,p.2.2))=J := (copyLaw_right μB κ).trans (compProd_map_condDistrib hb.aemeasurable hx.aemeasurable)
  have hJ : ∀ᵐ c ∂J, codeSolves q μ a c ∧ decodeAngle c.1 0=0 ∧ encodeRadial (decodeRadial c.2)=c.2 := by
    have hm : MeasurableSet {c : RadialExperimentCode | codeSolves q μ a c ∧ decodeAngle c.1 0=0 ∧ encodeRadial (decodeRadial c.2)=c.2} :=
      (measurableSet_setOfPred.2 (measurable_codeSolves q μ a)).inter
        ((measurableSet_eq_fun ((measurable_pi_apply 0).comp (measurable_decodeAngle.comp measurable_fst)) measurable_const).inter
          (measurableSet_eq_fun (measurable_encodeRadial.comp (measurable_decodeRadial.comp measurable_snd)) measurable_snd))
    apply (ae_map_iff (hb.prodMk hx).aemeasurable hm).2
    filter_upwards [hs,hXc] with ω hsol hcont
    exact ⟨codeSolves_iff.2 (by simpa only [b,x,decodeAngle_enc (hBc ω),decodeRadial_encode hcont] using hsol),
      by simp [b,decodeAngle_enc (hBc ω),hB0 ω],by simp [x,decodeRadial_encode hcont]⟩
  have hGood₁ : ∀ᵐ p ∂Q, codeSolves q μ a (p.1,p.2.1) ∧ decodeAngle p.1 0=0 ∧ encodeRadial (decodeRadial p.2.1)=p.2.1 := by
    have hm : MeasurableSet {c : RadialExperimentCode | codeSolves q μ a c ∧ decodeAngle c.1 0=0 ∧ encodeRadial (decodeRadial c.2)=c.2} :=
      (measurableSet_setOfPred.2 (measurable_codeSolves q μ a)).inter
        ((measurableSet_eq_fun ((measurable_pi_apply 0).comp (measurable_decodeAngle.comp measurable_fst)) measurable_const).inter
          (measurableSet_eq_fun (measurable_encodeRadial.comp (measurable_decodeRadial.comp measurable_snd)) measurable_snd))
    rw [← hL] at hJ
    exact (ae_map_iff (measurable_fst.prodMk measurable_snd.fst).aemeasurable hm).1 hJ
  have hGood₂ : ∀ᵐ p ∂Q, codeSolves q μ a (p.1,p.2.2) ∧ decodeAngle p.1 0=0 ∧ encodeRadial (decodeRadial p.2.2)=p.2.2 := by
    have hm : MeasurableSet {c : RadialExperimentCode | codeSolves q μ a c ∧ decodeAngle c.1 0=0 ∧ encodeRadial (decodeRadial c.2)=c.2} :=
      (measurableSet_setOfPred.2 (measurable_codeSolves q μ a)).inter
        ((measurableSet_eq_fun ((measurable_pi_apply 0).comp (measurable_decodeAngle.comp measurable_fst)) measurable_const).inter
          (measurableSet_eq_fun (measurable_encodeRadial.comp (measurable_decodeRadial.comp measurable_snd)) measurable_snd))
    rw [← hR] at hJ
    exact (ae_map_iff (measurable_fst.prodMk measurable_snd.snd).aemeasurable hm).1 hJ
  have hs₁ : ∀ᵐ p ∂Q, (decodeRadial p.2.1).solves q μ a (copyNoise · p) := by
    filter_upwards [hGood₁] with p h
    have he : (copyNoise · p)=decodeAngle p.1 := by funext t; simp [copyNoise,h.2.1]
    rw [he]; exact codeSolves_iff.1 h.1
  have hs₂ : ∀ᵐ p ∂Q, (decodeRadial p.2.2).solves q μ a (copyNoise · p) := by
    filter_upwards [hGood₂] with p h
    have he : (copyNoise · p)=decodeAngle p.1 := by funext t; simp [copyNoise,h.2.1]
    rw [he]; exact codeSolves_iff.1 h.1
  let hF := IGBlueprint.Lib.RMk.hullFilt copyFiltration Q
  have hBrown : IsFilteredBrownianReal hF copyNoise Q := filteredBrownian_hull
    (copyNoise_isFilteredBrownian hB hBc hB0 hX hXm hXc)
  have hnull (S : Set RadialCopies) (hS : MeasurableSet S) (hS0 : Q S=0) : MeasurableSet[hF 0] S :=
    hullFilt_initial_null copyFiltration S hS hS0
  have hEq := radial_pathwise_same_brownian hq hBrown continuous_copyNoise copyNoise_zero
    (fun t => (adapted_copyRadial_left t).mono (IGBlueprint.Lib.RMk.le_hullFilt copyFiltration Q t) le_rfl)
    (fun t => (adapted_copyRadial_right t).mono (IGBlueprint.Lib.RMk.le_hullFilt copyFiltration Q t) le_rfl) hs₁ hs₂ hnull
  filter_upwards [hEq,hGood₁,hGood₂] with p hp h1 h2
  rw [← h1.2.2,← h2.2.2, hp]

end IGBlueprint.Lib.N21_1Pair

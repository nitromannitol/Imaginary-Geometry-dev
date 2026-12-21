import IGBlueprint.Lib.N21_1DiskJoint
import IGBlueprint.Lib.N21_1PairCanonicalLaw
import IGBlueprint.Lib.N21_1PairGlobalRadial
import IGBlueprint.Lib.N21_1ParamWordKill
import InteractingSLE.Spec.Exist.Param12BorelTest

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc dyad)
open InteractingSLE.Exist.Param12 (wienerCode refBM isBrownianReal_refBM
  map_enc_eq_wienerCode measurableSet_eq_measure measurable_coe_map measurable_prod_const
  indep_comap_of_tendsto dyadUp lt_dyadUp tendsto_dyadUp dyadUp_mono)

/-- The stopped history of the Brownian code and the radial code. -/
def experimentPast (t : ℝ≥0) (p : RadialExperimentCode) : RadialExperimentCode :=
  (stopAngleCode t p.1,stopRadialCode t p.2)

theorem measurable_experimentPast (t : ℝ≥0) : Measurable (experimentPast t) :=
  ((measurable_stopAngleCode t).comp measurable_fst).prodMk
    ((measurable_stopRadialCode t).comp measurable_snd)

def experimentFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace RadialExperimentCode) where
  seq t := MeasurableSpace.comap (experimentPast t) inferInstance
  mono' s t hst := by
    have he : experimentPast s=experimentPast s ∘ experimentPast t := funext fun p => by
      simp only [experimentPast,Function.comp_apply,stopAngleCode_stop s t hst,stopRadialCode_stop s t hst]
    change MeasurableSpace.comap (experimentPast s) inferInstance ≤ MeasurableSpace.comap (experimentPast t) inferInstance
    rw [he,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_experimentPast s).comap_le
  le' t := (measurable_experimentPast t).comap_le

def experimentBrownian (t : ℝ≥0) (p : RadialExperimentCode) : ℝ := decodeAngle p.1 t

theorem measurable_experimentBrownian (t : ℝ≥0) : Measurable (experimentBrownian t) :=
  (measurable_pi_apply t).comp (measurable_decodeAngle.comp measurable_fst)

theorem adapted_experimentBrownian : Adapted experimentFiltration experimentBrownian := by
  intro t
  have he : experimentBrownian t ∘ experimentPast t=experimentBrownian t := funext fun p => by
    have hc : Continuous (fun s => decodeAngle p.1 (min t s)) := (continuous_decodeAngle p.1).comp (continuous_const.min continuous_id)
    simp only [Function.comp_apply,experimentBrownian,experimentPast,stopAngleCode,decodeAngle_enc hc,min_self]
  rw [← he]
  exact (measurable_experimentBrownian t).comp (Measurable.of_comap_le le_rfl)

theorem adapted_experimentRadial : Adapted experimentFiltration (fun t (p : RadialExperimentCode) => (decodeRadial p.2).past t) := by
  intro t
  have he : (fun p : RadialExperimentCode => (decodeRadial p.2).past t) =
      decodePast ∘ Prod.snd ∘ experimentPast t := funext fun p => past_of_stopRadialCode p.2 t
  change Measurable[experimentFiltration t] (fun p : RadialExperimentCode => (decodeRadial p.2).past t)
  rw [he]
  exact (measurable_decodePast.comp measurable_snd).comp (Measurable.of_comap_le le_rfl)

/-- Countably many exact law tests suffice: membership in the solution
relation, the reference Brownian code law, and dyadic independence. -/
def ExperimentLaw (q μ : ℝ) (a : CircleWord) (Q : Measure RadialExperimentCode) : Prop :=
  Q {p | ¬ codeSolves q μ a p}=0 ∧ Q.map Prod.fst=wienerCode ∧
    ∀ j k j' k' : ℕ,dyad j k≤dyad j' k' →
      Q.map (fun p => (experimentPast (dyad j k) p,experimentBrownian (dyad j' k') p-experimentBrownian (dyad j k) p)) =
        (Q.map (experimentPast (dyad j k))).prod (gaussianReal 0 (dyad j' k'-dyad j k))

theorem experimentBrownian_isBrownian {Q : Measure RadialExperimentCode}
    (hQ : Q.map Prod.fst=wienerCode) : IsBrownianReal experimentBrownian Q := by
  refine ⟨⟨fun I => ?_⟩,ae_of_all _ fun p => continuous_decodeAngle p.1⟩
  let H (c : PCode) : I → ℝ := I.restrict (decodeAngle c)
  have hH : Measurable H := Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_decodeAngle
  refine ⟨(hH.comp measurable_fst).aemeasurable,?_⟩
  change Q.map (H ∘ Prod.fst)=_
  rw [← Measure.map_map hH measurable_fst,hQ,wienerCode,
    AEMeasurable.map_map_of_aemeasurable hH.aemeasurable
      (InteractingSLE.Exist.Param12.aemeasurable_enc isBrownianReal_refBM.toIsPreBrownianReal.aemeasurable)]
  have he : H ∘ (fun ω => enc (refBM · ω))=ᵐ[LQGDimension.ExistAsm.stdP] fun ω => I.restrict (refBM · ω) := by
    filter_upwards [isBrownianReal_refBM.cont] with ω hc
    simp [H,Function.comp_apply,decodeAngle_enc hc]
  rw [Measure.map_congr he]
  exact (isBrownianReal_refBM.hasLaw I).map_eq

theorem ExperimentLaw.filteredBrownian {q μ : ℝ} {a : CircleWord} {Q : Measure RadialExperimentCode}
    [IsProbabilityMeasure Q] (h : ExperimentLaw q μ a Q) :
    IsFilteredBrownianReal experimentFiltration experimentBrownian Q := by
  refine ⟨experimentBrownian_isBrownian h.2.1,adapted_experimentBrownian,fun s t hst => ?_⟩
  have hi (u v : ℝ≥0) : Measurable (fun p => experimentBrownian v p-experimentBrownian u p) :=
    (measurable_experimentBrownian v).sub (measurable_experimentBrownian u)
  refine indep_comap_of_tendsto (experimentFiltration.le s)
    (X := fun m p => experimentBrownian (dyadUp m t) p-experimentBrownian (dyadUp m s) p)
    (fun m => hi _ _) (hi s t) ?_ fun m => ?_
  · exact ae_of_all _ fun p => (((continuous_decodeAngle p.1).tendsto t).comp (tendsto_dyadUp t)).sub
      (((continuous_decodeAngle p.1).tendsto s).comp (tendsto_dyadUp s))
  · let u := dyadUp m s
    let v := dyadUp m t
    have hprod : Q.map (fun p => (experimentPast u p,experimentBrownian v p-experimentBrownian u p)) =
        (Q.map (experimentPast u)).prod (gaussianReal 0 (v-u)) := h.2.2 _ _ _ _ (dyadUp_mono hst m)
    have hO := measurable_experimentPast u
    have hI := hi u v
    have he : Q.map (fun p => experimentBrownian v p-experimentBrownian u p) = gaussianReal 0 (v-u) := by
      have hh := congrArg (Measure.map Prod.snd) hprod
      rw [Measure.map_map measurable_snd (hO.prodMk hI),Measure.map_snd_prod,
        Measure.map_apply hO MeasurableSet.univ,preimage_univ,measure_univ,one_smul] at hh
      exact hh
    have hj : IndepFun (experimentPast u) (fun p => experimentBrownian v p-experimentBrownian u p) Q := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hO.aemeasurable hI.aemeasurable,he]
      exact hprod
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hj).symm
      (experimentFiltration.mono (lt_dyadUp m s).le)

theorem ExperimentLaw.radialLaw {q μ : ℝ} {a : CircleWord} {Q : Measure RadialExperimentCode}
    [IsProbabilityMeasure Q] (h : ExperimentLaw q μ a Q) :
    RadialLaw q μ a (Q.map (decodeRadial ∘ Prod.snd)) := by
  have hXm : Measurable (decodeRadial ∘ (Prod.snd : RadialExperimentCode → RadialCode)) := measurable_decodeRadial.comp measurable_snd
  have hrel : ∀ᵐ p ∂Q, codeSolves q μ a p := by
    have hh := measure_eq_zero_iff_ae_notMem.1 h.1
    exact hh.mono fun p hp => not_not.1 hp
  refine ⟨⟨RadialExperimentCode,inferInstance,Q⟩,experimentFiltration,decodeRadial ∘ Prod.snd,experimentBrownian,
    ⟨inferInstance,hXm,h.filteredBrownian,adapted_experimentRadial,?_⟩,hXm.aemeasurable,rfl⟩
  exact hrel.mono fun p hp => codeSolves_iff.1 hp

/-- Coding a continuous filtered radial experiment gives the Borel law
conditions and retains its full radial marginal. -/
theorem experimentLaw_of_SDE {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {q μ : ℝ} {a : CircleWord}
    {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hs : RadialSDE q μ a P F X B) (hc : ∀ ω,Continuous (B · ω)) :
    ∃ Q : ProbabilityMeasure RadialExperimentCode,ExperimentLaw q μ a Q ∧
      (Q : Measure RadialExperimentCode).map (decodeRadial ∘ Prod.snd)=P.map X := by
  letI : IsProbabilityMeasure P := hs.1
  let f (ω : Ω) : RadialExperimentCode := (enc (B · ω),encodeRadial (X ω))
  have hBm t : Measurable (B t) := (hs.2.2.1.2.1 t).mono (F.le t) le_rfl
  have hf : Measurable f := (IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval hBm)).prodMk
    (measurable_encodeRadial.comp hs.2.1)
  have hXc : ∀ᵐ ω ∂P,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i) :=
    hs.2.2.2.2.mono fun ω h => ⟨h.1.1,h.1.2.1⟩
  let Q : Measure RadialExperimentCode := P.map f
  letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  refine ⟨⟨Q,inferInstance⟩,?_,?_⟩
  · refine ⟨?_,?_,fun j k j' k' hst => ?_⟩
    · change (P.map f) {p | ¬ codeSolves q μ a p}=0
      rw [Measure.map_apply hf (measurableSet_setOfPred.2 (measurable_codeSolves q μ a).not)]
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hs.2.2.2.2,hXc] with ω hsol hcont
      change ¬ ¬ codeSolves q μ a (f ω)
      apply not_not.2
      apply codeSolves_iff.2
      simpa only [f,decodeRadial_encode hcont,decodeAngle_enc (hc ω)] using hsol
    · change (P.map f).map Prod.fst=wienerCode
      rw [Measure.map_map measurable_fst hf]
      exact map_enc_eq_wienerCode hs.2.2.1.1.toIsPreBrownianReal
    · let s := dyad j k
      let t := dyad j' k'
      let I (p : RadialExperimentCode) := experimentBrownian t p-experimentBrownian s p
      let O (ω : Ω) : RadialExperimentCode := (enc (fun u => B (min s u) ω),encodePast (X ω) s)
      have hOm : Measurable[F s] O := by
        letI : MeasurableSpace Ω := F s
        exact (IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval fun u =>
          (hs.2.2.1.2.1 (min s u)).mono (F.mono (min_le_left _ _)) le_rfl)).prodMk (adapted_encodePast hs.2.2.2.1 s)
      have hOm' : Measurable O := hOm.mono (F.le s) le_rfl
      have hOf : experimentPast s ∘ f=ᵐ[P] O := by
        filter_upwards [hXc] with ω hcont
        change (stopAngleCode s (enc (B · ω)),stopRadialCode s (encodeRadial (X ω)))=O ω
        simp [O,stopAngleCode,decodeAngle_enc (hc ω),encodePast_eq_stopRadialCode hcont]
      have hIf : I ∘ f=fun ω => B t ω-B s ω := by
        funext ω
        simp [I,experimentBrownian,f,decodeAngle_enc (hc ω)]
      have hI : Measurable I := (measurable_experimentBrownian t).sub (measurable_experimentBrownian s)
      have hind : IndepFun O (fun ω => B t ω-B s ω) P := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_left (hs.2.2.1.2.2 s t hst).symm hOm.comap_le
      have he : P.map (fun ω => (O ω,B t ω-B s ω))=(P.map O).prod (gaussianReal 0 (t-s)) := by
        have hL : P.map (fun ω => B t ω-B s ω)=gaussianReal 0 (t-s) := by
          have hh := (hs.2.2.1.1.toIsPreBrownianReal.hasLaw_sub t s).map_eq
          rw [show (B t-B s)=fun ω => B t ω-B s ω from rfl] at hh
          rw [hh]
          congr 1
          apply NNReal.eq
          rw [coe_nndist,Real.dist_eq,NNReal.coe_sub hst]
          exact abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
        have hProd := (indepFun_iff_map_prod_eq_prod_map_map hOm'.aemeasurable ((hBm t).sub (hBm s)).aemeasurable).1 hind
        change P.map (fun ω => (O ω,B t ω-B s ω))=(P.map O).prod (P.map (fun ω => B t ω-B s ω)) at hProd
        rw [hProd,hL]
      change (P.map f).map (fun p => (experimentPast s p,I p)) = ((P.map f).map (experimentPast s)).prod _
      rw [Measure.map_map ((measurable_experimentPast s).prodMk hI) hf,Measure.map_map (measurable_experimentPast s) hf,
        Measure.map_congr hOf,← he]
      apply Measure.map_congr
      filter_upwards [hOf] with ω hw
      exact Prod.ext hw (congrFun hIf ω)
  · change (P.map f).map (decodeRadial ∘ Prod.snd)=P.map X
    rw [Measure.map_map (measurable_decodeRadial.comp measurable_snd) hf]
    apply Measure.map_congr
    exact hXc.mono fun ω h => decodeRadial_encode h

/-- The frozen tail and unused-coordinate conditions are jointly Borel in
fixed-length word parameters and continuous path codes. -/
theorem measurable_paramFrozen {N : ℕ} :
    Measurable (fun p : ParamWord N × RadialCode => codeFrozen (paramWord N p.1) p.2) := by
  let u : ParamWord N := (0,fun _ => (0,0,0))
  have he : (fun p : ParamWord N × RadialCode => codeFrozen (paramWord N p.1) p.2) =
      fun p => codeFrozen (paramWord N u) p.2 := by
    funext p
    simp only [codeFrozen,paramWord_length]
  rw [he]
  exact (measurable_codeFrozen (paramWord N u)).comp measurable_snd

/-- The existence of an exact threshold contact before the lifetime is
jointly Borel, even when signed weights cancel on a coalescing group. -/
theorem measurable_paramEarlyKilled {N : ℕ} :
    Measurable (fun p : ParamWord N × RadialCode => ∃ t : ℝ≥0,(t:ℝ≥0∞)<p.2.2.2 ∧
      ((decodeRadial p.2).atCut (paramWord N p.1) t).killed) := by
  simp only [CircleWord.killed,and_or_left,exists_or]
  exact (measurable_paramEarlyAtGap 0).or (measurable_paramEarlyAtGap (2*π))

/-- The full exact solution relation on continuous experiments is jointly
Borel in the finite signed word, including all lifetime conditions. -/
theorem measurable_paramCodeSolves {N : ℕ} (q μ : ℝ) :
    Measurable (fun p : ParamWord N × RadialExperimentCode => codeSolves q μ (paramWord N p.1) p.2) := by
  let g : ParamWord N × RadialExperimentCode → ParamWord N × RadialCode := fun p => (p.1,p.2.2)
  have hg : Measurable g := measurable_fst.prodMk measurable_snd.snd
  have hl : Measurable (fun p : ParamWord N × RadialExperimentCode => p.2.2.2.2) := measurable_snd.snd.snd.snd
  have hL := ENNReal.measurable_toNNReal.comp hl
  have hn : Measurable (fun p : ParamWord N × RadialExperimentCode => p.2.2.2.2 ≠ ⊤) :=
    measurableSet_setOfPred.1 ((measurableSet_eq_fun hl measurable_const).compl)
  have hF : Measurable (fun p : ParamWord N × RadialExperimentCode => codeFrozen (paramWord N p.1) p.2.2) :=
    measurable_paramFrozen.comp hg
  have hD : Measurable (fun p : ParamWord N × RadialExperimentCode => ∀ j k,
      (dyad j k:ℝ≥0∞)<p.2.2.2.2 → codeAt q μ (paramWord N p.1) p.2 (dyad j k)) := by
    apply Measurable.forall; intro j
    apply Measurable.forall; intro k
    exact (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hl)).imp
      (measurable_paramCodeAt q μ (measurable_const (a := dyad j k)))
  have hEnd : Measurable (fun p : ParamWord N × RadialExperimentCode =>
      p.2.2.2.2 ≠ ⊤ → codeAt q μ (paramWord N p.1) p.2 p.2.2.2.2.toNNReal) :=
    hn.imp (measurable_paramCodeAt q μ hL)
  have hEarly : Measurable (fun p : ParamWord N × RadialExperimentCode =>
      ¬ ∃ t : ℝ≥0,(t:ℝ≥0∞)<p.2.2.2.2 ∧ ((decodeRadial p.2.2).atCut (paramWord N p.1) t).killed) :=
    (measurable_paramEarlyKilled.comp hg).not
  have hKill : Measurable (fun p : ParamWord N × RadialCode =>
      ((decodeRadial p.2).atCut (paramWord N p.1) p.2.2.2.toNNReal).killed) :=
    measurable_paramKilled_at (ENNReal.measurable_toNNReal.comp measurable_snd.snd.snd)
  have hKillE : Measurable (fun p : ParamWord N × RadialExperimentCode =>
      ((decodeRadial p.2.2).atCut (paramWord N p.1) p.2.2.2.2.toNNReal).killed) := by
    change Measurable ((fun p : ParamWord N × RadialCode =>
      ((decodeRadial p.2).atCut (paramWord N p.1) p.2.2.2.toNNReal).killed) ∘ g)
    exact hKill.comp hg
  have hKill' : Measurable (fun p : ParamWord N × RadialExperimentCode =>
      p.2.2.2.2 ≠ ⊤ → ((decodeRadial p.2.2).atCut (paramWord N p.1) p.2.2.2.2.toNNReal).killed) := by
    exact hn.imp hKillE
  unfold codeSolves
  apply Measurable.and
  · exact hF
  apply Measurable.and
  · exact hD
  apply Measurable.and
  · exact hEnd
  exact hEarly.and hKill' 


/-- Ordered finite signed words form a Borel parameter domain. -/
theorem measurableSet_paramOrdered (N : ℕ) : MeasurableSet {u : ParamWord N | (paramWord N u).ordered} := by
  let g (i : Fin N) (u : ParamWord N) := (u.2 i).1+2*π*((u.2 i).2.2:ℝ)-u.1
  have hm (i : Fin N) : Measurable (g i) := by
    have hi := (measurable_pi_apply i).comp (measurable_snd : Measurable (fun u : ParamWord N => u.2))
    exact (hi.fst.add (measurable_const.mul ((measurable_of_countable (f := fun k : ℤ => (k:ℝ))).comp hi.snd.snd))).sub measurable_fst
  have he (u : ParamWord N) : (paramWord N u).ordered ↔
      (∀ i j : Fin N,i≤j → g i u≤g j u) ∧ ∀ i : Fin N,g i u∈Icc 0 (2*π) := by
    let E := paramLabel u
    have hGap (i : Fin N) : (paramWord N u).gap (E i)=g i u := by
      simp [CircleWord.gap,CircleWord.offset,E,g]
    unfold CircleWord.ordered Monotone
    constructor
    · rintro ⟨h,hb⟩
      exact ⟨fun i j hij => by simpa only [hGap] using h (show E i≤E j from hij),fun i => by simpa only [hGap] using hb (E i)⟩
    · rintro ⟨h,hb⟩
      refine ⟨?_,?_⟩
      · intro i j hij
        obtain ⟨i,rfl⟩ := E.surjective i
        obtain ⟨j,rfl⟩ := E.surjective j
        simpa only [hGap] using h i j (show i≤j from hij)
      · intro i
        obtain ⟨i,rfl⟩ := E.surjective i
        simpa only [hGap] using hb i
  have hMeas : Measurable (fun u : ParamWord N =>
      (∀ i j : Fin N,i≤j → g i u≤g j u) ∧ ∀ i : Fin N,g i u∈Icc 0 (2*π)) :=
    (Measurable.forall fun i => Measurable.forall fun j => measurable_const.imp
      (measurableSet_setOfPred.1 (measurableSet_le (hm i) (hm j)))).and
        (Measurable.forall fun i => measurableSet_setOfPred.1 (hm i measurableSet_Icc))
  exact measurableSet_setOfPred.2 (by simpa only [he] using hMeas)

/-- The probability laws of coded experiments have a measurable graph in
the fixed-length signed word parameters. -/
theorem measurableSet_experimentLaw (q μ : ℝ) (N : ℕ) :
    MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode | ExperimentLaw q μ (paramWord N p.1) p.2} := by
  letI : StandardBorelSpace RadialExperimentCode := StandardBorelSpace.prod
  have h1 : MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode |
      (p.2 : Measure RadialExperimentCode) {c | ¬ codeSolves q μ (paramWord N p.1) c}=0} :=
    InteractingSLE.Exist.Param12.measurableSet_ae_mem_section (measurableSet_setOfPred.2 (measurable_paramCodeSolves q μ))
  have h2 : MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode |
      (p.2 : Measure RadialExperimentCode).map Prod.fst=wienerCode} :=
    measurableSet_eq_measure ((measurable_coe_map (measurable_fst : Measurable (Prod.fst : RadialExperimentCode → PCode))).comp measurable_snd)
      measurable_const (fun _ => inferInstance)
  have h3 (j k j' k' : ℕ) : MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode |
      dyad j k≤dyad j' k' → (p.2 : Measure RadialExperimentCode).map
        (fun p => (experimentPast (dyad j k) p,experimentBrownian (dyad j' k') p-experimentBrownian (dyad j k) p)) =
        ((p.2 : Measure RadialExperimentCode).map (experimentPast (dyad j k))).prod (gaussianReal 0 (dyad j' k'-dyad j k))} := by
    by_cases hst : dyad j k≤dyad j' k'
    · simp only [hst,true_implies]
      have hO := measurable_experimentPast (dyad j k)
      have hI := (measurable_experimentBrownian (dyad j' k')).sub (measurable_experimentBrownian (dyad j k))
      exact measurableSet_eq_measure ((measurable_coe_map (hO.prodMk hI)).comp measurable_snd)
        ((measurable_prod_const _).comp ((measurable_coe_map hO).comp measurable_snd)) (fun _ => inferInstance)
    · simp [hst]
  change MeasurableSet {p : ParamWord N × ProbabilityMeasure RadialExperimentCode |
      _ ∧ _ ∧ ∀ j k j' k', _}
  simp only [Set.setOf_and,Set.setOf_forall]
  exact h1.inter (h2.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun j' => MeasurableSet.iInter fun k' => by simpa only [Set.setOf_forall] using h3 j k j' k'))

/-- The exact radial law is a Borel kernel on all ordered signed words. -/
theorem radial_probKernelOn (q μ : ℝ) (hq : 0<q) : ProbKernelOn {a : CircleWord | a.ordered} (radial q μ) := by
  classical
  let f (a : CircleWord) := if a.ordered then radial q μ a else 0
  have hf : Measurable f := by
    apply measurable_word_of_fixedLength
    intro N
    letI : StandardBorelSpace RadialExperimentCode := StandardBorelSpace.prod
    letI : StandardBorelSpace (ℝ × ℝ × ℤ) := StandardBorelSpace.prod
    letI : StandardBorelSpace (Fin N → ℝ × ℝ × ℤ) := StandardBorelSpace.pi_countable
    letI : StandardBorelSpace (ParamWord N) := StandardBorelSpace.prod
    let D : Set (ParamWord N) := {u | (paramWord N u).ordered}
    let S : Set (ParamWord N × ProbabilityMeasure RadialExperimentCode) := {p | ExperimentLaw q μ (paramWord N p.1) p.2}
    let L := InteractingSLE.Exist.Param12.lawMapKernel (Θ := ParamWord N)
      (measurable_decodeRadial.comp (measurable_snd : Measurable (Prod.snd : RadialExperimentCode → RadialCode)))
    have hne (u : ParamWord N) (hu : u∈D) : ∃ Q, (u,Q)∈S := by
      obtain ⟨ν,hν⟩ := exists_radialLaw_all hq hu
      obtain ⟨e,F,X,B,hs,hLaw⟩ := hν
      letI : IsProbabilityMeasure e.law := hs.1
      obtain ⟨B',hm,hc,h0,hB',he⟩ := QuantumZipper.RS.exists_good_version0 hs.2.2.1.1
      have hB := filteredBrownian_hull_version hs.2.2.1 hB' hm he
      have hsol : ∀ᵐ ω ∂e.law,(X ω).solves q μ (paramWord N u) (B' · ω) := by
        filter_upwards [hs.2.2.2.2,he] with ω hw hEq
        rw [show (B' · ω)=(B · ω) from funext hEq]
        exact hw
      have hs' : RadialSDE q μ (paramWord N u) e.law (IGBlueprint.Lib.RMk.hullFilt F e.law) X B' :=
        ⟨hs.1,hs.2.1,hB,fun t => (hs.2.2.2.1 t).mono (IGBlueprint.Lib.RMk.le_hullFilt F e.law t) le_rfl,hsol⟩
      obtain ⟨Q,hQ,_⟩ := experimentLaw_of_SDE hs' hc
      exact ⟨Q,hQ⟩
    have hval (u : ParamWord N) (hu : u∈D) (Q : ProbabilityMeasure RadialExperimentCode) (hQ : (u,Q)∈S) :
        L (u,Q)=radial q μ (paramWord N u) := by
      have hQ' : ExperimentLaw q μ (paramWord N u) Q := hQ
      exact radialLaw_unique hq hQ'.radialLaw (Classical.epsilon_spec (exists_radialLaw_all hq hu))
    obtain ⟨K,hK,hK0⟩ := InteractingSLE.Exist.Param12.exists_kernel_of_unique
      (measurableSet_experimentLaw q μ N) (measurableSet_paramOrdered N) L (radial q μ ∘ paramWord N) hne hval
    have heq : f ∘ paramWord N = K := by
      funext u
      change (if (paramWord N u).ordered then radial q μ (paramWord N u) else 0)=K u
      by_cases hu : u∈D
      · have hu' : (paramWord N u).ordered := hu
        rw [if_pos hu',hK u hu]
        rfl
      · have hu' : ¬ (paramWord N u).ordered := hu
        rw [if_neg hu',hK0 u hu]
    rw [heq]
    exact K.measurable
  refine ⟨⟨f,hf,fun a ha => if_pos ha⟩,fun a ha => ?_⟩
  have hR : RadialLaw q μ a (radial q μ a) := Classical.epsilon_spec (exists_radialLaw_all hq ha)
  obtain ⟨e,F,X,B,hs,hLaw⟩ := hR
  rw [← hLaw.2]
  letI : IsProbabilityMeasure e.law := hs.1
  exact (Measure.isProbabilityMeasure_map_iff hs.2.1.aemeasurable).2 inferInstance


open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open LQGMetric

/-- Every ordered word can be realized on the Borel experiment space,
including the initially killed words. -/
theorem exists_radialExperiment_all {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) :
    ∃ Q : ProbabilityMeasure RadialExperimentCode,ExperimentLaw q μ a Q := by
  obtain ⟨ν,hν⟩ := exists_radialLaw_all hq ha
  obtain ⟨e,F,X,B,hs,hLaw⟩ := hν
  letI : IsProbabilityMeasure e.law := hs.1
  obtain ⟨B',hm,hc,h0,hB',he⟩ := QuantumZipper.RS.exists_good_version0 hs.2.2.1.1
  have hB := filteredBrownian_hull_version hs.2.2.1 hB' hm he
  have hsol : ∀ᵐ ω ∂e.law,(X ω).solves q μ a (B' · ω) := by
    filter_upwards [hs.2.2.2.2,he] with ω hw hEq
    rw [show (B' · ω)=(B · ω) from funext hEq]
    exact hw
  have hs' : RadialSDE q μ a e.law (IGBlueprint.Lib.RMk.hullFilt F e.law) X B' :=
    ⟨hs.1,hs.2.1,hB,fun t => (hs.2.2.2.1 t).mono (IGBlueprint.Lib.RMk.le_hullFilt F e.law t) le_rfl,hsol⟩
  obtain ⟨Q,hQ,_⟩ := experimentLaw_of_SDE hs' hc
  exact ⟨Q,hQ⟩

/-- Exact canonical experiment SDE for the decoded path. -/
theorem ExperimentLaw.radialSDE {q μ : ℝ} {a : CircleWord} {Q : Measure RadialExperimentCode}
    [IsProbabilityMeasure Q] (h : ExperimentLaw q μ a Q) :
    RadialSDE q μ a Q experimentFiltration (decodeRadial ∘ Prod.snd) experimentBrownian := by
  refine ⟨inferInstance,measurable_decodeRadial.comp measurable_snd,h.filteredBrownian,adapted_experimentRadial,?_⟩
  exact (measure_eq_zero_iff_ae_notMem.1 h.1).mono fun p hp => codeSolves_iff.1 (not_not.1 hp)

/-- All ordered words admit the canonical jointly Gaussian field construction. -/
theorem exists_diskExperimentJoint {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) :
    ∃ (Q : ProbabilityMeasure RadialExperimentCode) (J : DiskTest → RadialExperimentCode → ℝ),
      ExperimentLaw q (b/Real.sqrt q) a Q ∧
      (let X := decodeRadial ∘ (Prod.snd : RadialExperimentCode → RadialCode)
       let τ := Radial.life ∘ X
       (Q : Measure RadialExperimentCode).map X=radial q (b/Real.sqrt q) a ∧
       (∀ φ,Measurable (J φ) ∧ MemLp (J φ) 2 Q ∧ TendstoInMeasure Q
          (predSum (stoppedProcess experimentBrownian τ) (diskIntegrand a.data.length X φ)) atTop (J φ)) ∧
       ((Q : Measure RadialExperimentCode).prod gam).map (diskGaussField a.data.length X τ J)=gffLaw dWin (fun _ => 0) ∧
       Coupling (diskGaussJoint a q C Q X τ J) (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)) ∧
       GFF (diskGaussJoint a q C Q X τ J) (fun p => a.absolute q b p.2)
         (a.harmonic q C+insertion (a.strength q) b)) := by
  obtain ⟨Q,hQ⟩ := exists_radialExperiment_all (μ := b/Real.sqrt q) hq ha
  let X := decodeRadial ∘ (Prod.snd : RadialExperimentCode → RadialCode)
  have hs := hQ.radialSDE
  have hL : (Q : Measure RadialExperimentCode).map X=radial q (b/Real.sqrt q) a :=
    radialLaw_unique hq hQ.radialLaw (Classical.epsilon_spec (exists_radialLaw_all hq ha))
  have hτ : IsStoppingTime (filt experimentFiltration Q) (Radial.life ∘ X) :=
    fun t => Ito.le_usualAugmentation experimentFiltration Q t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hτm := IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1
  obtain ⟨J,hJ,hG,hEval⟩ := exists_diskGaussField hq ha hs hL (fun p => decodeRadial_continuous p.2)
    (fun p => continuous_decodeAngle p.1) hτ
  exact ⟨Q,J,hQ,hL,hJ,hG,diskGaussJoint_coupling a q b C hs.2.1 hτm (fun φ => (hJ φ).1) hL hG,
    diskGaussJoint_absolute a q b C hs.2.1 hτm (fun φ => (hJ φ).1) hL hG⟩

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.exists_radialExperiment_all
#print axioms IGBlueprint.Lib.N21_1Pair.ExperimentLaw.radialSDE
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskExperimentJoint

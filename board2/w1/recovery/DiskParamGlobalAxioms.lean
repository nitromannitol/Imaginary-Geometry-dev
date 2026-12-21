import IGBlueprint.Lib.N21_1DiskJoint
import IGBlueprint.Lib.N21_1PairCanonicalLaw
import IGBlueprint.Lib.N21_1PairGlobalRadial
import IGBlueprint.Lib.N21_1ParamWordKill
import InteractingSLE.Spec.Exist.Param12BorelTest
import IGBlueprint.Lib.N21_1DiskMeasureLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp
import InteractingSLE.Spec.Exist.Param12LimitCanon
import IGBlueprint.Lib.N21_1ParamWordAt
import IGBlueprint.Lib.N21_1DiskPredRead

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

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric
open IGBlueprint.Lib.N2_2Ito

/-- The terminal integrals in an experiment are limits in probability of
Borel reads on its radial law, and the limits agree after pullback. -/
theorem disk_terminal_read_limit {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    {q b : ℝ} {a : CircleWord} (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B)
    (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (φ : DiskTest) {J : Ω → ℝ}
    (hJ : TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life))
      (diskIntegrand a.data.length X φ)) atTop J) :
    ∃ j : Radial → ℝ, Measurable j ∧
      TendstoInMeasure (radial q (b/Real.sqrt q) a)
        (fun n r => diskPredRead a q b Radial.life φ n (encodeRadial r)) atTop j ∧
      (j ∘ X)=ᵐ[P] J := by
  letI : IsProbabilityMeasure P := hs.1
  have hτ := IGBlueprint.Lib.OneUnique.measurable_life
  have hg := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  obtain ⟨j,hjm,hj⟩ := exists_diskPredRead_limit hq hc hs.2.2.2.2 hg hτ
    (ae_of_all _ fun _ => le_rfl) hJ
  refine ⟨j,hjm,?_,hj⟩
  rw [← hLaw]
  apply (disk_tendstoInMeasure_map_iff hs.2.1
    (fun n => (measurable_diskPredRead a q b hτ φ n).comp measurable_encodeRadial) hjm).2
  apply (hJ.congr_right hj.symm).congr_left
  intro n
  filter_upwards [hs.2.2.2.2,hg] with ω hsol hgood
  have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hgood hq hsol
    (Radial.life ∘ X) le_rfl φ n
  have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
  rw [he] at h
  change _=diskPredRead a q b Radial.life φ n (encodeRadial (X ω))
  rw [diskPredRead_encode a q b Radial.life φ n (hc ω)]
  exact h.symm

end IGBlueprint.Lib.N21_1Pair

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Measurable limits of sequences in probability with a varying measure.
A countable Cauchy-in-probability test selects a common Borel sequence of
indices in the parameter. No measurable choice of the original limits is needed. -/
theorem exists_measurable_kernel_limit {Θ Y : Type} [MeasurableSpace Θ] [MeasurableSpace Y]
    (κ : Kernel Θ Y) [IsSFiniteKernel κ] (F : ℕ → Θ × Y → ℝ) (hF : ∀ n,Measurable (F n))
    (hConv : ∀ θ,∃ g : Y → ℝ,TendstoInMeasure (κ θ) (fun n y => F n (θ,y)) atTop g) :
    ∃ J : Θ × Y → ℝ,Measurable J ∧ ∀ θ (g : Y → ℝ),
      TendstoInMeasure (κ θ) (fun n y => F n (θ,y)) atTop g → (fun y => J (θ,y))=ᵐ[κ θ] g := by
  let e (k : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ k
  have e_succ (k : ℕ) : e k=e (k+1)+e (k+1) := by
    dsimp [e]; rw [pow_succ,← mul_add]
    rw [← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]
  let good (k : ℕ) (θ : Θ) (N : ℕ) : Prop := ∀ m n : ℕ, N ≤ m → N ≤ n →
    κ θ {y | e k≤edist (F m (θ,y)) (F n (θ,y))}≤e k
  have hgood (k N : ℕ) : MeasurableSet {θ | good k θ N} := by
    unfold good
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    apply measurableSet_le _ measurable_const
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) (measurableSet_le measurable_const ((hF m).edist (hF n)))
  have hne (θ : Θ) (k : ℕ) : ∃ N,good k θ N := by
    obtain ⟨g,hg⟩ := hConv θ
    obtain ⟨N,hN⟩ := ExistsSeqTendstoAe.exists_nat_measure_lt_two_inv hg (k+1)
    refine ⟨N,fun m n hm hn => ?_⟩
    have hsub : {y | e k≤edist (F m (θ,y)) (F n (θ,y))} ⊆
        {y | e (k+1)≤edist (F m (θ,y)) (g y)} ∪ {y | e (k+1)≤edist (F n (θ,y)) (g y)} := by
      intro y hy
      by_contra hnot
      have h1 : edist (F m (θ,y)) (g y)<e (k+1) := lt_of_not_ge (fun h => hnot (Or.inl h))
      have h2 : edist (F n (θ,y)) (g y)<e (k+1) := lt_of_not_ge (fun h => hnot (Or.inr h))
      have hh := (edist_triangle (F m (θ,y)) (g y) (F n (θ,y))).trans_lt
        (ENNReal.add_lt_add h1 (by rwa [edist_comm] : edist (g y) (F n (θ,y))<e (k+1)))
      exact (not_lt_of_ge (show e k≤edist (F m (θ,y)) (F n (θ,y)) from hy)) (by rwa [← e_succ] at hh)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (hN m hm) (hN n hn)).trans (e_succ k).ge))
  let N (k : ℕ) (θ : Θ) := Nat.find (hne θ k)
  have hNm (k : ℕ) : Measurable (N k) := measurable_find (fun θ => hne θ k) (hgood k)
  let A (k : ℕ) (p : Θ × Y) := F (N k p.1) p
  have hFm : Measurable (fun p : (Θ × Y) × ℕ => F p.2 p.1) :=
    measurable_from_prod_countable_left hF
  have hAm (k : ℕ) : Measurable (A k) := hFm.comp
    (measurable_id.prodMk ((hNm k).comp measurable_fst))
  let J (p : Θ × Y) := limUnder atTop (fun k => A k p)
  refine ⟨J,(StronglyMeasurable.limUnder (l := atTop) fun k => (hAm k).stronglyMeasurable).measurable,?_⟩
  intro θ g hg
  let m (k : ℕ) := max (N k θ) (ExistsSeqTendstoAe.seqTendstoAeSeq hg (k+1))
  let E (k : ℕ) := {y | 2*e k≤edist (A k (θ,y)) (g y)}
  have hμ (k : ℕ) : κ θ (E k)≤2*e k := by
    have hN := Nat.find_spec (hne θ k) (N k θ) (m k) le_rfl (le_max_left _ _)
    have hm := ExistsSeqTendstoAe.seqTendstoAeSeq_spec hg (k+1) (m k) (le_max_right _ _)
    have hStep : e (k+1)≤e k := by rw [e_succ k]; exact le_self_add
    have hsub : E k⊆{y | e k≤edist (F (N k θ) (θ,y)) (F (m k) (θ,y))} ∪
        {y | e (k+1)≤edist (F (m k) (θ,y)) (g y)} := by
      intro y hy
      by_contra hnot
      have h1 : edist (F (N k θ) (θ,y)) (F (m k) (θ,y))<e k := lt_of_not_ge (fun h => hnot (Or.inl h))
      have h2 : edist (F (m k) (θ,y)) (g y)<e (k+1) := lt_of_not_ge (fun h => hnot (Or.inr h))
      have h3 := (edist_triangle (F (N k θ) (θ,y)) (F (m k) (θ,y)) (g y)).trans_lt
        (ENNReal.add_lt_add h1 h2)
      have h4 : e k+e (k+1)≤2*e k := by rw [two_mul]; exact add_le_add le_rfl hStep
      exact (not_lt_of_ge (show 2*e k≤edist (F (N k θ) (θ,y)) (g y) from hy)) (h3.trans_le h4)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hN hm).trans ?_))
    rw [two_mul]
    exact add_le_add le_rfl hStep
  have hsum : ∑' k,κ θ (E k)≠∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hμ)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    norm_num [e]
  have hAe := ae_eventually_notMem hsum
  filter_upwards [hAe] with y hy
  apply Tendsto.limUnder_eq
  apply EMetric.tendsto_nhds.2
  intro ε hε
  have hE : Tendsto (fun k => 2*e k) atTop (𝓝 0) := by
    simpa [e] using ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2:ℝ≥0∞)⁻¹<1)) (Or.inr (by norm_num))
  filter_upwards [hy, hE.eventually (gt_mem_nhds hε)] with k hk hεk
  exact (lt_of_not_ge hk).trans hεk

end IGBlueprint.Lib.N21_1Pair

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- The driving noise reading is Borel jointly in the finite lifted
word, the continuous radial code, and the observation time. -/
theorem measurable_paramInnovationRead {N : ℕ} (q b : ℝ) :
    Measurable (fun p : (ParamWord N × RadialCode) × ℝ≥0 =>
      diskInnovationRead (paramWord N p.1.1) q b (p.1.2,p.2)) := by
  have h (i : Fin N) : Measurable fun p : (ParamWord N × RadialCode) × ℝ≥0 => cotInt (paramGap i p.1) p.2 :=
    measurable_cotInt_at (g := fun p : (ParamWord N × RadialCode) × ℝ≥0 => paramGap i p.1)
      ((measurable_paramGap i).comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd
  have hρ (i : Fin N) : Measurable fun p : (ParamWord N × RadialCode) × ℝ≥0 => (p.1.1.2 i).2.1 :=
    (((measurable_pi_apply i).comp measurable_fst.fst.snd).snd.fst)
  have hW := measurable_decodeRadial_W.comp (measurable_fst.snd.prodMk measurable_snd :
    Measurable (fun p : (ParamWord N × RadialCode) × ℝ≥0 => (p.1.2,p.2)))
  have he : (fun p : (ParamWord N × RadialCode) × ℝ≥0 => diskInnovationRead (paramWord N p.1.1) q b (p.1.2,p.2)) =
      fun p => ((decodeRadial p.1.2).W p.2-p.1.1.1+(∑ i : Fin N,(p.1.1.2 i).2.1*cotInt (paramGap i p.1) p.2)/2)/Real.sqrt q-b*p.2 := by
    funext p
    unfold diskInnovationRead Radial.innovation
    dsimp only [Prod.fst,Prod.snd,paramWord_w]
    congr 2
    rw [← Equiv.sum_comp (paramLabel p.1.1)]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [paramLabel_ρ]
    have hh : (decodeRadial p.1.2).gap (paramWord N p.1.1) (paramLabel p.1.1 i)=paramGap i p.1 :=
      funext fun t => paramGap_eq i p.1.1 p.1.2 t
    rw [hh]
  rw [he]
  exact (((hW.sub measurable_fst.fst.fst).add ((Finset.measurable_sum _ fun i _ => (hρ i).mul (h i)).div_const 2)).div_const _).sub
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_snd))

/-- The predictable sum reading is jointly Borel at every supplied
extended stopping time, including the terminal lifetime. -/
theorem measurable_paramDiskPredReadAt {N : ℕ} (q b : ℝ) (φ : DiskTest) (n : ℕ) :
    Measurable (fun p : (ParamWord N × RadialCode) × ℝ≥0∞ => diskPredReadAt (paramWord N p.1.1) q b φ n (p.1.2,p.2)) := by
  let δ := ((n:ℝ)+1)⁻¹
  let Δ (i : ℕ) := (i:ℝ)*δ
  let V (i : ℕ) (p : (ParamWord N × RadialCode) × ℝ≥0∞) :=
    diskInnovationRead (paramWord N p.1.1) q b (p.1.2,(min p.2 (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal)
  have hV (i : ℕ) : Measurable (V i) := by
    let h (p : (ParamWord N × RadialCode) × ℝ≥0∞) : (ParamWord N × RadialCode) × ℝ≥0 :=
      (p.1,(min p.2 (↑(Δ i).toNNReal:ℝ≥0∞)).toNNReal)
    have hm : Measurable h := measurable_fst.prodMk (ENNReal.measurable_toNNReal.comp (measurable_snd.min measurable_const))
    change Measurable ((fun p : (ParamWord N × RadialCode) × ℝ≥0 =>
      diskInnovationRead (paramWord N p.1.1) q b (p.1.2,p.2)) ∘ h)
    exact (measurable_paramInnovationRead (N := N) q b).comp hm
  let K (p : ((ParamWord N × RadialCode) × ℝ≥0∞) × ℝ) := diskTestPoissonRead φ (p.1.1.2.1,p.2.toNNReal)
  have hK : Measurable K := (measurable_diskTestPoissonRead φ).comp
    (measurable_fst.fst.snd.fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hA (i : ℕ) : Measurable fun p : (ParamWord N × RadialCode) × ℝ≥0∞ => ∫ u in Δ (i-1)..Δ i,K (p,u) := by
    have hle : Δ (i-1)≤Δ i := grid_mono n (Nat.sub_le i 1)
    let I := Ioc (Δ (i-1)) (Δ i)
    have he : (fun p : (ParamWord N × RadialCode) × ℝ≥0∞ => ∫ u in Δ (i-1)..Δ i,K (p,u))=
      fun p : (ParamWord N × RadialCode) × ℝ≥0∞ => ∫ u,(univ ×ˢ I).indicator K (p,u) := by
      funext p
      rw [intervalIntegral.integral_of_le hle,← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun u => by simp [Set.indicator_apply,I])
    rw [he]
    exact ((hK.indicator (MeasurableSet.univ.prod measurableSet_Ioc)).stronglyMeasurable.integral_prod_right').measurable
  change Measurable fun p : (ParamWord N × RadialCode) × ℝ≥0∞ => ∑ i∈Finset.range ((n+1)^2),
    (∫ u in Δ (i-1)..Δ i,K (p,u))/δ*(V (i+1) p-V i p)
  exact Finset.measurable_sum _ fun i _ => ((hA i).div_const δ).mul ((hV (i+1)).sub (hV i))

end IGBlueprint.Lib.N21_1Pair
namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Ito
open LQGMetric

/-- Radial laws on a fixed-length parameter space, extended by zero on
unordered parameters. -/
def paramRadialKernel (q μ : ℝ) (hq : 0<q) (N : ℕ) : Kernel (ParamWord N) Radial where
  toFun u := if (paramWord N u).ordered then radial q μ (paramWord N u) else 0
  measurable' := by
    obtain ⟨⟨L,hL,hEq⟩,_⟩ := radial_probKernelOn q μ hq
    have hm : Measurable (fun u : ParamWord N => L (paramWord N u)) := hL.comp (measurable_paramWord N)
    have he : (fun u : ParamWord N => if (paramWord N u).ordered then radial q μ (paramWord N u) else 0)=
        fun u => if (paramWord N u).ordered then L (paramWord N u) else 0 := by
      funext u
      by_cases hu : (paramWord N u).ordered
      · simpa only [if_pos hu] using (hEq hu).symm
      · simp [hu]
    rw [he]
    exact hm.ite (measurableSet_paramOrdered N) measurable_const

instance paramRadialKernel_finite (q μ : ℝ) (hq : 0<q) (N : ℕ) : IsFiniteKernel (paramRadialKernel q μ hq N) where
  exists_univ_le := by
    refine ⟨1,by simp,fun u => ?_⟩
    change (if (paramWord N u).ordered then radial q μ (paramWord N u) else 0) univ≤1
    by_cases hu : (paramWord N u).ordered
    · rw [if_pos hu]
      letI := (radial_probKernelOn q μ hq).2 _ hu
      simp
    · simp [hu]

set_option maxHeartbeats 3000000 in
/-- A single jointly Borel family of terminal test limits, valid in every
ordered-word radial experiment. -/
theorem exists_paramDiskTerminalRead (q b : ℝ) (hq : 0<q) (N : ℕ) :
    ∃ J : DiskTest → ParamWord N × Radial → ℝ,(∀ φ,Measurable (J φ)) ∧
      ∀ (u : ParamWord N), (paramWord N u).ordered →
        ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
          (X : Ω → Radial) (B : ℝ≥0 → Ω → ℝ),
          RadialSDE q (b/Real.sqrt q) (paramWord N u) P F X B →
          P.map X=radial q (b/Real.sqrt q) (paramWord N u) →
          (∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) →
          ∀ (φ : DiskTest) (I : Ω → ℝ),
            TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X))
              (diskIntegrand (paramWord N u).data.length X φ)) atTop I →
            (fun ω => J φ (u,X ω))=ᵐ[P] I := by
  let κ := paramRadialKernel q (b/Real.sqrt q) hq N
  let A (φ : DiskTest) (n : ℕ) (p : ParamWord N × Radial) :=
    diskPredRead (paramWord N p.1) q b Radial.life φ n (encodeRadial p.2)
  have hA (φ : DiskTest) (n : ℕ) : Measurable (A φ n) := by
    let f (p : ParamWord N × Radial) : (ParamWord N × RadialCode) × ℝ≥0∞ := ((p.1,encodeRadial p.2),p.2.life)
    have hf : Measurable f :=
      (measurable_fst.prodMk (measurable_encodeRadial.comp measurable_snd)).prodMk
        (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd)
    have hm := (measurable_paramDiskPredReadAt (N := N) q b φ n).comp hf
    exact hm
  have hConv (φ : DiskTest) (u : ParamWord N) : ∃ j : Radial → ℝ,
      TendstoInMeasure (κ u) (fun n r => A φ n (u,r)) atTop j := by
    by_cases hu : (paramWord N u).ordered
    · obtain ⟨Q,I,hQ,hL,hI,hG,hCouple,hAbs⟩ := exists_diskExperimentJoint (C := 0) (b := b) hq hu
      obtain ⟨j,hjm,hj,_⟩ := disk_terminal_read_limit hq hu hQ.radialSDE hL
        (fun p => decodeRadial_continuous p.2) φ (hI φ).2.2
      refine ⟨j,?_⟩
      change TendstoInMeasure (if (paramWord N u).ordered then radial q (b/Real.sqrt q) (paramWord N u) else 0) _ _ _
      rw [if_pos hu]
      exact hj
    · refine ⟨0,?_⟩
      have h0 : κ u=0 := by simp [κ,paramRadialKernel,hu]
      rw [h0]
      intro ε hε
      simp
  choose J hJm hJ using fun φ => exists_measurable_kernel_limit κ (A φ) (hA φ) (hConv φ)
  refine ⟨J,hJm,?_⟩
  intro u hu Ω mΩ P F X B hs hL hc φ I hI
  obtain ⟨j,hjm,hj,hEq⟩ := disk_terminal_read_limit hq hu hs hL hc φ hI
  have hκ : κ u=radial q (b/Real.sqrt q) (paramWord N u) := by simp [κ,paramRadialKernel,hu]
  have h1 := hJ φ u j (by simpa only [hκ,A] using hj)
  rw [hκ,← hL] at h1
  have hp : (fun ω => J φ (u,X ω))=ᵐ[P] j ∘ X := ae_of_ae_map hs.2.1.aemeasurable h1
  exact hp.trans hEq



open IGBlueprint.Lib.N2_2Noise (gam)
open LQGMetric

/-- The Gaussian mixture depends on the radial path and terminal reads;
changing the sample space along a measurable radial observation preserves
its joint law. -/
theorem diskGaussJoint_map_radial {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Radial} (hX : Measurable X)
    (a : CircleWord) (q C : ℝ) {I : DiskTest → Ω → ℝ} {J : DiskTest → Radial → ℝ}
    (hJ : ∀ φ,Measurable (J φ)) (hEq : ∀ φ,(J φ ∘ X)=ᵐ[P] I φ) :
    diskGaussJoint a q C (P.map X) id Radial.life J=
      diskGaussJoint a q C P X (Radial.life ∘ X) I := by
  unfold diskGaussJoint
  have hprod : (P.map X).prod gam=(P.prod gam).map (Prod.map X id) := by
    rw [← Measure.map_prod_map P gam hX measurable_id,Measure.map_id]
  rw [hprod]
  have hτ := IGBlueprint.Lib.OneUnique.measurable_life
  rw [Measure.map_map (measurable_diskGaussPair a q C measurable_id hτ hJ) (hX.prodMap measurable_id)]
  apply Measure.map_congr
  have hA : ∀ᵐ ω ∂P,∀ n,J (diskGen n) (X ω)=I (diskGen n) ω := ae_all_iff.2 fun n => hEq (diskGen n)
  have hfst : (P.prod gam).map Prod.fst=P := by rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hp := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hA)
  filter_upwards [hp] with p he
  have hval : diskGaussValues a.data.length id Radial.life J (X p.1,p.2)=
      diskGaussValues a.data.length X (Radial.life ∘ X) I p := by
    funext n
    unfold diskGaussValues
    change -J (diskGen n) (X p.1)+_ = -I (diskGen n) p.1+_
    rw [he n]
    rfl
  change (X p.1,pairJInv dWin (diskGenLift (diskGaussValues a.data.length id Radial.life J (X p.1,p.2)))+_) =
    (X p.1,pairJInv dWin (diskGenLift (diskGaussValues a.data.length X (Radial.life ∘ X) I p))+_)
  rw [hval]

/-- The deterministic harmonic distribution is jointly Borel in the word. -/
theorem measurable_diskInitialMean (q C : ℝ) :
    Measurable (fun a : CircleWord => regular dWin (a.harmonic q C)) := by
  apply measurable_distOn_iff.2
  intro φ
  have he : (fun a : CircleWord => regular dWin (a.harmonic q C) φ)=fun a : CircleWord => ∫ z,a.harmonic q C z*φ z :=
    funext fun a => IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C) φ
  rw [he]
  exact ((measurable_wordHarmonic q C).mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-- Borel mixture law on each fixed-length word space. -/
theorem measurable_paramDiskJoint (q b C : ℝ) (hq : 0<q) (N : ℕ)
    {J : DiskTest → ParamWord N × Radial → ℝ} (hJ : ∀ φ,Measurable (J φ)) :
    Measurable (fun u => diskGaussJoint (paramWord N u) q C (paramRadialKernel q (b/Real.sqrt q) hq N u)
      id Radial.life (fun φ r => J φ (u,r))) := by
  let κ := paramRadialKernel q (b/Real.sqrt q) hq N
  let K : Kernel (ParamWord N) (Radial × (ℕ → ℝ)) :=
    ⟨fun u => (κ u).prod gam,(InteractingSLE.Exist.Param12.measurable_prod_const gam).comp κ.measurable⟩
  haveI : IsFiniteKernel K := by
    refine ⟨1,by simp,fun u => ?_⟩
    change ((κ u).prod gam) univ≤1
    rw [← Set.univ_prod_univ,Measure.prod_prod,show gam univ=1 from measure_univ,mul_one]
    change (if (paramWord N u).ordered then radial q (b/Real.sqrt q) (paramWord N u) else 0) univ≤1
    by_cases hu : (paramWord N u).ordered
    · rw [if_pos hu]
      letI := (radial_probKernelOn q (b/Real.sqrt q) hq).2 _ hu
      simp
    · simp [hu]
  let L (p : ParamWord N × (Radial × (ℕ → ℝ))) : DiskPair :=
    (p.2.1,diskGaussField N Prod.snd (Radial.life ∘ Prod.snd) J ((p.1,p.2.1),p.2.2)+
      regular dWin ((paramWord N p.1).harmonic q C))
  have hL : Measurable L := by
    apply measurable_snd.fst.prodMk
    apply measurable_distOn_iff.2
    intro φ
    exact ((measurable_distOn_apply φ).comp ((measurable_diskGaussField measurable_snd
      (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd) N hJ).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))).add
      ((measurable_distOn_apply φ).comp ((measurable_diskInitialMean q C).comp ((measurable_paramWord N).comp measurable_fst)))
  apply Measure.measurable_of_measurable_coe _
  intro E hE
  have he : (fun u => diskGaussJoint (paramWord N u) q C (κ u) id Radial.life
      (fun φ r => J φ (u,r)) E)=fun u => K u (Prod.mk u ⁻¹' (L ⁻¹' E)) := by
    funext u
    unfold diskGaussJoint
    have hlen : (paramWord N u).data.length=N := by simp [paramWord]
    have hsection (φ : DiskTest) : Measurable (fun r => J φ (u,r)) := (hJ φ).comp (measurable_const.prodMk measurable_id)
    have hm := measurable_diskGaussPair (paramWord N u) q C (X := id) measurable_id
      (τ := Radial.life) IGBlueprint.Lib.OneUnique.measurable_life hsection
    rw [Measure.map_apply hm hE,hlen]
    rfl
  rw [he]
  exact Kernel.measurable_kernel_prodMk_left (κ := K) (hL hE)

/-- The joint field law admits a measurable choice on all ordered words,
and agrees with every Gaussian mixture construction from the terminal
integrals in a continuous radial experiment. -/
theorem exists_diskJointKernel (q b C : ℝ) (hq : 0<q) :
    ∃ L : CircleWord → Measure DiskPair,Measurable L ∧
      (∀ a, a.ordered → Coupling (L a) (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)) ∧
        GFF (L a) (fun p => a.absolute q b p.2) (a.harmonic q C+insertion (a.strength q) b)) ∧
      ∀ (a : CircleWord),a.ordered → ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
        (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Radial) (B : ℝ≥0 → Ω → ℝ),
        RadialSDE q (b/Real.sqrt q) a P F X B → P.map X=radial q (b/Real.sqrt q) a →
        (∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) →
        ∀ I : DiskTest → Ω → ℝ,
          (∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X))
            (diskIntegrand a.data.length X φ)) atTop (I φ)) →
          L a=diskGaussJoint a q C P X (Radial.life ∘ X) I := by
  choose J hJ hI using exists_paramDiskTerminalRead q b hq
  let L (a : CircleWord) := diskGaussJoint a q C
    (paramRadialKernel q (b/Real.sqrt q) hq a.data.length (readParamWord a.data.length a))
    id Radial.life (fun φ r => J a.data.length φ (readParamWord a.data.length a,r))
  have hL : Measurable L := by
    apply measurable_word_of_fixedLength
    intro N
    have he : L ∘ paramWord N=fun u => diskGaussJoint (paramWord N u) q C
        (paramRadialKernel q (b/Real.sqrt q) hq N u) id Radial.life (fun φ r => J N φ (u,r)) := by
      funext u
      have hread (M : ℕ) (v : ParamWord M) : readParamWord M (paramWord M v)=v := by
        apply Prod.ext
        · rfl
        · funext i
          simp [readParamWord,paramWord,List.getElem?_ofFn,i.isLt]
      let f (M : ℕ) := diskGaussJoint (paramWord N u) q C
        (paramRadialKernel q (b/Real.sqrt q) hq M (readParamWord M (paramWord N u)))
        id Radial.life (fun φ r => J M φ (readParamWord M (paramWord N u),r))
      change f (paramWord N u).data.length = _
      rw [paramWord_length]
      simp only [f,hread]
    rw [he]
    exact measurable_paramDiskJoint q b C hq N (hJ N)
  have hAgree (a : CircleWord) (ha : a.ordered) (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Radial) (B : ℝ≥0 → Ω → ℝ)
      (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
      (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
      (I : DiskTest → Ω → ℝ) (hLim : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X))
        (diskIntegrand a.data.length X φ)) atTop (I φ)) : L a=diskGaussJoint a q C P X (Radial.life ∘ X) I := by
    letI : IsProbabilityMeasure P := hs.1
    let N := a.data.length
    let u := readParamWord N a
    have he : paramWord N u=a := paramWord_read N rfl
    have hu : (paramWord N u).ordered := he.symm ▸ ha
    have hk : paramRadialKernel q (b/Real.sqrt q) hq N u=P.map X := by
      change (if (paramWord N u).ordered then radial q (b/Real.sqrt q) (paramWord N u) else 0)=_
      rw [if_pos hu,he,hLaw]
    change diskGaussJoint a q C (paramRadialKernel q (b/Real.sqrt q) hq N u) id Radial.life (fun φ r => J N φ (u,r))=_
    rw [hk]
    apply diskGaussJoint_map_radial hs.2.1 a q C (fun φ => (hJ N φ).comp (measurable_const.prodMk measurable_id))
    intro φ
    exact hI N u hu Ω P F X B (he.symm ▸ hs) (he.symm ▸ hLaw) hc φ (I φ) (by simpa only [he] using hLim φ)
  refine ⟨L,hL,?_,hAgree⟩
  intro a ha
  obtain ⟨Q,I,hQ,hLaw,hLim,hG,hCouple,hAbs⟩ := exists_diskExperimentJoint (C := C) (b := b) hq ha
  rw [hAgree a ha RadialExperimentCode Q experimentFiltration _ _ hQ.radialSDE hLaw
    (fun p => decodeRadial_continuous p.2) I (fun φ => (hLim φ).2.2)]
  exact ⟨hCouple,hAbs⟩

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.diskGaussJoint_map_radial
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_diskInitialMean
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_paramDiskJoint
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskJointKernel

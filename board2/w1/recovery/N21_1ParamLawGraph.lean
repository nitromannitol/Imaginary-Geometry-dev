import IGBlueprint.Lib.N21_1PairCanonicalLaw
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

end IGBlueprint.Lib.N21_1Pair

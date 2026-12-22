import IGBlueprint.Lib.N21_1PairMarkovGiven
import InteractingSLE.Spec.Exist.Param12BorelTest

/-!
# Node 21.1, Fact 1: a countable test for the joint law of the noise and the radial path

`IsRadCode q μ a ν` says that `ν`, a law on pairs (noise code, path code), is carried by the solution
codes of the word `a`, has the Wiener code law as its first marginal, and that at dyadic times
`s ≤ t` the noise increment over `(s,t]` is Gaussian and independent of the pair stopped at `s`.

* `isRadCode_of_experiment`: every radial experiment gives such a law.
* `IsRadCode.sde`: such a law is a radial experiment on the code space.
* `IsRadCode.unique`: for `0 < q` there is at most one such law.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1KernelBorel

open InteractingSLE.Sec2.Assembly (PCode enc dyad flr)
open InteractingSLE.Exist.Param12 (wienerCode map_enc_eq_wienerCode dyadUp dyadUp_mono lt_dyadUp
  tendsto_dyadUp indep_comap_of_tendsto)
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)

/-! ## The stopped pair and its filtration -/

/-- The pair (noise code, path code) stopped at `t`. -/
def stopPair (t : ℝ≥0) (c : RadialExperimentCode) : RadialExperimentCode :=
  (stopAngleCode t c.1, stopRadialCode t c.2)

theorem measurable_stopPair (t : ℝ≥0) : Measurable (stopPair t) :=
  ((measurable_stopAngleCode t).comp measurable_fst).prodMk
    ((measurable_stopRadialCode t).comp measurable_snd)

/-- The filtration of the stopped pairs. -/
def pairFilt : Filtration ℝ≥0 (inferInstance : MeasurableSpace RadialExperimentCode) where
  seq t := MeasurableSpace.comap (stopPair t) inferInstance
  mono' s t hst := by
    change MeasurableSpace.comap (stopPair s) inferInstance ≤ MeasurableSpace.comap (stopPair t) inferInstance
    have he : stopPair s = stopPair s ∘ stopPair t := funext fun c =>
      Prod.ext (stopAngleCode_stop s t hst c.1).symm (stopRadialCode_stop s t hst c.2).symm
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_stopPair s).comap_le
  le' t := (measurable_stopPair t).comap_le

theorem measurable_stopPair_filt (t : ℝ≥0) : Measurable[pairFilt t] (stopPair t) :=
  Measurable.of_comap_le le_rfl

/-- The noise read from the pair. -/
def pairNoise (t : ℝ≥0) (c : RadialExperimentCode) : ℝ := codeNoise t c.1

theorem measurable_pairNoise (t : ℝ≥0) : Measurable (pairNoise t) :=
  (measurable_codeNoise t).comp measurable_fst

theorem measurable_fst_filt (t : ℝ≥0) :
    Measurable[pairFilt t, codeFiltration t] (Prod.fst : RadialExperimentCode → PCode) := by
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨Prod.fst ⁻¹' A, measurable_fst hA, rfl⟩

theorem adapted_pairNoise : Adapted pairFilt pairNoise := fun t =>
  (adapted_codeNoise t).comp (measurable_fst_filt t)

/-- The path read from the pair. -/
def pairPath (c : RadialExperimentCode) : Radial := decodeRadial c.2

theorem measurable_pairPath : Measurable pairPath := measurable_decodeRadial.comp measurable_snd

theorem adapted_pairPath : Adapted pairFilt fun t c => (pairPath c).past t := by
  intro t
  have hm : Measurable fun c : RadialCode => ((decodeRadial c).W, (decodeRadial c).V, (decodeRadial c).life) :=
    (measurable_decodeAngle.comp measurable_fst).prodMk
      ((Measurable.of_eval fun i => measurable_decodeAngle.comp
        ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)
  have he : (fun c => (pairPath c).past t) =
      ((fun c : RadialCode => ((decodeRadial c).W, (decodeRadial c).V, (decodeRadial c).life)) ∘
        Prod.snd) ∘ stopPair t := funext fun c => past_of_stopRadialCode c.2 t
  change Measurable[pairFilt t] fun c => (pairPath c).past t
  rw [he]
  exact (hm.comp measurable_snd).comp (measurable_stopPair_filt t)

/-! ## The test -/

/-- The codes used in the test: solution codes in normal form. -/
def goodPair (q μ : ℝ) (a : CircleWord) (c : RadialExperimentCode) : Prop :=
  codeSolves q μ a c ∧ decodeAngle c.1 0 = 0 ∧ enc (decodeAngle c.1) = c.1 ∧
    encodeRadial (decodeRadial c.2) = c.2

/-- **The countable test** for the joint law of the noise and the radial path. -/
def IsRadCode (q μ : ℝ) (a : CircleWord) (ν : Measure RadialExperimentCode) : Prop :=
  (∀ᵐ c ∂ν, goodPair q μ a c) ∧ ν.map Prod.fst = wienerCode ∧
    ∀ n k n' k' : ℕ, dyad n k ≤ dyad n' k' →
      ν.map (fun c => (stopPair (dyad n k) c, pairNoise (dyad n' k') c - pairNoise (dyad n k) c)) =
        (ν.map (stopPair (dyad n k))).prod (gaussianReal 0 (dyad n' k' - dyad n k))

/-- The path part of the test, without the noise code. -/
theorem goodPair.solves {q μ : ℝ} {a : CircleWord} {c : RadialExperimentCode} (h : goodPair q μ a c) :
    (pairPath c).solves q μ a (pairNoise · c) := by
  have he : (pairNoise · c) = decodeAngle c.1 := by
    funext t; simp [pairNoise, codeNoise, h.2.1]
  rw [he]; exact codeSolves_iff.1 h.1

theorem goodPair.enc_noise {q μ : ℝ} {a : CircleWord} {c : RadialExperimentCode}
    (h : goodPair q μ a c) : enc (pairNoise · c) = c.1 := by
  have he : (pairNoise · c) = decodeAngle c.1 := by
    funext t; simp [pairNoise, codeNoise, h.2.1]
  rw [he]; exact h.2.2.1

/-! ## Every experiment passes the test -/

section Experiment

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ} {X : Ω → Radial}

omit [IsProbabilityMeasure P] in
/-- The increment of a Brownian motion is Gaussian. -/
theorem map_incr (hB : IsFilteredBrownianReal F B P) {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s) := by
  have h := (hB.1.toIsPreBrownianReal.hasLaw_sub t s).map_eq
  rw [show (B t - B s) = fun ω => B t ω - B s ω from rfl] at h
  rw [h]
  congr 1
  apply NNReal.eq
  rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hst]
  exact abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))

theorem measurableSet_goodPair (q μ : ℝ) (a : CircleWord) :
    MeasurableSet {c : RadialExperimentCode | goodPair q μ a c} := by
  have h₁ : Measurable fun c : RadialExperimentCode => decodeAngle c.1 :=
    measurable_decodeAngle.comp measurable_fst
  refine (measurableSet_setOfPred.2 (measurable_codeSolves q μ a)).inter
    ((measurableSet_eq_fun ((measurable_pi_apply 0).comp h₁) measurable_const).inter
      ((measurableSet_eq_fun (IGBlueprint.Lib.OneStrong.measurable_enc.comp h₁) measurable_fst).inter
        (measurableSet_eq_fun (measurable_encodeRadial.comp (measurable_decodeRadial.comp measurable_snd))
          measurable_snd)))

theorem isRadCode_of_experiment (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hX : Adapted F fun t ω => (X ω).past t) (hXm : Measurable X)
    (hs : ∀ᵐ ω ∂P, (X ω).solves q μ a (B · ω)) :
    IsRadCode q μ a (P.map fun ω => (enc (B · ω), encodeRadial (X ω))) := by
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB.2.1 t).mono (F.le t) le_rfl
  have hb : Measurable fun ω => enc (B · ω) :=
    IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval hBm)
  have hx : Measurable fun ω => encodeRadial (X ω) := measurable_encodeRadial.comp hXm
  have hG : Measurable fun ω => (enc (B · ω), encodeRadial (X ω)) := hb.prodMk hx
  have hXc : ∀ᵐ ω ∂P, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i) :=
    hs.mono fun ω hω => ⟨hω.1.1, hω.1.2.1⟩
  refine ⟨(ae_map_iff hG.aemeasurable (measurableSet_goodPair q μ a)).2 ?_, ?_, fun n k n' k' hst => ?_⟩
  · filter_upwards [hs, hXc] with ω hω hc
    refine ⟨codeSolves_iff.2 ?_, ?_, ?_, ?_⟩
    · simpa only [decodeAngle_enc (hBc ω), decodeRadial_encode hc] using hω
    · simp [decodeAngle_enc (hBc ω), hB0 ω]
    · simp only [decodeAngle_enc (hBc ω)]
    · simp only [decodeRadial_encode hc]
  · rw [Measure.map_map measurable_fst hG]
    exact map_enc_eq_wienerCode hB.1.toIsPreBrownianReal
  · set s := dyad n k
    set t := dyad n' k'
    let y (ω : Ω) : RadialExperimentCode := (enc (fun r => B (min s r) ω), encodePast (X ω) s)
    have hy : Measurable[F s] y := by
      have hu : Measurable[F s] fun ω => enc (fun r => B (min s r) ω) := by
        let : MeasurableSpace Ω := F s
        exact IGBlueprint.Lib.OneStrong.measurable_enc.comp
          (Measurable.of_eval fun r => (hB.2.1 (min s r)).mono (F.mono (min_le_left _ _)) le_rfl)
      exact hu.prodMk (adapted_encodePast hX s)
    have hym : Measurable y := hy.mono (F.le s) le_rfl
    have hye : (fun ω => stopPair s (enc (B · ω), encodeRadial (X ω))) =ᵐ[P] y := by
      filter_upwards [hXc] with ω hc
      refine Prod.ext ?_ (encodePast_eq_stopRadialCode hc s).symm
      simp only [stopPair, stopAngleCode, y, decodeAngle_enc (hBc ω)]
    have hI : Measurable fun ω => B t ω - B s ω := (hBm t).sub (hBm s)
    have hind : IndepFun y (fun ω => B t ω - B s ω) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (hB.2.2 s t hst).symm hy.comap_le
    have hn (r : ℝ≥0) (ω : Ω) : pairNoise r (enc (B · ω), encodeRadial (X ω)) = B r ω := by
      simp [pairNoise, codeNoise, decodeAngle_enc (hBc ω), hB0 ω]
    have hΦ : Measurable fun c => (stopPair s c, pairNoise t c - pairNoise s c) :=
      (measurable_stopPair s).prodMk ((measurable_pairNoise t).sub (measurable_pairNoise s))
    rw [Measure.map_map hΦ hG,
      Measure.map_map (measurable_stopPair s) hG]
    have e1 : P.map ((fun c => (stopPair s c, pairNoise t c - pairNoise s c)) ∘
        fun ω => (enc (B · ω), encodeRadial (X ω))) = P.map fun ω => (y ω, B t ω - B s ω) := by
      refine Measure.map_congr ?_
      filter_upwards [hye] with ω h
      simp only [Function.comp_apply, hn]
      exact Prod.ext h rfl
    rw [e1, Measure.map_congr (show stopPair s ∘ (fun ω => (enc (B · ω), encodeRadial (X ω))) =ᵐ[P] y from hye),
      (indepFun_iff_map_prod_eq_prod_map_map hym.aemeasurable hI.aemeasurable).1 hind, map_incr hB hst]

end Experiment

/-! ## A law passing the test is an experiment -/

/-- The Wiener code law carries the canonical Brownian motion. -/
theorem wiener_noise : IsFilteredBrownianReal codeFiltration codeNoise wienerCode := by
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := IGBlueprint.Lib.OneUnique.exists_goodBM
  let : IsProbabilityMeasure P := hP
  have h := codeNoise_isFilteredBrownian (InteractingSLE.OneForce.isFilteredBrownianReal_natFilt hB hBm) hBc hB0
  rwa [map_enc_eq_wienerCode hB.toIsPreBrownianReal] at h

section Law

variable {q μ : ℝ} {a : CircleWord} {ν ν' : Measure RadialExperimentCode}

theorem IsRadCode.isBrownian (h : IsRadCode q μ a ν) : IsBrownianReal pairNoise ν := by
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun c => continuous_codeNoise c.1⟩
  have hH : Measurable fun c : PCode => I.restrict (codeNoise · c) :=
    Measurable.of_eval fun i => measurable_codeNoise i.val
  refine ⟨(hH.comp measurable_fst).aemeasurable, ?_⟩
  change ν.map ((fun c : PCode => I.restrict (codeNoise · c)) ∘ Prod.fst) = _
  rw [← Measure.map_map hH measurable_fst, h.2.1]
  exact (wiener_noise.1.hasLaw I).map_eq

theorem IsRadCode.indep_dyad [IsProbabilityMeasure ν] (h : IsRadCode q μ a ν) {n k n' k' : ℕ}
    (hle : dyad n k ≤ dyad n' k') :
    Indep (MeasurableSpace.comap (fun c => pairNoise (dyad n' k') c - pairNoise (dyad n k) c) inferInstance)
      (pairFilt (dyad n k)) ν := by
  have hO := measurable_stopPair (dyad n k)
  have hI : Measurable fun c => pairNoise (dyad n' k') c - pairNoise (dyad n k) c :=
    (measurable_pairNoise _).sub (measurable_pairNoise _)
  have h3 := h.2.2 n k n' k' hle
  have hlaw : ν.map (fun c => pairNoise (dyad n' k') c - pairNoise (dyad n k) c) =
      gaussianReal 0 (dyad n' k' - dyad n k) := by
    have := congrArg (Measure.map Prod.snd) h3
    rw [Measure.map_map measurable_snd (hO.prodMk hI), Measure.map_snd_prod,
      Measure.map_apply hO MeasurableSet.univ, preimage_univ, measure_univ, one_smul] at this
    exact this
  have hind : IndepFun (stopPair (dyad n k))
      (fun c => pairNoise (dyad n' k') c - pairNoise (dyad n k) c) ν := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hO.aemeasurable hI.aemeasurable, hlaw]
    exact h3
  exact ((IndepFun_iff_Indep _ _ _).1 hind).symm

theorem IsRadCode.filtered [IsProbabilityMeasure ν] (h : IsRadCode q μ a ν) :
    IsFilteredBrownianReal pairFilt pairNoise ν := by
  refine ⟨h.isBrownian, adapted_pairNoise, fun s t hst => ?_⟩
  refine indep_comap_of_tendsto (pairFilt.le s)
    (X := fun m c => pairNoise (dyadUp m t) c - pairNoise (dyadUp m s) c)
    (fun m => (measurable_pairNoise _).sub (measurable_pairNoise _))
    ((measurable_pairNoise _).sub (measurable_pairNoise _)) (ae_of_all _ fun c => ?_) fun m => ?_
  · have hc : Continuous fun r => pairNoise r c := continuous_codeNoise c.1
    exact ((hc.tendsto t).comp (tendsto_dyadUp t)).sub ((hc.tendsto s).comp (tendsto_dyadUp s))
  · exact indep_of_indep_of_le_right
      (h.indep_dyad (n := m) (k := flr m s + 1) (n' := m) (k' := flr m t + 1) (dyadUp_mono hst m))
      (pairFilt.mono (lt_dyadUp m s).le)

theorem IsRadCode.ae_solves (h : IsRadCode q μ a ν) :
    ∀ᵐ c ∂ν, (pairPath c).solves q μ a (pairNoise · c) := h.1.mono fun _ hc => hc.solves

/-- A law passing the test is a radial experiment on the code space. -/
theorem IsRadCode.radialLaw [IsProbabilityMeasure ν] (h : IsRadCode q μ a ν) :
    RadialLaw q μ a (ν.map pairPath) :=
  ⟨⟨RadialExperimentCode, inferInstance, ν⟩, pairFilt, pairPath, pairNoise,
    ⟨inferInstance, measurable_pairPath, h.filtered, adapted_pairPath, h.ae_solves⟩,
    measurable_pairPath.aemeasurable, rfl⟩

/-- A causal solution on the Wiener space determines every law passing the test. -/
theorem IsRadCode.eq_read [IsProbabilityMeasure ν] (hq : 0 < q) (h : IsRadCode q μ a ν) {R : PCode → Radial}
    (hR : Measurable R) (hRa : Adapted (hullFilt codeFiltration wienerCode) fun t c => (R c).past t)
    (hRs : ∀ᵐ c ∂wienerCode, (R c).solves q μ a (codeNoise · c)) :
    ν = wienerCode.map fun c => (c, encodeRadial (R c)) := by
  have hf : Measure.QuasiMeasurePreserving (Prod.fst : RadialExperimentCode → PCode) ν wienerCode :=
    ⟨measurable_fst, h.2.1.le.absolutelyContinuous⟩
  have hB := filteredBrownian_hull h.filtered
  have hX₁ : Adapted (hullFilt pairFilt ν) fun t c => (pairPath c).past t := fun t =>
    (adapted_pairPath t).mono (le_hullFilt pairFilt ν t) le_rfl
  have hX₂ : Adapted (hullFilt pairFilt ν) fun t (c : RadialExperimentCode) => (R c.1).past t := by
    intro t S hS
    obtain ⟨hE, E', hE', he⟩ := MeasurableSpace.measurableSet_inf.1 (hRa t hS)
    exact MeasurableSpace.measurableSet_inf.2
      ⟨measurable_fst hE, _, measurable_fst_filt t hE', hf.preimage_ae_eq he⟩
  have hs₂ : ∀ᵐ c ∂ν, (R c.1).solves q μ a (pairNoise · c) := hf.ae hRs
  have he := radial_pathwise_same_brownian hq hB (fun c => continuous_codeNoise c.1)
    (fun c => codeNoise_zero c.1) hX₁ hX₂ h.ae_solves hs₂ (hullFilt_initial_null pairFilt)
  have hG : Measurable fun c : PCode => (c, encodeRadial (R c)) :=
    measurable_id.prodMk (measurable_encodeRadial.comp hR)
  rw [← h.2.1, Measure.map_map hG measurable_fst]
  conv_lhs => rw [← Measure.map_id (μ := ν)]
  refine Measure.map_congr ?_
  filter_upwards [he, h.1] with c hc hg
  refine Prod.ext rfl ?_
  change c.2 = encodeRadial (R c.1)
  rw [← hc]
  exact hg.2.2.2.symm

/-- **At most one law passes the test.** -/
theorem IsRadCode.unique [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (hq : 0 < q)
    (h : IsRadCode q μ a ν) (h' : IsRadCode q μ a ν') : ν = ν' := by
  obtain ⟨R, hR, hRa, hRs, -⟩ := exists_canonical_radial_law hq h.filtered
    (fun c => continuous_codeNoise c.1) (fun c => codeNoise_zero c.1) adapted_pairPath
    measurable_pairPath h.ae_solves
  have hW : ν.map (fun c => enc (pairNoise · c)) = wienerCode :=
    map_enc_eq_wienerCode h.isBrownian.toIsPreBrownianReal
  rw [hW] at hRa hRs
  rw [h.eq_read hq hR hRa hRs, h'.eq_read hq hR hRa hRs]

/-- Every ordered live word has a law passing the test. -/
theorem exists_isRadCode (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) :
    ∃ ν : Measure RadialExperimentCode, IsProbabilityMeasure ν ∧ IsRadCode q μ a ν := by
  obtain ⟨P, hP, F, X, hX, -, -⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  let : IsProbabilityMeasure P := hP
  exact ⟨_, inferInstance,
    isRadCode_of_experiment hX.2.2.1 continuous_codeNoise codeNoise_zero hX.2.2.2.1 hX.2.1 hX.2.2.2.2⟩

/-- The radial law is the path marginal of the law passing the test. -/
theorem IsRadCode.radial_eq [IsProbabilityMeasure ν] (hq : 0 < q) (h : IsRadCode q μ a ν) :
    radial q μ a = ν.map pairPath :=
  radialLaw_unique hq (Classical.epsilon_spec ⟨_, h.radialLaw⟩) h.radialLaw

end Law

end IGBlueprint.Lib.N21_1KernelBorel

import IGBlueprint.Lib.N79_1DkmDsc
import IGBlueprint.Lib.N79_1DkfMkv

/-!
# Node 79.1: the mean of the grown cut, without hypotheses

`N79_1Cmn` proves `CutMean` from the older `DiscMarkov` of `GaMarkov79`, which asks for the exact variance. Here the same proofs use `disc_markov`, where the variance is between two Green values:
`var_lim` is `var_limit` with any harmonic mean; `char_lim`, `harmonicPart` and `cutMean_of_parts` are the proofs of `N79_1CmnHar` and `N79_1CmnAsm`. `cutMean`: the result; `markov`: the Markov
property at the grown cut.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dkm

section Harmonic

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QMarkov IGBlueprint.Lib.N79_1Field N37_4Fin IGBlueprint.Lib.N79_1CmnHar

variable {p : PairParameters} {I : AnnularCut} {s : ℝ} {F : Fld I.window → AnnularCut}

/-- `var_limit` for the field of the window of a cut with any harmonic mean. -/
theorem var_lim {J : AnnularCut} (hJ : J.marked) {u : ℂ → ℝ} (hu : Harmonic (points J.window) u) (f : Test (⊤ : Window))
    (hf : tsupport (f : ℂ → ℝ) ⊆ points J.window) (v : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, QuantumZipper.zeroGFFTestCov (points (win (block (inside J n) : Set ℂ))) f f ≤ v n ∧
      v n ≤ QuantumZipper.zeroGFFTestCov (points J.window) f f) :
    Tendsto (fun n => Complex.exp (-(v n : ℂ) / 2) * cis (∫ z, u z * f z)) atTop (𝓝 (∫ k, cis (k (asTest J.window f)) ∂gffLaw J.window u)) := by
  have eW := asTest_coe' f hf
  have hadm := QLines.cut_window_admissible hJ
  have hex : ∀ C, IsCompact C → C ⊆ points J.window →
      ∀ᶠ n in atTop, C ⊆ points (win (block (inside J n) : Set ℂ)) := fun C hC hCJ =>
    (cover J hC hCJ).mono fun n hn => hn.trans
      (interior_maximal (core_sub_block _) (isOpen_biUnion fun _ _ => Metric.isOpen_ball))
  have hlim := IGBlueprint.Lib.N79_1Disc.tendsto_zeroGFFTestCov
    (V := fun n => points (win (block (inside J n) : Set ℂ))) (W := J.window)
    (fun a b h => interior_mono (iUnion₂_subset fun d hd =>
      subset_biUnion_of_mem (u := fun d => (Lib.N79_1Cross.disc d : Set ℂ)) ((inside_sublist J h).subset hd)))
    (fun n => interior_subset.trans (block_inside J n)) hex hadm (asTest J.window f) (asTest J.window f)
  rw [eW] at hlim
  have hv : Tendsto v atTop (𝓝 (QuantumZipper.zeroGFFTestCov (points J.window) f f)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds (hb.mono fun _ h => h.1)
      (hb.mono fun _ h => h.2)
  have hexp : Tendsto (fun n => Complex.exp (-(v n : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (-(QuantumZipper.zeroGFFTestCov (points J.window) f f : ℂ) / 2))) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp hv
    exact (Complex.continuous_exp.tendsto _).comp (h.neg.div_const 2)
  have hR : ∫ k, cis (k (asTest J.window f)) ∂gffLaw J.window u =
      Complex.exp (-(QuantumZipper.zeroGFFTestCov (points J.window) f f : ℂ) / 2) * cis (∫ z, u z * f z) := by
    rw [IGBlueprint.Lib.N79_1Disc.integral_cis_gffLaw hadm (loc_harmonic hu), eW, mul_comm]
    rfl
  rw [hR]
  exact hexp.mul_const _

/-- **The characters of the conditional law.** -/
theorem char_lim (hloc : CutLocal p) (hG : Grown p I s F) (f : Test (⊤ : Window)) :
    ∀ᵐ h ∂I.gaussian p, ∀ u : ℂ → ℝ, tsupport (f : ℂ → ℝ) ⊆ points (F h).window → Harmonic (points (F h).window) u →
      Tendsto (fun n => ((I.gaussian p)[fun k => k (asTest I.window f) | outside I (inside (F h) n)]) h) atTop
        (𝓝 (∫ z, u z * f z)) →
      ((I.gaussian p)[fun k => cis (k (asTest I.window f)) | all hloc hG]) h =
        ∫ k, cis (k (asTest (F h).window f)) ∂gffLaw (F h).window u := by
  have hdm := disc_markov (N79_1Dkf.cutAdmissible p) I hG.1
  set vr : List Lib.N79_1Cross.Disc → ℝ := fun l => if h : (block l : Set ℂ) ⊆ points I.window ∧ tsupport (f : ℂ → ℝ) ⊆ coreSet l then
    Classical.choose (hdm l h.1 f h.2) else 0 with hvr
  have h1 : ∀ᵐ h ∂I.gaussian p, ∀ l : List Lib.N79_1Cross.Disc, (block l : Set ℂ) ⊆ points I.window →
      tsupport (f : ℂ → ℝ) ⊆ coreSet l → ((I.gaussian p)[fun k => cis (k (asTest I.window f)) | outside I l]) h =
        cis (((I.gaussian p)[fun k => k (asTest I.window f) | outside I l]) h) * Complex.exp (-(vr l : ℂ) / 2) :=
    ae_all_iff.2 fun l => by
      by_cases hl : (block l : Set ℂ) ⊆ points I.window ∧ tsupport (f : ℂ → ℝ) ⊆ coreSet l
      · have e : vr l = Classical.choose (hdm l hl.1 f hl.2) := dif_pos hl
        filter_upwards [(Classical.choose_spec (hdm l hl.1 f hl.2)).1] with h hh _ _
        rw [e]; exact hh
      · exact Eventually.of_forall fun h a b => absurd ⟨a, b⟩ hl
  filter_upwards [h1, lim_cis hloc hG (asTest I.window f), hG.2.2.2.2] with h a b hgrow u hf hu hmean
  have hle : points (F h).window ⊆ points I.window := window_le hgrow
  obtain ⟨_, _, hc⟩ := hgrow
  refine tendsto_nhds_unique b ?_
  have hcis : Continuous cis := by
    unfold cis
    fun_prop
  have c1 : Tendsto (fun n => cis (((I.gaussian p)[fun k => k (asTest I.window f) | outside I (inside (F h) n)]) h -
      ∫ z, u z * f z)) atTop (𝓝 1) := by
    have := (hcis.tendsto 0).comp (tendsto_sub_nhds_zero_iff.2 hmean)
    rwa [show cis 0 = 1 by simp [cis]] at this
  have hvb : ∀ᶠ n in atTop, QuantumZipper.zeroGFFTestCov (points (win (block (inside (F h) n) : Set ℂ))) f f ≤ vr (inside (F h) n) ∧
      vr (inside (F h) n) ≤ QuantumZipper.zeroGFFTestCov (points (F h).window) f f := by
    refine (cover (F h) f.hasCompactSupport.isCompact hf).mono fun n hn => ?_
    have hbl : (block (inside (F h) n) : Set ℂ) ⊆ points I.window := (block_inside _ _).trans hle
    have hvl : vr (inside (F h) n) = Classical.choose (hdm _ hbl f hn) := dif_pos ⟨hbl, hn⟩
    obtain ⟨-, hlo, hhi⟩ := Classical.choose_spec (hdm _ hbl f hn)
    rw [hvl]
    exact ⟨hlo (win (block (inside (F h) n) : Set ℂ)) (interior_subset.trans hbl) interior_subset
        (hn.trans (interior_maximal (core_sub_block _) (isOpen_biUnion fun _ _ => Metric.isOpen_ball))),
      hhi (F h).window (block_inside _ _) hle hf⟩
  have c2 := (var_lim hc.2.1 hu f hf (fun n => vr (inside (F h) n)) hvb).mul c1
  rw [mul_one] at c2
  refine c2.congr' ?_
  filter_upwards [cover (F h) f.hasCompactSupport.isCompact hf] with n hn
  rw [a _ ((block_inside _ _).trans hle) hn, mul_assoc, ← cis_add, add_sub_cancel, mul_comm]

/-- `N79_1Cmn.HarmonicPart` without the hypothesis `DiscMarkov`. -/
def HarmonicMean (p : PairParameters) : Prop :=
  CutLocal p → ∀ (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut), Grown p I s F →
    ∃ u : Fld I.window → ℂ → ℝ,
      (∀ᵐ h ∂I.gaussian p, Harmonic (points (F h).window) (u h)) ∧
      (∀ f : Test (⊤ : Window), ∀ᵐ h ∂I.gaussian p, tsupport (f : ℂ → ℝ) ⊆ points (F h).window →
        Tendsto (fun n => ((I.gaussian p)[fun h' => h' (asTest I.window f) | outside I (inside (F h) n)]) h)
          atTop (𝓝 (∫ z, u h z * f z))) ∧
      ∀ R : Fld I.window → Prop, (∀ᵐ h ∂I.gaussian p, R h) →
        ∀ᵐ h ∂I.gaussian p, ∃ μ : Measure (Fld I.window), IsProbabilityMeasure μ ∧
          (∀ᵐ h' ∂μ, R h' ∧ F h' = F h) ∧
          μ.map (restrictField (F h).window) = gffLaw (F h).window (u h)

/-- **The harmonic part of the field off the grown cut.** -/
theorem harmonicPart : ∀ p, HarmonicMean p := by
  intro p hloc I s F hG
  have hP := prob hG
  have hsb : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
  have hT := all_le hloc hG
  obtain ⟨M, hM, hh⟩ := mean_dist hloc hG
  set u : Fld I.window → ℂ → ℝ := fun h => Classical.epsilon fun g =>
    Harmonic (points (F h).window) g ∧ Represents (M h) (points (F h).window) g with hudef
  have hu : ∀ᵐ h ∂I.gaussian p, Harmonic (points (F h).window) (u h) ∧ Represents (M h) (points (F h).window) (u h) :=
    hh.mono fun h hh => Classical.epsilon_spec hh
  have hle : ∀ᵐ h ∂I.gaussian p, (F h).window ≤ I.window := hG.2.2.2.2.mono fun h hh => window_le hh
  have hmarked : ∀ᵐ h ∂I.gaussian p, (F h).marked := hG.2.2.2.2.mono fun h ⟨_, _, hc⟩ => hc.2.1
  have hmean : ∀ f : Test (⊤ : Window), ∀ᵐ h ∂I.gaussian p, tsupport (f : ℂ → ℝ) ⊆ points (F h).window →
      Tendsto (fun n => ((I.gaussian p)[fun h' => h' (asTest I.window f) | outside I (inside (F h) n)]) h)
        atTop (𝓝 (∫ z, u h z * f z)) := fun f => by
    filter_upwards [hM (asTest I.window f), hu, hle] with h a b c hf
    have e : ⇑(asTest I.window f) = (f : ℂ → ℝ) := asTest_coe' f (hf.trans c)
    have h1 := b.2 (asTest I.window f) (by rw [e]; exact hf)
    rw [e] at h1
    rw [← h1]
    exact a
  refine ⟨u, hu.mono fun h hh => hh.1, hmean, fun R hR => ?_⟩
  have hchar := ae_all_iff.2 fun c : Index →₀ ℚ => char_lim hloc hG (comb c)
  have hker := ae_all_iff.2 fun c : Index →₀ ℚ => condExp_ae_eq_integral_condExpKernel hT
    (Integrable.of_bound (μ := I.gaussian p) (measurable_cis_apply (asTest I.window (comb c))).aestronglyMeasurable 1
      (Eventually.of_forall fun k => (norm_cis' _).le))
  filter_upwards [CondKernelAe.ae_ae_condExpKernel (m := all hloc hG) hR, kernel_const hT (sig_reads hloc hG), hu, hle,
    hmarked, hchar, hker, ae_all_iff.2 fun c : Index →₀ ℚ => hmean (comb c)] with h a b c d e hc hk hmn
  refine ⟨condExpKernel (I.gaussian p) (all hloc hG) h, inferInstance, a.and b, ?_⟩
  have hres := measurable_restrictField (U := I.window) d
  have h1 : IsProbabilityMeasure ((condExpKernel (I.gaussian p) (all hloc hG) h).map (restrictField (F h).window)) :=
    (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).2 inferInstance
  have h2 : IsProbabilityMeasure (gffLaw (F h).window (u h)) :=
    N25_2.isProbabilityMeasure_gffLaw (QLines.cut_window_admissible e) (loc_harmonic c.1)
  refine law_ext (F h).window _ _ fun q hfit => ?_
  have hsupp := tsupport_comb q hfit
  rw [integral_map hres.aemeasurable (measurable_cis_apply _).aestronglyMeasurable, ← hc q (u h) hsupp c.1 (hmn q hsupp),
    hk q]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  show cis (restrictField (F h).window k (asTest (F h).window (comb q))) = cis (k (asTest I.window (comb q)))
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply d, asTest_coe' (comb q) hsupp]

end Harmonic

section Mean

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.Lib.N79_1Cmn
open scoped Real Classical

variable {p : PairParameters}

/-- **`CutMean` from its five parts.** -/
theorem cutMean_of_parts (hU : HarmonicMean p) (hE : InnerEdge p) (hF : FieldEdge) (hR : RingZero) (hO : OuterEdge p)
    (hloc : CutLocal p) : CutMean p := by
  intro I s F hG f
  obtain ⟨u, hu, hlim, hcond⟩ := hU hloc I s F hG
  have hI := hG.1
  have hcI : Chart I.window (outChart I.outer) := chart_out hI
  have hmI : Harmonic (points I.window) (I.physicalMean p) := QLines.physicalMean_harmonic p hI
  have hsee : ∀ᵐ h ∂I.gaussian p, Sees h I.window (outChart I.outer) (I.physicalMean p) := hF _ _ _ hcI hmI
  filter_upwards [hu, hlim f, hcond _ (hsee.and (hE I s F hG)), hG.2.2.2.2] with h hh hl ⟨μ, hμ, hμR, hμm⟩ hgr hsupp
  set J := F h with hJdef
  have hJ : J.marked := by
    obtain ⟨_, _, hc⟩ := hgr
    exact hc.2.1
  have hout : J.outer = I.outer := by
    obtain ⟨_, _, hc⟩ := hgr
    exact hc.1
  have hle : J.window ≤ I.window := window_le hgr
  have hmJ : Harmonic (points J.window) (J.physicalMean p) := QLines.physicalMean_harmonic p hJ
  have hmIJ : Harmonic (points J.window) (I.physicalMean p) := fun z hz => hmI z (hle hz)
  have hcin := chart_in hJ
  have hcout := chart_out hJ
  -- the field of the conditional law at the two circles
  have hmeas : Measurable (restrictField J.window : Fld I.window → Fld J.window) :=
    IGBlueprint.Lib.N25_2.measurable_restrictField hle
  have h1 : ∀ᵐ k ∂μ, Sees (restrictField J.window k) J.window (N79_1Cmn.inChart J) (u h) := by
    have hq := hF _ _ _ hcin hh
    rw [← hμm] at hq
    exact ae_of_ae_map (p := fun k => Sees k J.window (N79_1Cmn.inChart J) (u h)) hmeas.aemeasurable hq
  have h2 : ∀ᵐ k ∂μ, Sees (restrictField J.window k) J.window (outChart J.outer) (u h) := by
    have hq := hF _ _ _ hcout hh
    rw [← hμm] at hq
    exact ae_of_ae_map (p := fun k => Sees k J.window (outChart J.outer) (u h)) hmeas.aemeasurable hq
  obtain ⟨k, hk1, hk2, ⟨hkI, hkJ⟩, hkF⟩ := (h1.and (h2.and hμR)).exists
  rw [hkF] at hkJ
  have e1 : EdgeZero J.window (N79_1Cmn.inChart J) fun z => u h z - J.physicalMean p z :=
    edge_of_sees hR hcin hh hmJ hk1 (sees_restrict hcin hle hkJ)
  have hkI' : Sees k J.window (outChart J.outer) (I.physicalMean p) := by
    rw [← hout] at hkI hcI
    exact sees_window hcout hcI hle hkI
  have e2 : EdgeZero J.window (outChart J.outer) fun z => u h z - I.physicalMean p z :=
    edge_of_sees hR hcout hh hmIJ hk2 (sees_restrict hcout hle hkI')
  have e3 : EdgeZero J.window (outChart J.outer) fun z => u h z - J.physicalMean p z := by
    intro ε hε
    obtain ⟨ρ, h3, h4⟩ := (e2.add (hO I J hI hJ hout hle)) ε hε
    exact ⟨ρ, h3, fun z hz hzρ => by simpa using h4 z hz hzρ⟩
  have h0 : ∀ z ∈ points J.window, u h z = J.physicalMean p z := fun z hz =>
    sub_eq_zero.1 (zero_of_edges hJ (fun z hz => (hh z hz).sub (hmJ z hz)) e1 e3 z hz)
  have h5 : ∫ z, u h z * f z = meanPair p J f := by
    unfold meanPair
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points J.window
    · simp only [h0 z hz]
    · have : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hsupp h)
      simp only [this, mul_zero]
  rw [← h5]
  exact hl hsupp

/-- **The mean of the grown cut.** -/
theorem cutMean (p : PairParameters) (hp : p.good) : QMarkov.CutMean p :=
  cutMean_of_parts (harmonicPart p) (N79_1CmnShi.innerEdge_of_stop N79_1CmnStp.stopStep N79_1Dkf.linesNested N79_1Dkf.refFollows p hp) N79_1Cmn.fieldEdge
    N79_1Cmn.ringZero (N79_1Cmn.outerEdge p) (N79_1Dkf.cutLocal p hp)

/-- **The Markov property at the grown cut**, without hypotheses. -/
theorem markov (p : PairParameters) (hp : p.good) : QRoot.Markov p :=
  markov_of (N79_1Dkf.cutAdmissible p) (N79_1Dkf.cutMeasurable p) (N79_1Dkf.cutLocal p hp) (cutMean p hp)

end Mean

end IGBlueprint.Lib.N79_1Dkm

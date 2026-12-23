import IGBlueprint.Lib.N79_1CmnDefs
import IGBlueprint.Lib.N79_1CmnHarDwn
import IGBlueprint.Lib.N79_1CmnHarKer
import IGBlueprint.Lib.N79_1CmnHarSig
import IGBlueprint.Lib.N79_1CmnHarZer
import InteractingSLE.Spec.Sobolev.CondMean

/-!
# `HarmonicPart` of 79.1

`mean_dist`: the conditional mean of the field given what is seen off all discs in the grown cut is a distribution, the
limit of the conditional means off finitely many discs, and harmonic in the window of the cut. `char_lim`: the characters
of the conditional law are those of the field of the window with this mean. `harmonicPart`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N79_1CmnHar

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QMarkov IGBlueprint.Lib.N79_1Field N37_4Fin

variable {p : PairParameters} {I : AnnularCut} {s : ℝ} {F : Fld I.window → AnnularCut}

/-- The sigma field of what is seen off all discs in the grown cut. -/
@[instance_reducible]
def all (hloc : CutLocal p) (hG : Grown p I s F) : MeasurableSpace (Fld I.window) := ⨅ n, sig hloc hG n

theorem all_le (hloc : CutLocal p) (hG : Grown p I s F) :
    all hloc hG ≤ (inferInstance : MeasurableSpace (Fld I.window)) := (iInf_le _ 0).trans (sig_le hloc hG 0)

theorem prob (hG : Grown p I s F) : IsProbabilityMeasure (I.gaussian p) := QLines.gaussian_prob p I hG.1

/-- The conditional expectations off the discs in the grown cut converge. -/
theorem lim_real (hloc : CutLocal p) (hG : Grown p I s F) {f : Fld I.window → ℝ} (hf : MemLp f 2 (I.gaussian p)) :
    ∀ᵐ h ∂I.gaussian p, Tendsto (fun n => ((I.gaussian p)[f | outside I (inside (F h) n)]) h) atTop
      (𝓝 (((I.gaussian p)[f | all hloc hG]) h)) := by
  have hP := prob hG
  have h1 := tendsto_down (sig_le hloc hG) (sig_anti hloc hG) hf
  have h2 : ∀ n, ∀ᵐ h ∂I.gaussian p, ((I.gaussian p)[f | sig hloc hG n]) h =
      ((I.gaussian p)[f | outside I (inside (F h) n)]) h := fun n =>
    condExp_glue (outside_le I) (cut_reads hloc hG n) (hf.integrable one_le_two)
  filter_upwards [h1, ae_all_iff.2 h2] with h a b
  exact a.congr b

/-- The same for the characters. -/
theorem lim_cis (hloc : CutLocal p) (hG : Grown p I s F) (φ : Test I.window) :
    ∀ᵐ h ∂I.gaussian p, Tendsto (fun n => ((I.gaussian p)[fun k => cis (k φ) | outside I (inside (F h) n)]) h) atTop
      (𝓝 (((I.gaussian p)[fun k => cis (k φ) | all hloc hG]) h)) := by
  have hP := prob hG
  set f : Fld I.window → ℂ := fun k => cis (k φ) with hf
  have hfm : Measurable f := measurable_cis_apply φ
  have hfi : Integrable f (I.gaussian p) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall fun k => (norm_cis' _).le)
  have hre : MemLp (fun k => Complex.reCLM (f k)) 2 (I.gaussian p) :=
    MemLp.of_bound (Complex.reCLM.continuous.measurable.comp hfm).aestronglyMeasurable 1
      (Eventually.of_forall fun k => (Complex.abs_re_le_norm _).trans (norm_cis' _).le)
  have him : MemLp (fun k => Complex.imCLM (f k)) 2 (I.gaussian p) :=
    MemLp.of_bound (Complex.imCLM.continuous.measurable.comp hfm).aestronglyMeasurable 1
      (Eventually.of_forall fun k => (Complex.abs_im_le_norm _).trans (norm_cis' _).le)
  have hc : ∀ (T : ℂ →L[ℝ] ℝ), ∀ᵐ h ∂I.gaussian p, (∀ l, T (((I.gaussian p)[f | outside I l]) h) =
      ((I.gaussian p)[fun k => T (f k) | outside I l]) h) ∧ T (((I.gaussian p)[f | all hloc hG]) h) =
      ((I.gaussian p)[fun k => T (f k) | all hloc hG]) h := fun T =>
    (ae_all_iff.2 fun l => T.comp_condExp_comm hfi (m := outside I l)).and (T.comp_condExp_comm hfi (m := all hloc hG))
  filter_upwards [lim_real hloc hG hre, lim_real hloc hG him, hc Complex.reCLM, hc Complex.imCLM] with h a b c d
  have a' : Tendsto (fun n => ((((I.gaussian p)[f | outside I (inside (F h) n)]) h).re : ℂ)) atTop
      (𝓝 ((((I.gaussian p)[f | all hloc hG]) h).re : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    rw [← c.2] at a
    exact a.congr fun n => (c.1 _).symm
  have b' : Tendsto (fun n => ((((I.gaussian p)[f | outside I (inside (F h) n)]) h).im : ℂ)) atTop
      (𝓝 ((((I.gaussian p)[f | all hloc hG]) h).im : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    rw [← d.2] at b
    exact b.congr fun n => (d.1 _).symm
  have e := a'.add (b'.mul_const Complex.I)
  simp only [Complex.re_add_im] at e
  exact e

/-- **The conditional mean as a distribution**, harmonic in the window of the grown cut. -/
theorem mean_dist (hloc : CutLocal p) (hG : Grown p I s F) : ∃ M : Fld I.window → Fld I.window,
    (∀ φ : Test I.window, ∀ᵐ h ∂I.gaussian p,
      Tendsto (fun n => ((I.gaussian p)[fun k => k φ | outside I (inside (F h) n)]) h) atTop (𝓝 (M h φ))) ∧
    ∀ᵐ h ∂I.gaussian p, HarmonicDist (M h) (points (F h).window) := by
  have hP := prob hG
  have hU := QLines.cut_window_admissible hG.1
  have hm := QLines.physicalMean_harmonic p hG.1
  have hL : ∀ φ : Test I.window, MemLp (fun h : Fld I.window => h φ) 2 (I.gaussian p) := memLp_apply hU hm
  obtain ⟨M, -, hM, -⟩ := InteractingSLE.Sobolev.exists_condMean_version (P := I.gaussian p) (h := id) measurable_id
    (all_le hloc hG) (fun φ => (hL φ).integrable one_le_two) (ε := 1 / 2) (by norm_num) (by norm_num) (sr1 hU hm)
  have hlim : ∀ φ : Test I.window, ∀ᵐ h ∂I.gaussian p,
      Tendsto (fun n => ((I.gaussian p)[fun k => k φ | outside I (inside (F h) n)]) h) atTop (𝓝 (M h φ)) := fun φ => by
    filter_upwards [lim_real hloc hG (hL φ), hM φ] with h a b
    rw [b]
    exact a
  refine ⟨M, hlim, ?_⟩
  have h1 : ∀ q, ∀ᵐ h ∂I.gaussian p, ∀ l, tsupport (lgen I.window q : ℂ → ℝ) ⊆ (block l : Set ℂ) →
      ((I.gaussian p)[fun k => k (lapT I.window (lgen I.window q)) | outside I l]) h = 0 := fun q =>
    ae_all_iff.2 fun l => by
      by_cases hl : tsupport (lgen I.window q : ℂ → ℝ) ⊆ (block l : Set ℂ)
      · filter_upwards [condExp_lap hU hm (lgen I.window q) hl] with h hh _
        exact hh
      · exact Eventually.of_forall fun h hh => absurd hh hl
  have hle : ∀ᵐ h ∂I.gaussian p, (F h).window ≤ I.window := hG.2.2.2.2.mono fun h hh => window_le hh
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun q => hlim (lapT I.window (lgen I.window q)), hle] with h a b c
  refine harmonic_of_gen c (M h) fun q hq => tendsto_nhds_unique (b q) (tendsto_const_nhds.congr' ?_)
  filter_upwards [cover (F h) (lgen I.window q).hasCompactSupport.isCompact hq] with n hn
  exact (a q _ (hn.trans (core_sub_block _))).symm

/-- The characters of the discs in `J` converge to those of the field of `J` with a harmonic mean. -/
theorem disc_lim {J : AnnularCut} (hJ : J.marked) {u : ℂ → ℝ} (hu : Harmonic (points J.window) u)
    {f : Test (⊤ : Window)} (hf : tsupport (f : ℂ → ℝ) ⊆ points J.window) :
    Tendsto (fun n => discChar (inside J n) f * cis (∫ z, u z * f z)) atTop
      (𝓝 (∫ k, cis (k (asTest J.window f)) ∂gffLaw J.window u)) := by
  refine IGBlueprint.Lib.N79_1Disc.tendsto_integral_cis_exhaustion
    (fun n => win (block (inside J n) : Set ℂ)) (fun a b h => ?_) (fun n => ?_) (fun C hC hCJ => ?_)
    (QLines.cut_window_admissible hJ) (fun n => ?_) (loc_harmonic hu) f.contDiff f.hasCompactSupport hf
  · exact interior_mono (iUnion₂_subset fun d hd => disc_sub_block ((inside_sublist J h).subset hd))
  · exact interior_subset.trans (block_inside J n)
  · exact (cover J hC hCJ).mono fun n hn => hn.trans
      (interior_maximal (core_sub_block _) (isOpen_biUnion fun _ _ => Metric.isOpen_ball))
  · exact LQGMetric.zbAdmissible_of_isBounded
      ((block (inside J n)).isCompact.isBounded.subset interior_subset)

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The characters of the conditional law.** -/
theorem char_lim (hloc : CutLocal p) (hdm : DiscMarkov p) (hG : Grown p I s F) (f : Test (⊤ : Window)) :
    ∀ᵐ h ∂I.gaussian p, ∀ u : ℂ → ℝ, tsupport (f : ℂ → ℝ) ⊆ points (F h).window → Harmonic (points (F h).window) u →
      Tendsto (fun n => ((I.gaussian p)[fun k => k (asTest I.window f) | outside I (inside (F h) n)]) h) atTop
        (𝓝 (∫ z, u z * f z)) →
      ((I.gaussian p)[fun k => cis (k (asTest I.window f)) | all hloc hG]) h =
        ∫ k, cis (k (asTest (F h).window f)) ∂gffLaw (F h).window u := by
  have h1 : ∀ᵐ h ∂I.gaussian p, ∀ l : List Lib.N79_1Cross.Disc, (block l : Set ℂ) ⊆ points I.window →
      tsupport (f : ℂ → ℝ) ⊆ coreSet l → ((I.gaussian p)[fun k => cis (k (asTest I.window f)) | outside I l]) h =
        cis (((I.gaussian p)[fun k => k (asTest I.window f) | outside I l]) h) * discChar l f :=
    ae_all_iff.2 fun l => by
      by_cases hl : (block l : Set ℂ) ⊆ points I.window ∧ tsupport (f : ℂ → ℝ) ⊆ coreSet l
      · filter_upwards [hdm I hG.1 l hl.1 f hl.2] with h hh _ _
        exact hh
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
  have c2 := (disc_lim hc.2.1 hu hf).mul c1
  rw [mul_one] at c2
  refine c2.congr' ?_
  filter_upwards [cover (F h) f.hasCompactSupport.isCompact hf] with n hn
  rw [a _ ((block_inside _ _).trans hle) hn, mul_assoc, ← cis_add, add_sub_cancel, mul_comm]

/-- **The harmonic part of the field off the grown cut.** -/
theorem harmonicPart : ∀ p, N79_1Cmn.HarmonicPart p := by
  intro p hloc hdm I s F hG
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
  have hchar := ae_all_iff.2 fun c : Index →₀ ℚ => char_lim hloc hdm hG (comb c)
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

end IGBlueprint.Lib.N79_1CmnHar

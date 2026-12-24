import IGBlueprint.S76Welding
import IGBlueprint.Lib.N76_4Totals
import IGBlueprint.Lib.N76_5Facts

/-! `PrefixContinuity`, the fact (a) of Lemma 76.5: the law of the prefix of the bridge is
continuous in total variation in the end point. The densities convolve at every point
(`Wedge.chapman`), so the prefix density has integral one for every positive end point; it is
continuous in the end point for each sample, and Scheffé's argument gives the limit. The only
input not proved here is that the disk height law is σ-finite, a clause of 76.3. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765
open IGBlueprint.Lib.N76_4Poisson

theorem prefixContinuity_of_sigmaFinite
    (hσ : ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) →
      ∀ N, diskHeightLaw γ W N → SigmaFinite N) :
    PrefixContinuity := by
  intro γ W T s hγ hW hT hs P q hP hq b₀ hb1 hb2
  obtain ⟨N, hN, hc⟩ := poisson_of_wedge γ W P hP
  have hw : Wedge γ P N q := ⟨hP.1, hσ γ W hγ hW N hN, hc, hq⟩
  haveI := hw.prob
  have hs0 : 0 < s := hs.1
  have hTs : 0 < T - s := sub_pos.2 hs.2
  set A : BeadSequence → ℝ × ℝ := fun D => beadTotals γ D (Ioo 0 s) with hA
  have hAm : Measurable A := measurable_beadTotals γ measurableSet_Ioo
  have hlaw : P.map A = volume.withDensity (fun a => ENNReal.ofReal (q s a)) := (hq.2.1 s hs0).2
  have hpos : ∀ᶠ b in 𝓝 b₀, 0 < q T b := by
    have h : {b : ℝ × ℝ | 0 < b.1 ∧ 0 < b.2} ∈ 𝓝 b₀ :=
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hb1, hb2⟩
    filter_upwards [h] with b hb using hq.2.2.2 T b.1 b.2 hT hb.1 hb.2
  set f : ℝ × ℝ → BeadSequence → ℝ := fun b D => prefixDensity γ q T s b D with hf
  have hfm : ∀ b, Measurable (f b) := fun b =>
    ((hw.continuous hTs).measurable.comp (measurable_const.sub hAm)).div_const _
  have hf0 : ∀ b, 0 < q T b → ∀ D, 0 ≤ f b D := fun b hb D =>
    div_nonneg (hw.nonneg hTs _) hb.le
  have hone : ∀ b, 0 < q T b → ∫⁻ D, ENNReal.ofReal (f b D) ∂P = 1 := by
    intro b hb
    have hg : Measurable fun a => ENNReal.ofReal (q (T-s) (b - a) / q T b) :=
      (((hw.continuous hTs).measurable.comp (measurable_const.sub measurable_id)).div_const
        _).ennreal_ofReal
    have h1 : ∫⁻ D, ENNReal.ofReal (f b D) ∂P =
        ∫⁻ a, ENNReal.ofReal (q (T-s) (b - a) / q T b) ∂(P.map A) := by
      rw [lintegral_map hg hAm]
      rfl
    have h2 : (fun a => ENNReal.ofReal (q s a) * ENNReal.ofReal (q (T-s) (b - a) / q T b)) =
        fun a => ENNReal.ofReal (q s a * q (T-s) (b - a) / q T b) := by
      funext a
      rw [← ENNReal.ofReal_mul (hw.nonneg hs0 _), mul_div_assoc]
    rw [h1, hlaw, lintegral_withDensity_eq_lintegral_mul _ (hw.measurable_ofReal hs0) hg]
    simp only [Pi.mul_apply]
    rw [h2, ← ofReal_integral_eq_lintegral_ofReal ((hw.integrable_conv hs0 hTs b).div_const _)
        (ae_of_all _ fun a => div_nonneg (mul_nonneg (hw.nonneg hs0 _) (hw.nonneg hTs _)) hb.le),
      integral_div, ← hw.chapman hs0 hTs, show s + (T-s) = T by ring, div_self hb.ne',
      ENNReal.ofReal_one]
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos] with b hb
    constructor
    rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hone b hb
  have hT0 : 0 < q T b₀ := hq.2.2.2 T _ _ hT hb1 hb2
  have hint : ∀ b, 0 < q T b → Integrable (f b) P := by
    intro b hb
    refine ⟨(hfm b).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hf0 b hb)), hone b hb]
    exact ENNReal.one_lt_top
  have hI : ∀ b, 0 < q T b → ∫ D, f b D ∂P = 1 := by
    intro b hb
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hf0 b hb))
      (hfm b).aestronglyMeasurable, hone b hb, ENNReal.toReal_one]
  have hcont : ∀ D, Tendsto (fun b => f b D) (𝓝 b₀) (𝓝 (f b₀ D)) := by
    intro D
    have h1 : Continuous fun b : ℝ × ℝ => q (T-s) (b - A D) :=
      (hw.continuous hTs).comp (continuous_id.sub continuous_const)
    exact (h1.tendsto b₀).div ((hw.continuous hT).tendsto b₀) hT0.ne'
  have hmin : Tendsto (fun b => ∫ D, min (f b D) (f b₀ D) ∂P) (𝓝 b₀)
      (𝓝 (∫ D, f b₀ D ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (f b₀) ?_ ?_ (hint b₀ hT0) ?_
    · exact Eventually.of_forall fun b => ((hfm b).min (hfm b₀)).aestronglyMeasurable
    · filter_upwards [hpos] with b hb
      refine ae_of_all _ fun D => ?_
      rw [Real.norm_of_nonneg (le_min (hf0 b hb D) (hf0 b₀ hT0 D))]
      exact min_le_right _ _
    · refine ae_of_all _ fun D => ?_
      simpa using (hcont D).min (tendsto_const_nhds (x := f b₀ D))
  have habs : ∀ᶠ b in 𝓝 b₀, ∫⁻ D, ENNReal.ofReal |f b D - f b₀ D| ∂P =
      ENNReal.ofReal (2 - 2 * ∫ D, min (f b D) (f b₀ D) ∂P) := by
    filter_upwards [hpos] with b hb
    have hm : Integrable (fun D => min (f b D) (f b₀ D)) P := (hint b hb).inf (hint b₀ hT0)
    have hsub : Integrable (fun D => f b D - f b₀ D) P := (hint b hb).sub (hint b₀ hT0)
    have hsum : Integrable (fun D => f b D + f b₀ D) P := (hint b hb).add (hint b₀ hT0)
    rw [← ofReal_integral_eq_lintegral_ofReal hsub.abs (ae_of_all _ fun _ => abs_nonneg _)]
    congr 1
    have key : ∀ D, |f b D - f b₀ D| = f b D + f b₀ D - 2 * min (f b D) (f b₀ D) := by
      intro D
      rcases le_total (f b D) (f b₀ D) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
        ring
    simp only [key]
    rw [integral_sub hsum (hm.const_mul 2), integral_add (hint b hb) (hint b₀ hT0),
      integral_const_mul, hI b hb, hI b₀ hT0]
    ring
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp ((hmin.const_mul 2).const_sub 2)
  rw [hI b₀ hT0] at hlim
  norm_num at hlim
  exact hlim.congr' (habs.mono fun b hb => hb.symm)

/-- With 76.3, whose readings contain the σ-finiteness, and a cone sample to apply it to. -/
theorem prefixContinuity_of_cone (h763 : type_of% @IGBlueprint.n76_3)
    (hcone : ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) →
      ∃ P0 : Measure (C(ℝ, ℝ) × PlaneField), thinCone γ W P0) :
    PrefixContinuity :=
  prefixContinuity_of_sigmaFinite fun γ W hγ hW N hN => by
    obtain ⟨P0, hP0⟩ := hcone γ W hγ hW
    exact ((h763 γ W hγ hW P0 hP0).1.2.2.2 N hN).1

end IGBlueprint.N765

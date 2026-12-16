import IGBlueprint.Lib.N20_2ColD

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

/-! # Lemma force: the deterministic statement for a radial path

`force_det`: let `r` be a radial path whose maps are disk generated at all times, with continuous
driver and force point `V₀ = w + π + ∫ cot(X/2)`, gap `X = V₀ - W` in `[0, 2π]` starting
inside, and the collar clock bound `c ≤ sin(X_t/2) e^{E A_t}` (`A' = 1/(2 sin²(X/2))`) as long
as the gap stays inside (`GapData`). Then there is a neighbourhood `N` of `cis (w + π)` that the
tip never meets if the gap stays inside forever, and that is disjoint from the closure of the
domain, hence from the tip, from the first time the gap closes. -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib

/-- The force point angle in real time. -/
def fp (r : Radial) (u : ℝ) : ℝ := r.V 0 u.toNNReal

/-- The clock of a gap path. -/
def atr (G : Angle) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, 1 / (2 * Real.sin (G u.toNNReal / 2) ^ 2)

/-- The deterministic data of lemma force. -/
structure GapData (r : Radial) (w E : ℝ) : Prop where
  hW : Continuous r.W
  hV : Continuous (r.V 0)
  hVe : ∀ t, r.V 0 t = w + π + cotInt r.oneGap t
  hGI : ∀ t, r.oneGap t ∈ Icc 0 (2 * π)
  hG0 : r.oneGap 0 ∈ Ioo 0 (2 * π)
  hcol : ∃ c > 0, ∀ t : ℝ≥0, (∀ u ≤ t, r.oneGap u ∈ Ioo 0 (2 * π)) →
    c ≤ Real.sin (r.oneGap t / 2) * Real.exp (E * atr r.oneGap t)

theorem hasDerivWithinAt_integral_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) {u : ℝ} (hu : u ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∫ x in (0 : ℝ)..s, f x) (f u) (Icc 0 T) u := by
  set g : ℝ → ℝ := fun x => f (projIcc 0 T hT x) with hgdef
  have hgc : Continuous g :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (projIcc 0 T hT x).2)
  have hd := intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 u)
    (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hgu : g u = f u := by simp [hgdef, projIcc_of_mem hT hu]
  rw [hgu] at hd
  refine hd.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) hu
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le hs.1] at hx
  simp [hgdef, projIcc_of_mem hT ⟨hx.1, hx.2.trans hs.2⟩]

theorem sin_half_pos' {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) : 0 < Real.sin (y / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])

namespace GapData

variable {r : Radial} {w E : ℝ} (hD : GapData r w E)
include hD

theorem continuous_oneGap : Continuous r.oneGap := hD.hV.sub hD.hW

theorem fp_zero : fp r 0 = w + π := by
  simp only [fp, Real.toNNReal_zero, hD.hVe]
  simp [cotInt]

theorem sg_eq (u : ℝ) : sg r.W (fp r) u = Real.sin (r.oneGap u.toNNReal / 2) := rfl

/-- The gap stays inside on the window `[0, T]`. -/
def Inside (T : ℝ) : Prop := ∀ u ∈ Icc 0 T, r.oneGap u.toNNReal ∈ Ioo 0 (2 * π)

omit hD in
theorem continuousOn_cot {T : ℝ} (hc : Continuous r.oneGap)
    (hin : ∀ u ∈ Icc 0 T, r.oneGap u.toNNReal ∈ Ioo 0 (2 * π)) :
    ContinuousOn (fun s : ℝ => Real.cot (r.oneGap s.toNNReal / 2)) (Icc 0 T) := by
  have h1 : Continuous fun s : ℝ => r.oneGap s.toNNReal / 2 :=
    (hc.comp continuous_real_toNNReal).div_const 2
  have e : (fun s : ℝ => Real.cot (r.oneGap s.toNNReal / 2)) =
      fun s => Real.cos (r.oneGap s.toNNReal / 2) / Real.sin (r.oneGap s.toNNReal / 2) := by
    funext s; exact Real.cot_eq_cos_div_sin _
  rw [e]
  exact (Real.continuous_cos.comp h1).continuousOn.div (Real.continuous_sin.comp h1).continuousOn
    fun s hs => (sin_half_pos' (hin s hs)).ne'

omit hD in
theorem continuousOn_clk {T : ℝ} (hc : Continuous r.oneGap)
    (hin : ∀ u ∈ Icc 0 T, r.oneGap u.toNNReal ∈ Ioo 0 (2 * π)) :
    ContinuousOn (fun s : ℝ => 1 / (2 * Real.sin (r.oneGap s.toNNReal / 2) ^ 2)) (Icc 0 T) := by
  have h1 : Continuous fun s : ℝ => r.oneGap s.toNNReal / 2 :=
    (hc.comp continuous_real_toNNReal).div_const 2
  exact continuousOn_const.div ((continuous_const.mul ((Real.continuous_sin.comp h1).pow 2)).continuousOn)
    fun s hs => by have := sin_half_pos' (hin s hs); positivity

/-- **The window hypotheses.** -/
theorem colHyp {T : ℝ} (hT : 0 ≤ T)
    (hin : ∀ u ∈ Icc 0 T, r.oneGap u.toNNReal ∈ Ioo 0 (2 * π)) : ColHyp r.W (fp r) T := by
  refine ⟨hT, (hD.hW.comp continuous_real_toNNReal).continuousOn, fun u hu => ?_,
    fun u hu => sin_half_pos' (hin u hu)⟩
  have hd := hasDerivWithinAt_integral_Icc hT (continuousOn_cot hD.continuous_oneGap hin) hu
  have hd2 := hd.const_add (w + π)
  have hval : -Real.cot ((r.W u.toNNReal - fp r u) / 2) = Real.cot (r.oneGap u.toNNReal / 2) := by
    have e : (r.W u.toNNReal - fp r u) / 2 = -(r.oneGap u.toNNReal / 2) := by
      simp only [fp, Radial.oneGap]; ring
    rw [e, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg,
      div_neg, neg_neg]
  rw [hval]
  refine hd2.congr_of_mem (fun s hs => ?_) hu
  simp only [fp, hD.hVe, cotInt, Real.coe_toNNReal s hs.1]

theorem hasDerivWithinAt_atr {T : ℝ} (hT : 0 ≤ T)
    (hin : ∀ u ∈ Icc 0 T, r.oneGap u.toNNReal ∈ Ioo 0 (2 * π)) {u : ℝ} (hu : u ∈ Icc 0 T) :
    HasDerivWithinAt (atr r.oneGap) (1 / (2 * sg r.W (fp r) u ^ 2)) (Icc 0 T) u :=
  hasDerivWithinAt_integral_Icc hT (continuousOn_clk hD.continuous_oneGap hin) hu

omit hD in
theorem atr_zero (G : Angle) : atr G 0 = 0 := intervalIntegral.integral_same

/-- The clock bound on a window. -/
theorem clock {c : ℝ}
    (hc : ∀ t : ℝ≥0, (∀ u ≤ t, r.oneGap u ∈ Ioo 0 (2 * π)) →
      c ≤ Real.sin (r.oneGap t / 2) * Real.exp (E * atr r.oneGap t))
    {u : ℝ} (hu : 0 ≤ u) (hin : ∀ u' : ℝ≥0, u' ≤ u.toNNReal → r.oneGap u' ∈ Ioo 0 (2 * π)) :
    c ≤ sg r.W (fp r) u * Real.exp (E * atr r.oneGap u) := by
  have := hc u.toNNReal hin
  rwa [Real.coe_toNNReal u hu] at this

/-- **Lemma force, deterministic form.** -/
theorem force_det (hg : ∀ t, diskGenerated r.W t) (hE0 : 0 < E) (hE1 : E < 1) :
    ∃ N ∈ 𝓝 (cis (w + π)),
      ((∀ t, r.oneGap t ∈ Ioo 0 (2 * π)) → Disjoint N (range r.tip)) ∧
      ((∃ t, r.oneGap t ∉ Ioo 0 (2 * π)) →
        ∃ τ, Disjoint N (closure (r.dom τ)) ∧ ∀ t ≥ τ, r.tip t ∉ N) := by
  obtain ⟨c, hc0, hc⟩ := hD.hcol
  have hk : 0 < (1 - E) / 8 * c := by have : 0 < 1 - E := by linarith
                                      positivity
  refine ⟨ball (cis (w + π)) ((1 - E) / 8 * c), ball_mem_nhds _ hk, ?_, ?_⟩
  · intro hall
    rw [Set.disjoint_right]
    rintro _ ⟨t, rfl⟩ hmem
    have hin : ∀ u ∈ Icc 0 (t : ℝ), r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) := fun u _ => hall _
    have hC := hD.colHyp t.coe_nonneg hin
    have hnot := radialTip_not_mem hC (hg t) hE0 hE1 (atr_zero _)
      (fun u hu => hD.hasDerivWithinAt_atr t.coe_nonneg hin hu)
      (fun u hu => hD.clock hc hu.1 fun u' _ => hall u')
    rw [hD.fp_zero] at hnot
    refine hnot (ball_subset_ball ?_ hmem)
    have : 0 ≤ 1 - E := by linarith
    nlinarith
  · rintro ⟨t₀, ht₀⟩
    set S : Set ℝ≥0 := {t | r.oneGap t ∉ Ioo 0 (2 * π)} with hS
    have hSc : IsClosed S := isOpen_Ioo.preimage hD.continuous_oneGap |>.isClosed_compl
    have hmem := hSc.csInf_mem ⟨t₀, ht₀⟩ (OrderBot.bddBelow S)
    set τ := sInf S with hτdef
    have hlow : ∀ u < τ, r.oneGap u ∈ Ioo 0 (2 * π) := by
      intro u hu
      by_contra h
      exact absurd (csInf_le (OrderBot.bddBelow S) h) (not_le.2 hu)
    have hτ0 : 0 < (τ : ℝ) := by
      rcases eq_or_lt_of_le τ.coe_nonneg with h | h
      · have : τ = 0 := by exact_mod_cast h.symm
        rw [this] at hmem
        exact absurd hD.hG0 hmem
      · exact h
    have hin : ∀ s ∈ Ico 0 (τ : ℝ), ∀ u ∈ Icc 0 s, r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) := by
      intro s hs u hu
      apply hlow
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1]
      exact lt_of_le_of_lt hu.2 hs.2
    have hsτ : sg r.W (fp r) τ = 0 := by
      rw [hD.sg_eq, Real.toNNReal_coe]
      have hI := hD.hGI τ
      have hn : r.oneGap τ ∉ Ioo 0 (2 * π) := hmem
      rcases eq_or_lt_of_le hI.1 with h | h
      · rw [← h, zero_div, Real.sin_zero]
      · rcases eq_or_lt_of_le hI.2 with h' | h'
        · rw [h', show 2 * π / 2 = π by ring, Real.sin_pi]
        · exact absurd ⟨h, h'⟩ hn
    have hsc : Continuous (sg r.W (fp r)) := by
      have : sg r.W (fp r) = fun u => Real.sin (r.oneGap u.toNNReal / 2) := rfl
      rw [this]
      exact Real.continuous_sin.comp
        ((hD.continuous_oneGap.comp continuous_real_toNNReal).div_const 2)
    have hdis := disjoint_closure hτ0 (fun s hs => hD.colHyp hs.1 (hin s hs)) hE0 hE1
      (atr_zero _) (fun s hs u hu => hD.hasDerivWithinAt_atr hs.1 (hin s hs) hu)
      (fun u hu => hD.clock hc hu.1 fun u' hu' => hlow u' (lt_of_le_of_lt hu' (by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1]; exact hu.2)))
      ((hD.hV.comp continuous_real_toNNReal).continuousAt) hsc.continuousAt hsτ
    rw [hD.fp_zero] at hdis
    refine ⟨τ, hdis, fun t ht hmt => ?_⟩
    have h1 := radialTip_mem_closure (hg t)
    have h2 := closure_mono (radialDomain_anti (W := r.W) ht) h1
    exact Set.disjoint_left.1 hdis hmt h2

end GapData

end IGBlueprint.Lib.N20_2

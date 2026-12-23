import IGBlueprint.Lib.N20_1RestartEvent

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

/-! # Node 56.7: the tip misses the force point at every time

Above the critical weight, a path started at gap `π` keeps a positive distance from its force
point at all times (`miss_det`, from the collar bounds of node 20.2). Hence for some radius the
measurable event `markAvoid` has a positive probability, uniformly in the starting angle. -/

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib N20_2 N20_1 N20_1Z

theorem miss_det {r : Radial} {w E : ℝ} (hD : GapData r w E) (hg : ∀ t, diskGenerated r.W t)
    (hE0 : 0 < E) (hE1 : E < 1) : ∃ ε > 0, ∀ t, r.tip t ∉ ball (cis (w + π)) ε := by
  obtain ⟨c, hc0, hc⟩ := hD.hcol
  have h1E : 0 < 1 - E := by linarith
  have hk : 0 < (1 - E) / 8 * c := by positivity
  have hearly : ∀ t : ℝ≥0, (∀ u ≤ t, r.oneGap u ∈ Ioo 0 (2 * π)) →
      r.tip t ∉ ball (cis (w + π)) ((1 - E) / 8 * c) := by
    intro t hall hmem
    have hin : ∀ u ∈ Icc 0 (t : ℝ), r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) :=
      fun u hu => hall _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
    have hnot := radialTip_not_mem (hD.colHyp t.coe_nonneg hin) (hg t) hE0 hE1
      (GapData.atr_zero _) (fun u hu => hD.hasDerivWithinAt_atr t.coe_nonneg hin hu)
      (fun u hu => hD.clock hc hu.1 fun u' hu' =>
        hall u' (hu'.trans (Real.toNNReal_le_iff_le_coe.2 hu.2)))
    rw [hD.fp_zero] at hnot
    exact hnot (ball_subset_ball (by nlinarith) hmem)
  by_cases hall : ∀ t, r.oneGap t ∈ Ioo 0 (2 * π)
  · exact ⟨_, hk, fun t => hearly t fun u _ => hall u⟩
  · push Not at hall
    obtain ⟨t₀, ht₀⟩ := hall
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
      (GapData.atr_zero _) (fun s hs u hu => hD.hasDerivWithinAt_atr hs.1 (hin s hs) hu)
      (fun u hu => hD.clock hc hu.1 fun u' hu' => hlow u' (lt_of_le_of_lt hu' (by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1]; exact hu.2)))
      ((hD.hV.comp continuous_real_toNNReal).continuousAt) hsc.continuousAt hsτ
    rw [hD.fp_zero] at hdis
    refine ⟨_, hk, fun t hmt => ?_⟩
    rcases lt_or_ge t τ with ht | ht
    · exact hearly t (fun u hu => hlow u (hu.trans_lt ht)) hmt
    · exact Set.disjoint_left.1 hdis hmt
        (closure_mono (radialDomain_anti (W := r.W) ht) (radialTip_mem_closure (hg t)))

/-- The tip keeps the distance `ε` from the point `z` at all (rational) times. -/
def missAt (z : ℂ) (ε : ℝ) : Set Radial :=
  {r | ∀ x : ℚ, ε ≤ ‖N20_1T.tipM (x : ℝ).toNNReal r.W - z‖}

/-- The tip keeps the distance `ε` from the first position of the force point. -/
def markAvoid (ε : ℝ) : Set Radial := {r | r ∈ missAt (cis (r.V 0 0)) ε}

theorem measurableSet_missAt {z : Radial → ℂ} (hz : Measurable z) (ε : ℝ) :
    MeasurableSet {r | r ∈ missAt (z r) ε} := by
  have h : {r | r ∈ missAt (z r) ε} = ⋂ x : ℚ,
      {r : Radial | ε ≤ ‖N20_1T.tipM (x : ℝ).toNNReal r.W - z r‖} := by
    ext r; simp [missAt]
  rw [h]
  exact MeasurableSet.iInter fun x => measurableSet_le measurable_const
    ((((N20_1T.measurable_tipM _).comp N20_1T.measurable_W).sub hz).norm)

theorem measurableSet_markAvoid (ε : ℝ) : MeasurableSet (markAvoid ε) :=
  measurableSet_missAt ((show Continuous cis by unfold cis; fun_prop).measurable.comp
    ((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp N20_1Z.measurable_V))) ε

theorem continuous_tip {r : Radial} (hv : r.valid) (hl : r.life = ⊤) : Continuous r.tip := by
  have h := hv.1
  rw [hl] at h
  have hu : {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ := by ext t; simp
  rwa [hu, continuousOn_univ] at h

theorem missAt_iff {z : ℂ} {ε : ℝ} {r : Radial} (hc : Continuous r.W) (hv : r.valid)
    (hl : r.life = ⊤) : r ∈ missAt z ε ↔ ∀ t, ε ≤ ‖r.tip t - z‖ := by
  have hgen : ∀ t, diskGenerated r.W t := fun t => hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top)
  constructor
  · intro h t
    have hcl : IsClosed {x : ℝ | ε ≤ ‖r.tip x.toNNReal - z‖} :=
      isClosed_le continuous_const
        ((((continuous_tip hv hl).comp continuous_real_toNNReal).sub continuous_const).norm)
    have hall : ∀ x : ℝ, x ∈ {x : ℝ | ε ≤ ‖r.tip x.toNNReal - z‖} := by
      intro x
      refine closure_minimal ?_ hcl (Rat.denseRange_cast (𝕜 := ℝ) x)
      rintro _ ⟨y, rfl⟩
      have := h y
      rwa [N20_1T.tipM_eq hc (hgen _)] at this
    simpa using hall t
  · intro h x
    rw [N20_1T.tipM_eq hc (hgen _)]
    exact h _

theorem missAt_rotate {r s : Radial} {w ε : ℝ}
    (hrl : r.life = ⊤) (hrv : r.valid) (hrc : Continuous r.W)
    (hsl : s.life = ⊤) (hsv : s.valid) (hsc : Continuous s.W)
    (hw : s.W = fun t => w + r.W t) (hr : r ∈ missAt (cis π) ε) :
    s ∈ missAt (cis (w + π)) ε := by
  refine (missAt_iff hsc hsv hsl).2 fun t => ?_
  have ht := (missAt_iff hrc hrv hrl).1 hr t
  have hgenR := hrv.2 t (by rw [hrl]; exact ENNReal.coe_lt_top)
  have hgenS := hsv.2 t (by rw [hsl]; exact ENNReal.coe_lt_top)
  change ε ≤ ‖radialTip s.W t - cis (w + π)‖
  rw [hw] at hgenS ⊢
  rw [radialTip_rotate hrc hgenR w hgenS, ← cis_mul_cis, ← mul_sub, norm_mul, norm_cis, one_mul]
  exact ht

/-- **The force point is missed at all times with a uniform positive probability.** -/
theorem exists_markAvoid {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hr : crit q < ρ) :
    ∃ ε > 0, ∃ p : ℝ≥0∞, 0 < p ∧ ∀ w : ℝ, p ≤ OneRadial q ρ μ w π (markAvoid ε) := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have : IsProbabilityMeasure (OneRadial q ρ μ 0 π) := N20_1G.prob hρ hx
  have hae : ∀ᵐ r ∂OneRadial q ρ μ 0 π, r ∈ ⋃ n : ℕ, missAt (cis π) (1 / ((n : ℝ) + 1)) := by
    filter_upwards [N20_1G.good hq (μ := μ) (w := 0) hρ hx,
      ae_gapData (μ := μ) (w := 0) hq hρ hr] with r hg hD
    have hgen : ∀ t, diskGenerated r.W t := fun t =>
      hg.2.1.2 t (by rw [hg.1]; exact ENNReal.coe_lt_top)
    obtain ⟨ε, hε, h⟩ := miss_det hD.1 hgen (Ef_pos q ρ) (Ef_lt_one hr)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨n, (missAt_iff hg.2.2.1 hg.2.1 hg.1).2 fun t => hn.le.trans ?_⟩
    simpa [mem_ball, dist_eq_norm, not_lt] using h t
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < OneRadial q ρ μ 0 π (missAt (cis π) (1 / ((n : ℝ) + 1))) := by
    by_contra! h
    have h0 : OneRadial q ρ μ 0 π (⋃ n : ℕ, missAt (cis π) (1 / ((n : ℝ) + 1))) = 0 :=
      measure_iUnion_null_iff.2 fun n => le_antisymm (h n) bot_le
    have h1 := prob_compl_eq_zero_iff₀ (μ := OneRadial q ρ μ 0 π)
      (s := ⋃ n : ℕ, missAt (cis π) (1 / ((n : ℝ) + 1)))
      (MeasurableSet.iUnion fun n =>
        measurableSet_missAt measurable_const _).nullMeasurableSet |>.1 hae
    rw [h0] at h1
    exact zero_ne_one h1
  refine ⟨1 / ((n : ℝ) + 1), by positivity, _, hn, fun w => ?_⟩
  refine (N20_1ForceEvent.measure_le_of_rotate (F := missAt (cis (w + π)) (1 / ((n : ℝ) + 1)))
    hq hρ hx (measurableSet_missAt measurable_const _) (measurableSet_missAt measurable_const _)
    (fun _ _ hrl hrv hrc hsl hsv hsc hw hr => missAt_rotate hrl hrv hrc hsl hsv hsc hw hr)).trans ?_
  refine measure_mono_ae ?_
  filter_upwards [ae_V_zero (q := q) (μ := μ) (w := w) hρ hx] with r hr hmem
  change r ∈ missAt (cis (r.V 0 0)) _
  rw [hr]; exact hmem

end IGBlueprint.Lib.N56_7Fin

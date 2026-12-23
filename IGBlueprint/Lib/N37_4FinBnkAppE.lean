import IGBlueprint.Lib.N37_4FinBnkAppD
import IGBlueprint.Lib.N37_4FinBnkRadA
import IGBlueprint.Lib.N23_1FinGen
import IGBlueprint.Lib.N21_1DiskLog
import Mathlib.Analysis.Complex.Schwarz

/-!
# Node 37.4, part `Approach` of `BankPath`

`come_close`: up to the time `log (1 / ε)` the radial path comes to the distance `ε` of the target (Schwarz). `approach : Approach`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- **Schwarz**: the path is at distance at most `ε` at some time up to `T` if `1 / ε ≤ exp T`. -/
theorem come_close {W : Angle} (hA : AllGen W) {T : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hT : 1 / ε ≤ Real.exp T) : ∃ t ≤ T, ‖radialTip W t‖ ≤ ε := by
  by_contra! hn
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMinOn ⟨0, le_rfl, zero_le⟩ hA.tip0.norm.continuousOn
  set m := ‖radialTip W t₀‖ with hm
  have hmε : ε < m := hn t₀ ht₀.2
  have hm0 : 0 < m := hε.trans hmε
  have hm1 : m ≤ 1 := by
    have := hmin (a := 0) ⟨le_rfl, zero_le⟩
    refine (show m ≤ ‖radialTip W 0‖ from this).trans ?_
    rw [N38_6Fin.tip_zero hA, SW.norm_cis']
  have hc := RadSew.contW hA.cont T
  have hsub : Metric.ball (0 : ℂ) m ⊆ radialDomain W T := by
    rw [(hA.gen0 T).2.2.2.2.2]
    refine (convex_ball (0 : ℂ) m).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hm0) fun z hz => ⟨Metric.ball_subset_ball hm1 hz, ?_⟩
    rintro ⟨t, ht, rfl⟩
    exact absurd (mem_ball_zero_iff.1 hz) (not_lt.2 (hmin ht))
  have h0 : radialMap W T 0 = 0 := RadGen.radialMap_zero hc
  have h1 := Complex.norm_deriv_le_div_of_mapsTo_ball (f := radialMap W T) (c := 0) (R₁ := m) (R₂ := 1)
    (fun z hz => (N21_1Pair.radialMap_deriv_inverse hc (hsub hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [h0]; exact Metric.ball_subset_closedBall (radialMap_mem (hsub hz))) hm0
  rw [(hA.gen0 T).2.2.2.2.1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  exact absurd (hT.trans h1) (not_le.2 (one_div_lt_one_div_of_lt hε hmε))

/-- The first time at distance `ε`. -/
theorem first_close {W : Angle} (hA : AllGen W) {T : ℝ≥0} {ε : ℝ} (hε : ε < 1) (h : ∃ t ≤ T, ‖radialTip W t‖ ≤ ε) :
    ∃ S ≤ T, ‖radialTip W S‖ = ε ∧ ∀ t < S, ε < ‖radialTip W t‖ := by
  obtain ⟨t₁, ht₁, h₁⟩ := h
  have hcn : Continuous fun t => ‖radialTip W t‖ := hA.tip0.norm
  obtain ⟨S, ⟨hS, hSε⟩, hmin⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).inter_right (isClosed_le hcn (continuous_const (y := ε)))).exists_isLeast
    ⟨t₁, ⟨zero_le, ht₁⟩, h₁⟩
  have hbef : ∀ t < S, ε < ‖radialTip W t‖ := fun t ht => by
    by_contra! h2
    exact absurd (hmin ⟨⟨zero_le, ht.le.trans hS.2⟩, h2⟩) (not_le.2 ht)
  refine ⟨S, hS.2, le_antisymm hSε ?_, hbef⟩
  have hS0 : S ≠ 0 := fun h0 => by
    have h2 : ‖radialTip W S‖ ≤ ε := hSε
    rw [h0, N38_6Fin.tip_zero hA, SW.norm_cis'] at h2
    linarith
  have : (𝓝[<] S).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hS0⟩
  exact ge_of_tendsto (x := 𝓝[<] S) (hcn.continuousAt.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t ht => (hbef t ht).le)

/-- **The radial path comes close to the target before it meets a compact set which does not separate the start from the target.** -/
theorem approach : Approach := by
  intro q ρ μ w x hq hρ hx K hK hKD hO ε hε
  -- the force point is added to the set
  have hne : cis w ≠ cis (w + x) := fun h => by
    have h1 := N56_4Fin.cis_dist (w + x) w
    rw [h, dist_self, add_sub_cancel_left, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2]))] at h1
    have := Real.sin_pos_of_pos_of_lt_pi (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
    linarith
  have hO' : Opn (insert (cis (w + x)) K) w := by
    obtain ⟨γ, h1, h2, h3, h4, h5⟩ := hO
    refine ⟨γ, h1, h2, h3, fun h => h.elim hne h4, fun t ht => ⟨(h5 t ht).1, fun h => h.elim (fun h => ?_) (h5 t ht).2⟩⟩
    have h6 := rad_mem_D.1 (h5 t ht).1
    rw [h, SW.norm_cis'] at h6
    exact lt_irrefl _ h6
  set T : ℝ≥0 := (Real.log (1 / ε)).toNNReal with hT
  have hTe : 1 / ε ≤ Real.exp T := by
    have h1 : Real.log (1 / ε) ≤ T := Real.le_coe_toNNReal _
    calc 1 / ε = Real.exp (Real.log (1 / ε)) := (Real.exp_log (one_div_pos.2 hε.1)).symm
      _ ≤ _ := Real.exp_le_exp.2 h1
  obtain ⟨U, hU, hU0, d, hd, hgood⟩ := det_driver (hK.insert _) hO' T
  obtain ⟨e, he⟩ := exists_small hd T
  have hpos := follow_pos (q := q) (μ := μ) hq.1 hρ hx hU hU0 hd he (hgood _ (mem_insert _ _))
  refine pos_iff_ne_zero.2 fun h0 => hpos.ne' (measure_mono_null_ae ?_ h0)
  filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hq.1 hρ (Ioo_subset_Icc_self hx)] with r hA hr
  obtain ⟨S, hST, hS1, hS2⟩ := first_close hA hε.2 (come_close hA hε.1 hTe)
  exact ⟨S, hS1, hS2, fun t ht htK => tip_off hd he hr (hgood _ (mem_insert_of_mem _ htK)) (ht.trans hST) (hA.gen0 t) rfl⟩

end IGBlueprint.Lib.N37_4Fin

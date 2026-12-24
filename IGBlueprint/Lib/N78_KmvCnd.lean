import IGBlueprint.Lib.N78_KmvEnd
import IGBlueprint.Lib.N78_KmvRun

/-!
# Node 78.1, `flowMean`: the conditional mean given the stopped path

For a stage whose means converge (`MeanConv`) the limit is `flowMean` of its path (`conv_lim`), and `flowMean` is continuous off
the path (`cont_free`, `cont_stop`). `cond_ball`: let `Z` be the path of a coupling stopped at the first visit of the closed set
`S`. On the event that a closed ball is off `Z`, the conditional mean of a test in the ball, given the past up to the visit, is
the integral of the test against `flowMean k w Z`. Three cases: no visit; the ball is still open at the visit; the ball was
swallowed before (`swallowed`). Any lifetime is allowed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5CompactMeanLimit IGBlueprint.Lib.N4_5MeanAtTime
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N4_5ZE (exists_time)
open IGBlueprint.Lib.N18_1Fin (toClose MeanConv closing_const eventually_lt_close offTr_sub_H exists_compact_mean_limit)

local notation "QH" => QuantumZipper.H

section Stage

variable {k : ℝ} {w : Word} {a : Stage} {T : ℝ≥0}

/-- The limit of the means is `flowMean` of the path. -/
theorem conv_lim (hF : Facts w a) (h : IsRunOf w a.path a) (hl : 0 < a.life) (hM : MeanConv k w a) {z : ℂ}
    (hz : z ∈ offTr a.path) :
    Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 (flowMean k w a.path z)) := by
  obtain ⟨r, m, hr, hu⟩ := hM z hz
  have h1 := hu.tendsto_at (Metric.mem_ball_self hr)
  rwa [flowMean_free hF h hl hz.1 h1]

theorem close_neBot (hF : Facts w a) (hl : 0 < a.life) {z : ℂ} (hz : z ∈ QH) : (toClose a z).NeBot := by
  have : Nonempty (aliveTimes a z) := ⟨⟨0, Or.inl rfl⟩⟩
  exact (alive_tendsto hF hl hz).neBot

/-- Near every point off the path the means converge uniformly to `flowMean`. -/
theorem conv_near (hF : Facts w a) (h : IsRunOf w a.path a) (hl : 0 < a.life) (hM : MeanConv k w a) {z : ℂ}
    (hz : z ∈ offTr a.path) : ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ offTr a.path ∧
      TendstoUniformlyOn (fun (s : ℝ≥0) (y : ℂ) => N4_5W.stageMean k w a s y) (flowMean k w a.path) (toClose a z)
        (Metric.ball z r) := by
  obtain ⟨r, m, hr, hu⟩ := hM z hz
  obtain ⟨r', hr', hs⟩ := Metric.isOpen_iff.1 (offTr a.path).isOpen z hz
  have hsub : Metric.ball z (min r r') ⊆ offTr a.path := (Metric.ball_subset_ball (min_le_right _ _)).trans hs
  have hu' := hu.mono (Metric.ball_subset_ball (min_le_left r r'))
  refine ⟨min r r', lt_min hr hr', hsub, hu'.congr_right fun y hy => ?_⟩
  have hc : toClose a y = toClose a z := by
    unfold toClose
    rw [closing_const hF.gen (convex_ball z _).isPreconnected hsub hy (Metric.mem_ball_self (lt_min hr hr'))]
  exact (flowMean_free hF h hl (hsub hy).1 (hc ▸ hu'.tendsto_at hy)).symm

theorem cont_before (hF : Facts w a) {K : Set ℂ} (hK : IsPreconnected K) (hKT : K ⊆ offTr a.path) {z : ℂ} (hz : z ∈ K)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < closing a z) : ContinuousOn (N4_5W.stageMean k w a s) K :=
  N4_5ZM.continuousOn_stageMean k w (hF.frozen.1.comp continuous_real_toNNReal) hF.zero s
    (hKT.trans (offTr_sub_H _)) fun _ hx h => Set.disjoint_left.1 (disjoint_hull hF.gen hK hKT hz hs) hx h

/-- `flowMean` is continuous off the path. -/
theorem cont_free (hF : Facts w a) (h : IsRunOf w a.path a) (hl : 0 < a.life) (hM : MeanConv k w a) :
    ContinuousOn (flowMean k w a.path) (offTr a.path) := by
  intro z hz
  obtain ⟨r, hr, hs, hu⟩ := conv_near hF h hl hM hz
  have := close_neBot hF hl hz.1
  have hc : ContinuousOn (flowMean k w a.path) (Metric.ball z r) :=
    hu.continuousOn ((eventually_lt_close z).mono fun s h => cont_before hF
      (convex_ball z r).isPreconnected hs (Metric.mem_ball_self hr) h).frequently
  exact (hc.continuousAt (Metric.ball_mem_nhds z hr)).continuousWithinAt

/-- The tested means converge at the closing time to the test of `flowMean`. -/
theorem conv_pair (hF : Facts w a) (h : IsRunOf w a.path a) (hl : 0 < a.life) (hM : MeanConv k w a) {K : Set ℂ}
    (hK : IsCompact K) (hKp : IsPreconnected K) (hKT : K ⊆ offTr a.path) {z₀ : ℂ} (hz₀ : z₀ ∈ K) (Φ : HTest)
    (hΦ : tsupport Φ ⊆ K) : Tendsto (fun s : ℝ≥0 => ∫ z, N4_5W.stageMean k w a s z * Φ z) (toClose a z₀)
      (𝓝 (∫ z, flowMean k w a.path z * Φ z)) := by
  have hu : TendstoUniformlyOn (fun (s : ℝ≥0) (y : ℂ) => N4_5W.stageMean k w a s y) (flowMean k w a.path) (toClose a z₀) K := by
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 fun u hu z hz => ?_
    obtain ⟨r, hr, -, h⟩ := conv_near hF h hl hM (hKT hz)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr), ?_⟩
    have hc : toClose a z = toClose a z₀ := by
      unfold toClose
      rw [closing_const hF.gen hKp hKT hz hz₀]
    exact hc ▸ h u hu
  exact N4_5ZM.tendsto_pair Φ ((eventually_lt_close z₀).mono fun _ h => (cont_before hF hKp hKT hz₀ h).mono hΦ)
    ((cont_free hF h hl hM).mono (hΦ.trans hKT)) (hu.mono hΦ)

/-- A connected set swallowed and off the path at `T` is off the whole path, with any lifetime. -/
theorem off_whole (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) {K : Set ℂ} (hK : IsPreconnected K) (hKo : K ⊆ offAt a T)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) (h₀ : z₀ ∈ QuantumZipper.fwdHull (drv a) T) : K ⊆ offTr a.path := by
  intro z hz
  have hzK := conn_closed hF hT hK hKo hz₀ h₀ hz
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (N4_5M.offAt_open hF.gen.1 hT).1 z (hKo hz)
  have hall : ∀ u : ℝ≥0, (u : ℝ≥0∞) < a.life → Metric.ball z ε ⊆ offAt a u := fun u hu => by
    obtain ⟨C, -, hC, -, hzC⟩ := N4_5ZP.geo_comp hF.gen hF.frozen.1 hF.zero hT hu (convex_ball z ε).isPreconnected hb
      (Metric.mem_ball_self hε) (by rw [ENNReal.toNNReal_coe]; exact hzK)
    exact hzC.trans hC
  have hno : ∀ u : ℝ≥0, (u : ℝ≥0∞) < a.life → a.η u ∉ Metric.ball z ε := fun u hu h => by
    have h1 := hall u hu h
    exact h1.2 ⟨h1.1, u, ⟨bot_le, by rw [ENNReal.toNNReal_coe]⟩, rfl⟩
  refine ⟨(hKo hz).1, fun h => ?_⟩
  obtain ⟨t, htl, ht⟩ := exists_time hF.gen (q := pt z) h (OnePoint.coe_ne_infty z)
  have hte : a.η t = z := OnePoint.coe_injective ht
  have hlt : ¬ (t : ℝ≥0∞) < a.life := fun h => hno t h (by rw [hte]; exact Metric.mem_ball_self hε)
  have hTt : T < t := ENNReal.coe_lt_coe.1 (hT.trans_le (not_lt.1 hlt))
  -- the end of the path is the limit of its values before the lifetime
  have hl : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (not_lt.1 hlt)
  set σ := a.life.toNNReal with hσ
  have hσl : (σ : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl
  have he : a.η σ = z := by rw [← hte, hF.gen.2.2.1 t (not_lt.1 hlt)]
  have hTσ : T < σ := by rw [← hσl] at hT; exact ENNReal.coe_lt_coe.1 hT
  have hne : (𝓝[<] σ).NeBot := nhdsLT_neBot_of_exists_lt ⟨T, hTσ⟩
  have hc : Tendsto a.η (𝓝[<] σ) (𝓝 z) := he ▸ (N4_3Start.eta_continuous hF.gen).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs1, hs2⟩ := ((hc.eventually (Metric.ball_mem_nhds z hε)).and self_mem_nhdsWithin).exists
  exact hno s (by rw [← hσl]; exact ENNReal.coe_lt_coe.2 hs2) hs1

/-- On a connected set swallowed at `T` the mean of the stopped path is that of the whole path. -/
theorem flow_same (hF : Facts w a) (h : IsRunOf w a.path a) (hM : MeanConv k w a) (hT : (T : ℝ≥0∞) < a.life) {z : ℂ}
    (hz : z ∈ offAt a T) (h₀ : z ∈ QuantumZipper.fwdHull (drv a) T) :
    flowMean k w (RootData.stopped a T).path z = flowMean k w a.path z :=
  flowMean_closed hF h hT h₀ (conv_lim hF h (bot_le.trans_lt hT) hM
    (off_whole hF hT isPreconnected_singleton (singleton_subset_iff.2 hz) (mem_singleton z) h₀ rfl))

/-- `flowMean` is continuous off the stopped path. -/
theorem cont_stop (hF : Facts w a) (h : IsRunOf w a.path a) (hM : MeanConv k w a) (hT : (T : ℝ≥0∞) < a.life) :
    ContinuousOn (flowMean k w (RootData.stopped a T).path) (offTr (RootData.stopped a T).path) := by
  rw [trace_stop hF hT]
  intro z hz
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (N4_5M.offAt_open hF.gen.1 hT).1 z hz
  have hp := (convex_ball z ε).isPreconnected
  have hzb := Metric.mem_ball_self (x := z) hε
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h₀ : z ∈ QuantumZipper.fwdHull (drv a) T
  · refine ((cont_free hF h (bot_le.trans_lt hT) hM).mono (off_whole hF hT hp hb hzb h₀)).continuousAt
      (Metric.ball_mem_nhds z hε) |>.congr ?_
    filter_upwards [Metric.ball_mem_nhds z hε] with y hy
    exact (flow_same hF h hM hT (hb hy) (conn_closed hF hT hp hb hzb h₀ hy)).symm
  · have hc : ContinuousOn (N4_5W.stageMean k w a T) (Metric.ball z ε) :=
      N4_5ZM.continuousOn_stageMean k w (hF.frozen.1.comp continuous_real_toNNReal) hF.zero T
        (fun y hy => (hb hy).1) fun _ hy => conn_open hF hT hp hb hzb h₀ hy
    refine (hc.continuousAt (Metric.ball_mem_nhds z hε)).congr ?_
    filter_upwards [Metric.ball_mem_nhds z hε] with y hy
    exact (flowMean_open hF h hT (hb hy).1 (conn_open hF hT hp hb hzb h₀ hy)).symm

end Stage

end IGBlueprint.Lib.N78_Kmv

import IGBlueprint.Lib.N18_1FinChrRead
import IGBlueprint.Lib.N4_5CompactMeanLimit
import IGBlueprint.Lib.N4_5MeanObserveCorrect

/-!
# Node 18.1: the mean at the end of a stage whose means converge

Let the means of a stage converge uniformly near every point off the completed path, as the time
increases to the closing time of the point (`MeanConv`; this is the event in `MeanLimit`). The Borel mean
`meanObs` of `N4_5MeanObserve` is then the limit at every point off the path
(`MeanConv.tendsto`), it is continuous off the path (`MeanConv.continuousOn`), and on a connected
compact set off the path the convergence is uniform, at the closing time of any one of its points
(`MeanConv.uniform`). The closing time is constant on connected sets off the path (`closing_const`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5ClosingMean
open IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5MeanObserveCorrect
open IGBlueprint.Lib.N4_5CompactMeanLimit
open IGBlueprint.Lib.N4_5K (offTr gCF)

/-- The means of the stage converge uniformly near every point off the completed path, at the
closing time of the point. -/
def MeanConv (k : ℝ) (w : Word) (a : Stage) : Prop :=
  ∀ z ∈ offTr a.path, ∃ (r : ℝ) (m : ℂ → ℝ), 0 < r ∧
    TendstoUniformlyOn (fun (s : ℝ≥0) (y : ℂ) => N4_5W.stageMean k w a s y) m (toClose a z)
      (Metric.ball z r)

/-- The analytic facts on a stage that the mean needs. -/
structure Fine (w : Word) (a : Stage) : Prop where
  frozen : a.toDrive.frozen w
  gen : a.generated
  zero : a.W 0 = 0
  trans : a.toDrive.transports w
  life : a.life = ⊤

section Stage

variable {k : ℝ} {w : Word} {a : Stage}

theorem offTr_sub_H (c : Curve) : (offTr c : Set ℂ) ⊆ QuantumZipper.H := fun _ hz => hz.1

theorem closing_le (hg : a.generated) {K : Set ℂ} (hK : IsPreconnected K)
    (hKT : K ⊆ offTr a.path) {y z : ℂ} (hy : y ∈ K) (hz : z ∈ K) : closing a z ≤ closing a y := by
  refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
  have hd := disjoint_hull hg hK hKT hz ht
  refine le_min (ht.le.trans (min_le_left _ _)) ?_
  by_contra hn
  refine Set.disjoint_left.1 hd hy ⟨(hKT hy).1, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact (not_le.1 hn).le

/-- The closing time is constant on connected sets off the path. -/
theorem closing_const (hg : a.generated) {K : Set ℂ} (hK : IsPreconnected K)
    (hKT : K ⊆ offTr a.path) {y z : ℂ} (hy : y ∈ K) (hz : z ∈ K) : closing a y = closing a z :=
  le_antisymm (closing_le hg hK hKT hz hy) (closing_le hg hK hKT hy hz)

theorem closing_pos (hf : Fine w a) {z : ℂ} (hz : z ∈ offTr a.path) : 0 < closing a z :=
  lt_min (by rw [hf.life]; exact ENNReal.coe_lt_top (r := 0))
    (QuantumZipper.swallowTime_pos (hf.frozen.1.comp continuous_real_toNNReal) hz.1)

theorem eventually_lt_close (z : ℂ) : ∀ᶠ s : ℝ≥0 in toClose a z, (s : ℝ≥0∞) < closing a z :=
  (tendsto_comap (f := fun s : ℝ≥0 => (s : ℝ≥0∞))).eventually self_mem_nhdsWithin

theorem toClose_neBot (hf : Fine w a) {z : ℂ} (hz : z ∈ offTr a.path) : (toClose a z).NeBot :=
  (approach_tendsto (closing_pos hf hz)).neBot

/-- Before the closing time the mean is continuous on a connected set off the path. -/
theorem continuousOn_mean (hf : Fine w a) {K : Set ℂ} (hK : IsPreconnected K)
    (hKT : K ⊆ offTr a.path) {z : ℂ} (hz : z ∈ K) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < closing a z) :
    ContinuousOn (N4_5W.stageMean k w a s) K :=
  N4_5ZM.continuousOn_stageMean k w (hf.frozen.1.comp continuous_real_toNNReal) hf.zero s
    (hKT.trans (offTr_sub_H _)) fun _ hx h =>
      Set.disjoint_left.1 (disjoint_hull hf.gen hK hKT hz hs) hx h

theorem meanStep_close (hf : Fine w a) {z : ℂ} (hz : z ∈ offTr a.path) (n : ℕ) :
    meanStep k w n (z, a) = N4_5W.stageMean k w a (approach (closing a z) n) z := by
  have hlt := approach_lt (closing_pos hf hz) n
  have hl := hlt.trans_le (min_le_left _ _)
  have hm := mark_order hf.trans hl
  rw [meanStep_eq, closeObs_eq hf.frozen.1 hz.1]
  exact stageMeanObs_eq hf.frozen.1 hl ⟨hz.1, fun h => Set.disjoint_left.1
    (disjoint_hull hf.gen isPreconnected_singleton (singleton_subset_iff.2 hz) (mem_singleton z)
      hlt) (mem_singleton z) h⟩ hm.1 hm.2

/-- The Borel mean is the limit of the means at the closing time. -/
theorem meanObs_eq (hf : Fine w a) {z : ℂ} (hz : z ∈ offTr a.path) {v : ℝ}
    (hv : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 v)) :
    meanObs k w (z, a) = v := by
  have h := hv.comp (approach_tendsto (closing_pos hf hz))
  unfold meanObs
  rw [show (fun n => meanStep k w n (z, a)) =
    (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) ∘ approach (closing a z) from
      funext fun n => meanStep_close hf hz n]
  exact h.limsup_eq

theorem MeanConv.tendsto (hf : Fine w a) (hM : MeanConv k w a) {z : ℂ} (hz : z ∈ offTr a.path) :
    Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 (meanObs k w (z, a))) := by
  obtain ⟨r, m, hr, hu⟩ := hM z hz
  have h := hu.tendsto_at (Metric.mem_ball_self hr)
  rwa [meanObs_eq hf hz h]

/-- Near every point off the path the means converge uniformly to the Borel mean. -/
theorem MeanConv.near (hf : Fine w a) (hM : MeanConv k w a) {z : ℂ} (hz : z ∈ offTr a.path) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ offTr a.path ∧
      TendstoUniformlyOn (fun (s : ℝ≥0) (y : ℂ) => N4_5W.stageMean k w a s y)
        (fun y => meanObs k w (y, a)) (toClose a z) (Metric.ball z r) := by
  obtain ⟨r, m, hr, hu⟩ := hM z hz
  obtain ⟨r', hr', hs⟩ := Metric.isOpen_iff.1 (offTr a.path).isOpen z hz
  have hsub : Metric.ball z (min r r') ⊆ offTr a.path :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hs
  have hu' := hu.mono (Metric.ball_subset_ball (min_le_left r r'))
  refine ⟨min r r', lt_min hr hr', hsub, hu'.congr_right fun y hy => ?_⟩
  have hc : toClose a y = toClose a z := by
    unfold toClose
    rw [closing_const hf.gen (convex_ball z _).isPreconnected hsub hy
      (Metric.mem_ball_self (lt_min hr hr'))]
  exact (meanObs_eq hf (hsub hy) (hc ▸ hu'.tendsto_at hy)).symm

/-- The Borel mean is continuous off the path. -/
theorem MeanConv.continuousOn (hf : Fine w a) (hM : MeanConv k w a) :
    ContinuousOn (fun y => meanObs k w (y, a)) (offTr a.path) := by
  intro z hz
  obtain ⟨r, hr, hs, hu⟩ := hM.near hf hz
  have := toClose_neBot hf hz
  have hc : ContinuousOn (fun y => meanObs k w (y, a)) (Metric.ball z r) :=
    hu.continuousOn ((eventually_lt_close z).mono fun s h => continuousOn_mean hf
      (convex_ball z r).isPreconnected hs (Metric.mem_ball_self hr) h).frequently
  exact (hc.continuousAt (Metric.ball_mem_nhds z hr)).continuousWithinAt

/-- On a connected compact set off the path the means converge uniformly. -/
theorem MeanConv.uniform (hf : Fine w a) (hM : MeanConv k w a) {K : Set ℂ} (hK : IsCompact K)
    (hKp : IsPreconnected K) (hKT : K ⊆ offTr a.path) {z₀ : ℂ} (hz₀ : z₀ ∈ K) :
    TendstoUniformlyOn (fun (s : ℝ≥0) (y : ℂ) => N4_5W.stageMean k w a s y)
      (fun y => meanObs k w (y, a)) (toClose a z₀) K := by
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 fun u hu z hz => ?_
  obtain ⟨r, hr, -, h⟩ := hM.near hf (hKT hz)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr), ?_⟩
  have hc : toClose a z = toClose a z₀ := by
    unfold toClose
    rw [closing_const hf.gen hKp hKT hz hz₀]
  exact hc ▸ h u hu

/-- The tested means converge at the closing time to the test of the Borel mean. -/
theorem MeanConv.pair (hf : Fine w a) (hM : MeanConv k w a) {K : Set ℂ} (hK : IsCompact K)
    (hKp : IsPreconnected K) (hKT : K ⊆ offTr a.path) {z₀ : ℂ} (hz₀ : z₀ ∈ K) (Φ : HTest)
    (hΦ : tsupport Φ ⊆ K) :
    Tendsto (fun s : ℝ≥0 => ∫ z, N4_5W.stageMean k w a s z * Φ z) (toClose a z₀)
      (𝓝 (∫ z, meanObs k w (z, a) * Φ z)) :=
  N4_5ZM.tendsto_pair Φ
    ((eventually_lt_close z₀).mono fun _ h => (continuousOn_mean hf hKp hKT hz₀ h).mono hΦ)
    ((hM.continuousOn hf).mono (hΦ.trans hKT)) ((hM.uniform hf hK hKp hKT hz₀).mono hΦ)

end Stage

end IGBlueprint.Lib.N18_1Fin

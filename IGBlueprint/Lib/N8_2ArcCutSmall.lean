import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2ArcStable
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N4_5ZN
import IGBlueprint.Lib.N8_2Hull
import IGBlueprint.Lib.N74_1Prefix
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1Origin
import IGBlueprint.Lib.N42_1StageChartCode
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.CurveRepMeasurable
import InteractingSLE.Spec.Supplement.DS3ReachProofHit

/-! # Up to the cut time the path and the chart are small

For a word whose two innermost marks are closer than `r`, the path of a stage up to the time at
which the two innermost force points reach distance `r` stays near `0`, and the chart at that time is
near the identity, when `r` is small. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1ChartRead (K)
open InteractingSLE.Supp12.DS3Reach
open InteractingSLE.Supp12

/-- Stages whose force points obey, at a countable dense set of times, the bounds of a force path
started from innermost marks `a` and `b`. -/
def gapSet (a b : ℝ) : Set Stage :=
  N4_6Gen.Gen ∩ ⋂ n : ℕ,
    {x : Stage | (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) < x.life →
      4 * Real.sqrt (TopologicalSpace.denseSeq ℝ≥0 n) ≤
          x.V .right 0 (TopologicalSpace.denseSeq ℝ≥0 n) -
            x.V .left 0 (TopologicalSpace.denseSeq ℝ≥0 n) ∧
        x.V .left 0 (TopologicalSpace.denseSeq ℝ≥0 n) ≤ x.W (TopologicalSpace.denseSeq ℝ≥0 n) ∧
        x.W (TopologicalSpace.denseSeq ℝ≥0 n) ≤ x.V .right 0 (TopologicalSpace.denseSeq ℝ≥0 n) ∧
        x.V .left 0 (TopologicalSpace.denseSeq ℝ≥0 n) ≤ a ∧
        b ≤ x.V .right 0 (TopologicalSpace.denseSeq ℝ≥0 n)}

theorem measurableSet_gapSet (a b : ℝ) : MeasurableSet (gapSet a b) := by
  refine N4_6Gen.measurableSet_gen.inter (MeasurableSet.iInter fun n => ?_)
  set q := TopologicalSpace.denseSeq ℝ≥0 n
  have hl : MeasurableSet {x : Stage | (q : ℝ≥0∞) < x.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  have hW := N4_1Stage.measurable_W_at q
  have hL := N4_1Stage.measurable_V_at .left 0 q
  have hR := N4_1Stage.measurable_V_at .right 0 q
  have h := (measurableSet_le (measurable_const (a := 4 * Real.sqrt q)) (hR.sub hL)).inter
    ((measurableSet_le hL hW).inter ((measurableSet_le hW hR).inter
      ((measurableSet_le hL (measurable_const (a := a))).inter
        (measurableSet_le (measurable_const (a := b)) hR))))
  have e : {x : Stage | (q : ℝ≥0∞) < x.life →
        4 * Real.sqrt q ≤ x.V .right 0 q - x.V .left 0 q ∧ x.V .left 0 q ≤ x.W q ∧
          x.W q ≤ x.V .right 0 q ∧ x.V .left 0 q ≤ a ∧ b ≤ x.V .right 0 q} =
      {x : Stage | (q : ℝ≥0∞) < x.life}ᶜ ∪
        {x : Stage | 4 * Real.sqrt q ≤ x.V .right 0 q - x.V .left 0 q ∧ x.V .left 0 q ≤ x.W q ∧
          x.W q ≤ x.V .right 0 q ∧ x.V .left 0 q ≤ a ∧ b ≤ x.V .right 0 q} := by
    ext x
    exact imp_iff_not_or
  rw [e]
  exact hl.compl.union h

/-- The stage law of a word is carried by `gapSet` of its innermost marks. -/
theorem ae_mem_gapSet {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered)
    (hnL : 0 < w.left.length) (hnR : 0 < w.right.length) :
    ∀ᵐ x ∂stageLaw k w, x ∈ gapSet (w.xL ⟨0, hnL⟩) (w.xR ⟨0, hnR⟩) := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw).2.exists
  rw [← hlaw.2, ae_map_iff hXm.aemeasurable
    (show MeasurableSet {x | x ∈ gapSet (w.xL ⟨0, hnL⟩) (w.xR ⟨0, hnR⟩)} from
      measurableSet_gapSet _ _)]
  filter_upwards [hfg, hSC.2.2.2.2.2] with ω h1 h2
  have hp := h2.isForcePath
  have hreg : N2_3.Regular w (X ω) := ⟨h1.1, h1.2, hp.w_zero, hp.vL_zero, hp.vR_zero⟩
  refine ⟨N4_6Gen.mem_gen_of_regular hreg, mem_iInter.2 fun n hn => ?_⟩
  set q := TopologicalSpace.denseSeq ℝ≥0 n
  exact ⟨InteractingSLE.Supp12.DS3.four_mul_sqrt_le_crossGap hnL hnR hp hn,
    hp.vL_le_w hn ⟨0, hnL⟩, hp.w_le_vR hn ⟨0, hnR⟩, hp.vL_le_xL hn ⟨0, hnL⟩,
    hp.xR_le_vR hn ⟨0, hnR⟩⟩

private theorem le_half_gen {d : Sph × Sph → ℝ} (hd : Continuous d) {f : Sph → Sph} {θ : ℝ}
    (hc : ContinuousOn f (closure half)) (h : ∀ z ∈ half, d (f z, z) ≤ θ) :
    ∀ z ∈ closure half, d (f z, z) ≤ θ := fun _ hz =>
  le_on_closure (f := fun z => d (f z, z)) (g := fun _ => θ) h
    (hd.comp_continuousOn (hc.prodMk continuousOn_id)) continuousOn_const hz

attribute [local irreducible] sdist in
private theorem le_half {f : Sph → Sph} {θ : ℝ} (hc : ContinuousOn f (closure half))
    (h : ∀ z ∈ half, sdist (f z) z ≤ θ) : ∀ z ∈ closure half, sdist (f z) z ≤ θ :=
  le_half_gen (d := fun p => sdist p.1 p.2) CurveRepMeasurable.continuous_sdist hc h

set_option maxHeartbeats 600000 in
/-- **The path and the chart up to the cut time are small**, pathwise on `gapSet`. -/
theorem cut_small_path {θ r a b : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hrθ : 8 * Real.pi * r ≤ θ)
    (ha : a ≤ 0) (hb : 0 ≤ b) {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) {x : Stage}
    (hx : x ∈ gapSet a b) (hcut : x ∈ cutOK hnL hnR r) :
    (∀ z ∈ (x.segment (cutTime hnL hnR r x)).trace, sdist z (pt 0) ≤ θ) ∧
      ∀ z : K, sdist (N42_1StageChartCode.chartCode x (cutTime hnL hnR r x) z) (z : Sph) ≤ θ := by
  obtain ⟨hgenm, hq⟩ := hx
  rw [mem_iInter] at hq
  have hgen : x.generated := N4_6Gen.generated_of_mem hgenm
  have hW : Continuous x.W := hgenm.1.1.1
  have hW0 : x.W 0 = 0 := hgenm.1.2.1
  set T := cutTime hnL hnR r x with hT
  have hTτ : (T : ℝ≥0∞) ≤ tauR hnL hnR r (fun a : Stage => a.life)
      (fun (i : Fin nL) t (a : Stage) => a.V .left i t)
      (fun (j : Fin nR) t (a : Stage) => a.V .right j t) x := by
    rw [hT]
    unfold cutTime
    rw [coe_TR]
    exact min_le_left _ _
  have hTl : (T : ℝ≥0∞) ≤ x.life := hTτ.trans hcut.le
  -- the facts at the dense times before `T`
  have hat : ∀ n, TopologicalSpace.denseSeq ℝ≥0 n < T →
      (TopologicalSpace.denseSeq ℝ≥0 n : ℝ) < r ^ 2 / 16 ∧
        |x.W (TopologicalSpace.denseSeq ℝ≥0 n)| ≤ r := by
    intro n hn
    set q := TopologicalSpace.denseSeq ℝ≥0 n with hqn
    have hqτ := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hn) hTτ
    obtain ⟨hql, hgap⟩ := crossGap_lt_of_lt_tauR hnL hnR hqτ
    obtain ⟨h4, hLW, hWR, hLa, hbR⟩ := hq n hql
    rw [← hqn] at h4 hLW hWR hLa hbR
    have hgap' : x.V .right 0 q - x.V .left 0 q < r := hgap
    refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
    have hs : Real.sqrt q < r / 4 := by linarith
    have h2 := Real.sq_sqrt (NNReal.coe_nonneg q)
    have h3 := mul_pos (sub_pos.2 hs) (show 0 < r / 4 + Real.sqrt q by
      linarith [Real.sqrt_nonneg (q : ℝ)])
    nlinarith
  have hd := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hTr : (T : ℝ) ≤ r ^ 2 / 16 := by
    by_contra h
    push Not at h
    have h0 : (r ^ 2 / 16).toNNReal < T := by
      rw [Real.toNNReal_lt_iff_lt_coe (by positivity)]; exact h
    obtain ⟨q, ⟨n, rfl⟩, h1, h2⟩ := hd.exists_between h0
    rw [Real.toNNReal_lt_iff_lt_coe (by positivity)] at h1
    exact absurd (hat n h2).1 (not_lt.2 h1.le)
  have hWr : ∀ t : ℝ≥0, t ≤ T → |x.W t| ≤ r := by
    intro t ht
    rcases eq_or_ne T 0 with h0 | h0
    · have : t = 0 := le_antisymm (h0 ▸ ht) zero_le
      rw [this, hW0, abs_zero]; exact hr.le
    have hc : IsClosed {t : ℝ≥0 | |x.W t| ≤ r} := isClosed_le hW.abs continuous_const
    have hsub : Iio T ⊆ {t : ℝ≥0 | |x.W t| ≤ r} := by
      refine (hd.open_subset_closure_inter isOpen_Iio).trans (closure_minimal ?_ hc)
      rintro _ ⟨h1, n, rfl⟩
      exact (hat n h1).2
    have := closure_minimal hsub hc
    rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h0⟩] at this
    exact this ht
  -- the chart at any time before `T`
  have hπ : Real.pi * (8 * r) ≤ θ := by linarith
  have hchart : ∀ s : ℝ≥0, s ≤ T → ContinuousOn (x.zipChart s) (closure half) ∧
      (∀ z ∈ QuantumZipper.H, x.zipChart s (pt z) = pt (x.unzip s z)) ∧
      x.zipChart s (pt 0) = pt (x.η s) ∧
      ∀ z ∈ closure half, sdist (x.zipChart s z) z ≤ θ := by
    intro s hs
    have hrd : Continuous x.toDrive.realDriver := hW.comp continuous_real_toNNReal
    have hrd0 : x.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
    rcases eq_or_ne s 0 with h0 | h0
    · subst h0
      have hz := N42_1Origin.zipChart_zero hW hW0
      have hη0 : x.η 0 = 0 := hgen.1.1
      refine ⟨continuous_id.continuousOn.congr hz, fun z hz' => ?_, ?_, fun z hz' => ?_⟩
      · rw [hz (subset_closure ⟨z, hz', rfl⟩)]
        exact congrArg pt (InteractingSLE.fwdMapInv_zero_time hrd hrd0 hz').symm
      · exact (hz pt_zero_mem).trans (congrArg pt hη0.symm)
      · rw [hz hz']
        change sdist z z ≤ θ
        rw [CurveBorel.sdist_self]; exact hθ.le
    have hs0 : 0 < s := pos_iff_ne_zero.2 h0
    obtain ⟨hco, -, hpt, hz0, -, -⟩ := N42_1ClosedChart.zipChart_closed hgen hW hW0 hs0
      ((ENNReal.coe_le_coe.2 hs).trans hTl)
    refine ⟨hco, hpt, hz0, ?_⟩
    have hhalf : ∀ z ∈ half, sdist (x.zipChart s z) z ≤ θ := by
      rintro _ ⟨u, hu, rfl⟩
      rw [hpt u hu]
      refine (N74_1Prefix.sdist_pt_le _ _).trans (le_trans ?_ hπ)
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      refine N8_2Hull.norm_fwdMapInv_sub_small hrd hrd0 hr.le (t := (s : ℝ))
        (NNReal.coe_pos.2 hs0) ((NNReal.coe_le_coe.2 hs).trans hTr) (fun v hv => ?_) hu
      exact hWr _ ((Real.toNNReal_le_iff_le_coe.2 hv.2).trans hs)
    exact le_half hco hhalf
  constructor
  · intro z hz
    have hηc : Continuous x.η := N2_5.continuous_eta_of_generated hgen
    have hf : Continuous fun u : ℝ => pt (x.η ((T : ℝ) * u).toNNReal) :=
      OnePoint.continuous_coe.comp (hηc.comp
        (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
    unfold Stage.segment at hz
    rw [N5_2.trace_ofFun hf.continuousOn] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    set s := ((T : ℝ) * u).toNNReal with hs
    have hsT : s ≤ T := by
      rw [hs, Real.toNNReal_le_iff_le_coe]
      exact mul_le_of_le_one_right (NNReal.coe_nonneg _) hu.2
    obtain ⟨-, -, hz0, hsm⟩ := hchart s hsT
    have := hsm (pt 0) pt_zero_mem
    rwa [hz0] at this
  · intro z
    obtain ⟨hco, hpt, -, hsm⟩ := hchart T le_rfl
    rw [N42_1StageChartCode.chartCode_eq hW hW0 T hco hpt z]
    exact hsm _ z.2

/-- **Card 21.** For `r` small the path and the chart up to the cut time are small. -/
theorem cut_small {k : ℝ} (hk : ordinary k) {θ : ℝ} (hθ : 0 < θ) : ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) (ρL xL : Fin nL → ℝ) (ρR xR : Fin nR → ℝ) (r : ℝ),
      0 < r → r < r₀ → (mkWord ρL ρR xL xR).ready → xR ⟨0, hnR⟩ - xL ⟨0, hnL⟩ < r →
      ∀ᵐ a ∂stageLaw k (mkWord ρL ρR xL xR), a ∈ cutOK hnL hnR r →
        (∀ z ∈ (a.segment (cutTime hnL hnR r a)).trace, sdist z (pt 0) ≤ θ) ∧
        ∀ z : K, sdist (N42_1StageChartCode.chartCode a (cutTime hnL hnR r a) z) (z : Sph) ≤ θ := by
  refine ⟨θ / (8 * Real.pi), by positivity, ?_⟩
  intro nL nR hnL hnR ρL xL ρR xR r hr hr0 hrdy _
  have hrθ : 8 * Real.pi * r ≤ θ := by
    rw [lt_div_iff₀ (by positivity)] at hr0
    linarith
  set w := mkWord ρL ρR xL xR with hw
  have hL : 0 < w.left.length := by simpa [hw, mkWord] using hnL
  have hR : 0 < w.right.length := by simpa [hw, mkWord] using hnR
  have hxL : w.xL ⟨0, hL⟩ = xL ⟨0, hnL⟩ := by
    change (w.left[0]'hL).1 = _
    simp [hw, mkWord]
  have hxR : w.xR ⟨0, hR⟩ = xR ⟨0, hnR⟩ := by
    change (w.right[0]'hR).1 = _
    simp [hw, mkWord]
  obtain ⟨-, hL0, -, hR0⟩ := hrdy.1
  filter_upwards [ae_mem_gapSet hk hrdy.1 hL hR] with a ha hcut
  rw [hxL, hxR] at ha
  exact cut_small_path hθ hr hrθ (hxL ▸ hL0 ⟨0, hL⟩) (hxR ▸ hR0 ⟨0, hR⟩) hnL hnR ha hcut

end IGBlueprint.Lib.N8_2Arc

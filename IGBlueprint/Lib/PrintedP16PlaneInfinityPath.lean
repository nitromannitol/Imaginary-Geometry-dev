import IGBlueprint.Lib.PrintedP16PlaneInfinityLemmas
import IGBlueprint.Lib.N29_7TerminalMean
import IGBlueprint.Lib.N21_2FinKoebe

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.PlaneInf
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N21_2Fin (bumpT ctr rad lipA)

/-! # The conditional mean at the time infinity along one curve -/

variable {p : Seed} {e : PlaneRay}

/-- The mean tested against one member of the countable family of bumps. -/
def testAv (p : Seed) (e : PlaneRay) (i j : ℕ) (t : ℝ) : ℝ := ∫ z, e.extMean p t z * bumpT i j z

/-- The disc of a bump stays in the unbounded component for ever. -/
def Forever (e : PlaneRay) (i j : ℕ) : Prop :=
  ∀ t : ℝ, closedBall (ctr i) (rad j) ⊆ e.exterior t

theorem continuousOn_testAv (he : e.generated) (hX : Continuous e.X) (hq : 0 < p.q) {i j : ℕ}
    (hF : Forever e i j) : ContinuousOn (testAv p e i j) (Ici 0) := by
  intro t ht
  have ht0 : (0 : ℝ) ≤ t := ht
  set T : ℝ≥0 := ⟨t + 1, by linarith⟩ with hT
  let W : Window := ⟨e.exterior (0 + T), IGBlueprint.Lib.N21_2Fin.isOpen_exterior he _⟩
  have hs : tsupport (bumpT i j : ℂ → ℝ) ⊆ points W := by
    rw [IGBlueprint.Lib.N21_2Fin.tsupport_bumpT]; exact hF _
  have h := IGBlueprint.Lib.N21_2Fin.tested_cont he hX hq 0 T (W := W) subset_rfl
    (IGBlueprint.Lib.N21_2Fin.toWin (bumpT i j) hs)
  have h2 : ContinuousOn (testAv p e i j) (Icc 0 (0 + (T : ℝ))) := h
  have hTv : (T : ℝ) = t + 1 := rfl
  refine (h2 t ⟨ht0, by rw [hTv]; linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [zero_add, hTv]
  exact mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun x hx => ⟨hx.2, hx.1.le⟩⟩

theorem tendsto_extMean (he : e.generated) {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : ∀ t, closedBall c ρ ⊆ e.exterior t)
    (h : ∀ i j, Forever e i j → ∃ l, Tendsto (testAv p e i j) atTop (𝓝 l))
    {z : ℂ} (hz : z ∈ ball c (ρ / 2)) : ∃ a, Tendsto (fun t => e.extMean p t z) atTop (𝓝 a) := by
  refine IGBlueprint.Lib.N21_2Fin.exists_lim_of_near fun ε hε => ?_
  set L : ℝ := lipA p / ρ with hLdef
  have hL : 0 ≤ L := div_nonneg (IGBlueprint.Lib.N21_2Fin.lipA_nonneg p) hρ.le
  obtain ⟨i, j, hj, hzb, hs⟩ := IGBlueprint.Lib.N21_2Fin.exists_ball_idx isOpen_ball hz
    (ε := ε / (4 * L + 4)) (by positivity)
  have hF : Forever e i j := fun t => hs.trans
    ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans (hB t)))
  obtain ⟨l, hl⟩ := h i j hF
  refine ⟨l, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hl (ε / 2) (half_pos hε)] with t ht
  have hlip : ∀ x ∈ ball c (ρ / 2), ∀ y ∈ ball c (ρ / 2),
      |e.extMean p t x - e.extMean p t y| ≤ L * ‖x - y‖ := fun x hx y hy =>
    IGBlueprint.Lib.N21_2Fin.extMean_lip he p hρ (ball_subset_closedBall.trans (hB t)) hx hy
  have h1 := IGBlueprint.Lib.N21_2Fin.bump_avg isOpen_ball hL hlip hs
    (ball_subset_closedBall (ball_subset_ball
      (by linarith [IGBlueprint.Lib.N21_2Fin.rad_pos j]) hzb))
  have h2 : 2 * L * rad j ≤ ε / 2 := by
    have h3 := (lt_div_iff₀ (show (0 : ℝ) < 4 * L + 4 by positivity)).1 hj
    nlinarith [IGBlueprint.Lib.N21_2Fin.rad_pos j]
  rw [Real.dist_eq] at ht
  have h4 := abs_sub_le (e.extMean p t z) (testAv p e i j t) l
  have h5 : |e.extMean p t z - testAv p e i j t| ≤ ε / 2 := h1.trans h2
  linarith

theorem harmonic_extMean (he : e.generated) (p : Seed) {u : ℝ} {c : ℂ} {d : ℝ} (hd : 0 < d)
    (hB : ball c d ⊆ e.exterior u) :
    InnerProductSpace.HarmonicOnNhd (e.extMean p u) (ball c d) := by
  obtain ⟨Φ, Φ', hΦ, hre, -⟩ := IGBlueprint.Lib.N21_2Fin.extMean_ball he p hd hB
  intro w hw
  have han : AnalyticAt ℂ Φ w :=
    (DifferentiableOn.analyticOnNhd (s := ball c d)
      (fun z hz => (hΦ z hz).differentiableAt.differentiableWithinAt) isOpen_ball) w hw
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 han.harmonicAt_re
  exact eventually_of_mem (isOpen_ball.mem_nhds hw) hre

theorem isClosed_curve (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hi : Tendsto (fun t => ‖e.η t‖) atTop atTop) : IsClosed (insert (0 : ℂ) (range e.η)) := by
  refine isOpen_compl_iff.1 (Metric.isOpen_iff.2 fun z hz => ?_)
  rw [mem_compl_iff, mem_insert_iff, not_or] at hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz.1
  obtain ⟨T1, hT1⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h0 (‖z‖ / 2) (half_pos hz0))
  obtain ⟨T2, hT2⟩ := eventually_atTop.1 (tendsto_atTop.1 hi (‖z‖ + 1))
  have hK : IsCompact (e.η '' Icc T1 T2) := isCompact_Icc.image hc
  have hzK : z ∈ (e.η '' Icc T1 T2)ᶜ := fun ⟨t, _, ht⟩ => hz.2 ⟨t, ht⟩
  obtain ⟨d, hd, hB⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z hzK
  refine ⟨min d (min (‖z‖ / 2) 1), lt_min hd (lt_min (half_pos hz0) one_pos), fun w hw => ?_⟩
  have h1 : dist w z < d := (mem_ball.1 hw).trans_le (min_le_left _ _)
  have h2 : dist w z < ‖z‖ / 2 :=
    (mem_ball.1 hw).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : dist w z < 1 :=
    (mem_ball.1 hw).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [dist_eq_norm] at h2 h3
  rw [mem_compl_iff, mem_insert_iff, not_or]
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, zero_sub, norm_neg] at h2; linarith
  · rintro ⟨t, rfl⟩
    rcases le_total t T1 with ht | ht
    · have h4 := hT1 t ht
      rw [dist_zero_right] at h4
      have h5 := norm_sub_norm_le z (e.η t)
      rw [norm_sub_rev] at h5
      linarith
    rcases le_total t T2 with ht' | ht'
    · exact hB (mem_ball.2 h1) ⟨t, ⟨ht, ht'⟩, rfl⟩
    · have h4 := hT2 t ht'
      have h5 := norm_sub_norm_le (e.η t) z
      linarith

theorem outsideUpTo_top (e : PlaneRay) : outsideUpTo e ⊤ = (insert (0 : ℂ) (range e.η))ᶜ := by
  simp only [outsideUpTo, le_top, ofPred_true, image_univ]

/-- What is used of one curve. -/
structure Path (p : Seed) (e : PlaneRay) : Prop where
  gen : e.generated
  contX : Continuous e.X
  contη : Continuous e.η
  hq : 0 < p.q
  start : Tendsto e.η atBot (𝓝 0)
  far : Tendsto (fun t => ‖e.η t‖) atTop atTop
  av : ∀ i j, Forever e i j → ∃ l, Tendsto (testAv p e i j) atTop (𝓝 l)
  harm : ∀ n : ℕ, InnerProductSpace.HarmonicOnNhd (e.mean p n) (e.outside n)

theorem Path.isOpen_top (h : Path p e) : IsOpen (outsideUpTo e ⊤) := by
  rw [outsideUpTo_top]; exact (isClosed_curve h.contη h.start h.far).isOpen_compl

end IGBlueprint.PrintedIV.PlaneInf

import IGBlueprint.Lib.PrintedP16PlaneInfinityPath

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.PlaneInf
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N21_2Fin (bumpT ctr rad lipA)


variable {p : Seed} {e : PlaneRay}

/-! # The limit of the conditional mean along one curve -/

theorem Path.limit_disc (h : Path p e) {z : ℂ} (hz : z ∈ outsideUpTo e ⊤) :
    ∃ r > 0, closedBall z r ⊆ outsideUpTo e ⊤ ∧
      TendstoUniformlyOn (fun n : ℕ => e.mean p n) (meanUpTo p e ⊤) atTop (closedBall z r) ∧
      (∀ w ∈ closedBall z r,
        Tendsto (fun t : ℝ => e.mean p t w) atTop (𝓝 (meanUpTo p e ⊤ w))) ∧
      InnerProductSpace.HarmonicOnNhd (meanUpTo p e ⊤) (ball z r) := by
  obtain ⟨d0, hd0, hB0⟩ := Metric.isOpen_iff.1 h.isOpen_top z hz
  set d := d0 / 2 with hddef
  have hd : 0 < d := half_pos hd0
  have hBO : closedBall z d ⊆ outsideUpTo e ⊤ :=
    (closedBall_subset_ball (half_lt_self hd0)).trans hB0
  have htr (t : ℝ) : Disjoint (closedBall z d) (e.trace t) := by
    refine disjoint_left.2 fun w hw hwt => ?_
    have h1 := hBO hw
    rw [outsideUpTo_top] at h1
    exact h1 (insert_subset_insert (image_subset_range _ _) hwt)
  by_cases hA : ∀ t : ℝ, closedBall z d ⊆ e.exterior t
  · set r := d / 16 with hrdef
    have hr : 0 < r := by positivity
    have hsub3 : closedBall z (3 * r) ⊆ ball z (d / 2) := closedBall_subset_ball (by linarith)
    have hsubd : ball z (d / 2) ⊆ closedBall z d :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    have h13 : closedBall z r ⊆ closedBall z (3 * r) := closedBall_subset_closedBall (by linarith)
    have hmean (t : ℝ) (w : ℂ) (hw : w ∈ closedBall z (3 * r)) :
        e.mean p t w = e.extMean p t w := by
      unfold PlaneRay.mean
      exact ite_eq_left (hA t (hsubd (hsub3 hw)))
    have hlimt (w : ℂ) (hw : w ∈ ball z (d / 2)) :
        ∃ a, Tendsto (fun t => e.extMean p t w) atTop (𝓝 a) :=
      tendsto_extMean h.gen hd hA h.av hw
    have hreal (w : ℂ) (hw : w ∈ closedBall z (3 * r)) :
        Tendsto (fun t : ℝ => e.mean p t w) atTop (𝓝 (meanUpTo p e ⊤ w)) := by
      obtain ⟨a, ha⟩ := hlimt w (hsub3 hw)
      have ha' : Tendsto (fun t : ℝ => e.mean p t w) atTop (𝓝 a) :=
        ha.congr fun t => (hmean t w hw).symm
      have e1 : meanUpTo p e ⊤ w = a := (ite_eq_left rfl).trans ha'.limUnder_eq
      rw [e1]; exact ha'
    have hharm (n : ℕ) : InnerProductSpace.HarmonicOnNhd (e.extMean p n) (ball z (4 * r)) :=
      harmonic_extMean h.gen p (by positivity)
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans (hA n))
    obtain ⟨Mz, hMz⟩ : ∃ M, ∀ n : ℕ, |e.extMean p n z| ≤ M := by
      obtain ⟨a, ha⟩ := hlimt z (mem_ball_self (half_pos hd))
      have h1 : Tendsto (fun n : ℕ => |e.extMean p n z|) atTop (𝓝 |a|) :=
        (ha.comp tendsto_natCast_atTop_atTop).abs
      obtain ⟨M, hM⟩ := h1.bddAbove_range
      exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
    have hbd (n : ℕ) (w : ℂ) (hw : w ∈ closedBall z (3 * r)) :
        |e.extMean p n w| ≤ Mz + lipA p := by
      have h1 := IGBlueprint.Lib.N21_2Fin.extMean_lip h.gen p hd
        (ball_subset_closedBall.trans (hA n)) (hsub3 hw) (mem_ball_self (half_pos hd))
      have h2 : lipA p / d * ‖w - z‖ ≤ lipA p := by
        have h3 : ‖w - z‖ ≤ d := by
          rw [← dist_eq_norm]; exact le_trans (mem_closedBall.1 hw) (by linarith)
        calc lipA p / d * ‖w - z‖ ≤ lipA p / d * d :=
              mul_le_mul_of_nonneg_left h3
                (div_nonneg (IGBlueprint.Lib.N21_2Fin.lipA_nonneg p) hd.le)
          _ = lipA p := div_mul_cancel₀ _ hd.ne'
      have h4 := abs_sub_abs_le_abs_sub (e.extMean p n w) (e.extMean p n z)
      linarith [hMz n]
    obtain ⟨f, hf, hfh⟩ := IGBlueprint.Lib.N29_7.Mean.harmonic_uniform_limit z hr
      (fun n : ℕ => e.extMean p n) hharm
      (C := (Mz + lipA p) ^ 2 * (volume (closedBall z (3 * r))).toReal)
      (fun n => by
        have hfin : volume (closedBall z (3 * r)) ≠ ⊤ := measure_closedBall_lt_top.ne
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hfin, ← setLIntegral_const]
        refine setLIntegral_mono measurable_const fun w hw => ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd n w hw) 2)
      (by
        refine ae_restrict_of_forall_mem measurableSet_closedBall fun w hw => ?_
        obtain ⟨a, ha⟩ := hlimt w (hsub3 hw)
        exact ⟨a, ha.comp tendsto_natCast_atTop_atTop⟩)
    have heq : EqOn f (meanUpTo p e ⊤) (closedBall z r) := by
      intro w hw
      refine tendsto_nhds_unique (hf.tendsto_at hw) ?_
      exact ((hreal w (h13 hw)).comp tendsto_natCast_atTop_atTop).congr
        fun n => hmean n w (h13 hw)
    refine ⟨r, hr, (closedBall_subset_closedBall (by linarith)).trans hBO, ?_,
      fun w hw => hreal w (h13 hw), ?_⟩
    · refine (hf.congr (Eventually.of_forall fun n w hw => ?_)).congr_right heq
      exact (hmean n w (h13 hw)).symm
    · intro w hw
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (hfh w hw)
      exact eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy => heq (ball_subset_closedBall hy)
  · rw [not_forall] at hA
    obtain ⟨t0, ht0⟩ := hA
    have hout (t : ℝ) (ht : t0 ≤ t) (w : ℂ) (hw : w ∈ closedBall z d) : w ∉ e.exterior t := by
      intro hwt
      exact ht0 (IGBlueprint.Lib.N21_2Fin.exterior_connect (convex_closedBall z d).isPreconnected
        (htr t0) hw (IGBlueprint.Lib.N21_2Fin.exterior_anti e ht hwt))
    have hconst (t : ℝ) (ht : t0 ≤ t) (w : ℂ) (hw : w ∈ closedBall z d) :
        e.mean p t w = e.mean p t0 w := by
      unfold PlaneRay.mean
      rw [ite_eq_right (hout t ht w hw), ite_eq_right (hout t0 le_rfl w hw)]
    have hreal (w : ℂ) (hw : w ∈ closedBall z d) :
        Tendsto (fun t : ℝ => e.mean p t w) atTop (𝓝 (e.mean p t0 w)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop t0).mono fun t ht => (hconst t ht w hw).symm)
    have heq : EqOn (meanUpTo p e ⊤) (e.mean p t0) (closedBall z d) := fun w hw =>
      (ite_eq_left rfl).trans (hreal w hw).limUnder_eq
    obtain ⟨N, hN⟩ := exists_nat_ge t0
    refine ⟨d, hd, hBO, ?_, fun w hw => by rw [heq hw]; exact hreal w hw, fun w hw => ?_⟩
    · intro V hV
      filter_upwards [eventually_ge_atTop N] with n hn w hw
      have hn' : t0 ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
      rw [heq hw, hconst n hn' w hw]
      exact refl_mem_uniformity hV
    · have hwo : w ∈ e.outside N := disjoint_left.1 (htr N) (ball_subset_closedBall hw)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h.harm N w hwo)
      refine eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy => ?_
      rw [heq (ball_subset_closedBall hy), hconst N hN y (ball_subset_closedBall hy)]

theorem Path.tendsto_mean (h : Path p e) :
    ∀ w ∈ outsideUpTo e ⊤, Tendsto (fun t : ℝ => e.mean p t w) atTop (𝓝 (meanUpTo p e ⊤ w)) := by
  intro w hw
  obtain ⟨r, hr, -, -, ht, -⟩ := h.limit_disc hw
  exact ht w (mem_closedBall_self hr.le)

theorem Path.harmonic_limit (h : Path p e) :
    InnerProductSpace.HarmonicOnNhd (meanUpTo p e ⊤) (outsideUpTo e ⊤) := by
  intro w hw
  obtain ⟨r, hr, -, -, -, hh⟩ := h.limit_disc hw
  exact hh w (mem_ball_self hr)

theorem continuous_mul_test {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℝ} (hg : ContinuousOn g U)
    (χ : PlaneTest) (hχ : tsupport (χ : ℂ → ℝ) ⊆ U) : Integrable (fun z => g z * χ z) := by
  have h1 : tsupport (fun z => g z * χ z) ⊆ tsupport (χ : ℂ → ℝ) := tsupport_mul_subset_right
  have hc := (hg.mul χ.continuous.continuousOn).continuous_of_tsupport_subset hU (h1.trans hχ)
  exact hc.integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left

theorem Path.continuousOn_limit (h : Path p e) :
    ContinuousOn (meanUpTo p e ⊤) (outsideUpTo e ⊤) := fun w hw =>
  (h.harmonic_limit w hw).1.continuousAt.continuousWithinAt

theorem Path.continuousOn_mean (h : Path p e) (n : ℕ) :
    ContinuousOn (e.mean p n) (outsideUpTo e ⊤) := fun w hw => by
  have hw' : w ∈ e.outside n := by
    rw [outsideUpTo_top] at hw
    exact fun h' => hw (insert_subset_insert (image_subset_range _ _) h')
  exact (h.harm n w hw').1.continuousAt.continuousWithinAt

/-- The tested means converge. -/
theorem Path.tendsto_integral (h : Path p e) (χ : PlaneTest)
    (hχ : tsupport (χ : ℂ → ℝ) ⊆ outsideUpTo e ⊤) :
    Tendsto (fun n : ℕ => ∫ z, e.mean p n z * χ z) atTop
      (𝓝 (∫ z, meanUpTo p e ⊤ z * χ z)) := by
  set K := tsupport (χ : ℂ → ℝ) with hKdef
  have hK : IsCompact K := χ.hasCompactSupport.isCompact
  have hu : TendstoUniformlyOn (fun n : ℕ => e.mean p n) (meanUpTo p e ⊤) atTop K := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK]
    intro V hV x hx
    obtain ⟨r, hr, -, hu, -, -⟩ := h.limit_disc (hχ hx)
    exact ⟨closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr), hu V hV⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (h.continuousOn_limit.mono hχ)
  have h0 (z : ℂ) (hz : z ∉ K) : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (M + 1) * ‖χ z‖)
    (Eventually.of_forall fun n => (continuous_mul_test h.isOpen_top
      (h.continuousOn_mean n) χ hχ).aestronglyMeasurable) ?_
    ((χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport).norm.const_mul _) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with n hn
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ K
    swap
    · rw [h0 z hz, mul_zero, norm_zero, mul_zero]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := hn z hz
    rw [dist_comm, dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (e.mean p n z) (meanUpTo p e ⊤ z)
    linarith [hM z hz]
  · refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ K
    · exact (hu.tendsto_at hz).mul_const _
    · simp only [h0 z hz, mul_zero]
      exact tendsto_const_nhds

end IGBlueprint.PrintedIV.PlaneInf

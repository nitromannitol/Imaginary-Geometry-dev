import IGBlueprint.Lib.N21_2FinTests

/-! # Node 21.2: the bank mean near a point outside the trace

If the field is the limit of the exterior means on a ball outside the trace, then the bank mean is
harmonic there, it is the limit of the exterior means at the loss time, and it represents the
field. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3

variable {e : PlaneRay}

theorem exists_lim_of_near {ι : Type} {L : Filter ι} [NeBot L] {f : ι → ℝ}
    (h : ∀ ε > 0, ∃ y, ∀ᶠ u in L, |f u - y| ≤ ε) : ∃ a, Tendsto f L (𝓝 a) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨y, hy⟩ := h (ε / 3) (by positivity)
  refine ⟨f '' {u | |f u - y| ≤ ε / 3}, image_mem_map hy, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have h1 : |f u - y| ≤ ε / 3 := hu
  have h2 : |f v - y| ≤ ε / 3 := hv
  rw [Real.dist_eq]
  have := abs_sub_le (f u) y (f v)
  rw [abs_sub_comm y] at this
  linarith

/-- The data near one ball. -/
structure Loc (p : Seed) (e : PlaneRay) (c : ℂ) (ρ l : ℝ) : Prop where
  gen : e.generated
  contX : Continuous e.X
  hq : 0 < p.q
  hρ : 0 < ρ
  before : ∀ u < l, closedBall c ρ ⊆ e.exterior u

variable {p : Seed} {c : ℂ} {ρ l : ℝ}

theorem Loc.lip (h : Loc p e c ρ l) {u : ℝ} (hu : closedBall c ρ ⊆ e.exterior u) :
    ∀ x ∈ ball c (ρ / 2), ∀ y ∈ ball c (ρ / 2), |e.extMean p u x - e.extMean p u y| ≤ lipA p / ρ * ‖x - y‖ :=
  fun _ hx _ hy => extMean_lip h.gen p h.hρ (ball_subset_closedBall.trans hu) hx hy

theorem Loc.const (h : Loc p e c ρ l) : 0 ≤ lipA p / ρ := div_nonneg (lipA_nonneg p) h.hρ.le

/-- A bump whose averages are uniformly close to the value at `z`. -/
theorem Loc.exists_bump (h : Loc p e c ρ l) {z : ℂ} (hz : z ∈ ball c (ρ / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : TIdx, tsupport (tests k : ℂ → ℝ) ⊆ ball c (ρ / 2) ∧ ∀ u, closedBall c ρ ⊆ e.exterior u →
      |e.extMean p u z - ∫ x, e.extMean p u x * tests k x| ≤ ε := by
  have hL := h.const
  obtain ⟨i, j, hj, hzb, hs⟩ := exists_ball_idx isOpen_ball hz (ε := ε / (2 * (lipA p / ρ) + 1)) (by positivity)
  refine ⟨.inl (i, j), by rw [show tests (.inl (i, j)) = bumpT i j from rfl, tsupport_bumpT]; exact hs, fun u hu => ?_⟩
  refine (bump_avg isOpen_ball hL (h.lip hu) hs
    (ball_subset_closedBall (ball_subset_ball (by linarith [rad_pos j]) hzb))).trans ?_
  rw [lt_div_iff₀ (by positivity)] at hj
  nlinarith [rad_pos j]

/-- **The exterior means converge at the last time of the ball.** -/
theorem Loc.exists_limit (h : Loc p e c ρ l) {x : TIdx → ℝ}
    (H : ∀ k, tsupport (tests k : ℂ → ℝ) ⊆ ball c (ρ / 2) →
      Tendsto (fun u => ∫ z, e.extMean p u z * tests k z) (𝓝[<] l) (𝓝 (x k))) :
    ∃ g : ℂ → ℝ, (∀ z ∈ ball c (ρ / 2), Tendsto (fun u => e.extMean p u z) (𝓝[<] l) (𝓝 (g z))) := by
  have h1 : ∀ z ∈ ball c (ρ / 2), ∃ a, Tendsto (fun u => e.extMean p u z) (𝓝[<] l) (𝓝 a) := fun z hz => by
    refine exists_lim_of_near fun ε hε => ?_
    obtain ⟨k, hk, hb⟩ := h.exists_bump hz (half_pos hε)
    refine ⟨x k, ?_⟩
    filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.1 (H k hk) (ε / 2) (half_pos hε)] with u hu h2
    have h3 := hb u (h.before u hu)
    rw [Real.dist_eq] at h2
    have := abs_sub_le (e.extMean p u z) (∫ x, e.extMean p u x * tests k x) (x k)
    linarith
  choose! g hg using h1
  exact ⟨g, hg⟩

variable {g : ℂ → ℝ}

theorem Loc.limit_lip (h : Loc p e c ρ l)
    (hg : ∀ z ∈ ball c (ρ / 2), Tendsto (fun u => e.extMean p u z) (𝓝[<] l) (𝓝 (g z))) :
    ∀ x ∈ ball c (ρ / 2), ∀ y ∈ ball c (ρ / 2), |g x - g y| ≤ lipA p / ρ * ‖x - y‖ := fun x hx y hy =>
  le_of_tendsto ((hg x hx).sub (hg y hy)).abs
    (eventually_nhdsWithin_of_forall fun u hu => h.lip (h.before u hu) x hx y hy)

theorem Loc.limit_cont (h : Loc p e c ρ l)
    (hg : ∀ z ∈ ball c (ρ / 2), Tendsto (fun u => e.extMean p u z) (𝓝[<] l) (𝓝 (g z))) :
    ContinuousOn g (ball c (ρ / 2)) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨lipA p / ρ, h.const⟩) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, dist_eq_norm]; exact h.limit_lip hg x hx y hy

/-- The tested means converge for every test. -/
theorem Loc.limit_test (h : Loc p e c ρ l)
    (hg : ∀ z ∈ ball c (ρ / 2), Tendsto (fun u => e.extMean p u z) (𝓝[<] l) (𝓝 (g z)))
    (ψ : Test ⟨ball c (ρ / 2), isOpen_ball⟩) :
    Tendsto (fun u => ∫ z, e.extMean p u z * ψ z) (𝓝[<] l) (𝓝 (∫ z, g z * ψ z)) := by
  have hc : c ∈ ball c (ρ / 2) := mem_ball_self (half_pos h.hρ)
  have hψ : Integrable (ψ : ℂ → ℝ) := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have h0 : ∀ z ∉ ball c (ρ / 2), ψ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_subset h)
  have hsub : ball c (ρ / 2) ⊆ closedBall c ρ := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [h.hρ]))
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (|g c| + 1 + lipA p / ρ * ρ) * ‖ψ z‖) ?_ ?_
    (hψ.norm.const_mul _) (.of_forall fun z => ?_)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (integrable_window ψ ((contOn_extMean h.gen p (W := ⟨e.exterior u, isOpen_exterior h.gen u⟩) subset_rfl).mono
      (hsub.trans (h.before u hu)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.1 (hg c hc) 1 one_pos] with u hu h1
    refine .of_forall fun z => ?_
    by_cases hz : z ∈ ball c (ρ / 2)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h2 := h.lip (h.before u hu) z hz c hc
      have h3 : ‖z - c‖ ≤ ρ := by rw [← dist_eq_norm]; exact hsub hz
      have h4 : lipA p / ρ * ‖z - c‖ ≤ lipA p / ρ * ρ := mul_le_mul_of_nonneg_left h3 h.const
      rw [Real.dist_eq] at h1
      have h5 := abs_sub_abs_le_abs_sub (e.extMean p u z) (e.extMean p u c)
      have h6 := abs_sub_abs_le_abs_sub (e.extMean p u c) (g c)
      rw [Real.norm_eq_abs]
      linarith
    · rw [h0 z hz, mul_zero, norm_zero, mul_zero]
  · by_cases hz : z ∈ ball c (ρ / 2)
    · exact (hg z hz).mul_const _
    · simp_rw [h0 z hz, mul_zero]; exact tendsto_const_nhds

/-- **The limit is harmonic.** -/
theorem Loc.limit_harm (h : Loc p e c ρ l)
    (hg : ∀ z ∈ ball c (ρ / 2), Tendsto (fun u => e.extMean p u z) (𝓝[<] l) (𝓝 (g z))) :
    Harmonic (ball c (ρ / 2)) g := by
  refine harmonic_of_weak isOpen_ball (h.limit_cont hg) fun ψ => ?_
  refine tendsto_nhds_unique (h.limit_test hg _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hsub : ball c (ρ / 2) ⊆ e.exterior u :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [h.hρ]))).trans (h.before u hu)
  exact (LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic isOpen_ball
    (fun z hz => extMean_harmonic h.gen p u z (hsub hz)) (LQGMetric.MarkovZB.zsTest ψ.2) ψ.2.2.2).symm

/-- **The exterior mean is continuous from the left.** -/
theorem Loc.left_cont (h : Loc p e c ρ l) (hl : closedBall c ρ ⊆ e.exterior l) {z : ℂ} (hz : z ∈ ball c (ρ / 2)) :
    Tendsto (fun u => e.extMean p u z) (𝓝[<] l) (𝓝 (e.extMean p l z)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk, hb⟩ := h.exists_bump hz (ε := ε / 4) (by positivity)
  have hs : tsupport (tests k : ℂ → ℝ) ⊆ e.exterior l :=
    hk.trans ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [h.hρ]))).trans hl)
  have h1 := tested_cont h.gen h.contX h.hq (l - 1) 1 (W := ⟨e.exterior l, isOpen_exterior h.gen l⟩)
    (by rw [show l - 1 + ((1 : ℝ≥0) : ℝ) = l by push_cast; ring]; exact subset_rfl) (toWin (tests k) hs)
  rw [show l - 1 + ((1 : ℝ≥0) : ℝ) = l by push_cast; ring] at h1
  have h2 : Tendsto (fun u => ∫ z, e.extMean p u z * tests k z) (𝓝[<] l) (𝓝 (∫ z, e.extMean p l z * tests k z)) := by
    refine (h1 l (right_mem_Icc.2 (by linarith))).mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsLT (show l - 1 < l by linarith)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.1 h2 (ε / 4) (by positivity)] with u hu h3
  have h4 := hb u (h.before u hu)
  have h5 := hb l hl
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_le] at h4 h5
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h3.1, h3.2]

/-- **The field near one ball.** -/
theorem local_mean (he : e.generated) (hX : Continuous e.X) (hq : 0 < p.q) {s t : ℝ} (hst : s < t) (hρ : 0 < ρ)
    (hB : closedBall c ρ ⊆ e.exterior s) (hd : Disjoint (closedBall c ρ) (e.trace t)) {W : Window} (F : Fld W)
    (hW : ball c (ρ / 2) ⊆ points W) {m : ℤ}
    (H : ∀ k (hk : tsupport (tests k : ℂ → ℝ) ⊆ points W), tsupport (tests k : ℂ → ℝ) ⊆ ball c (ρ / 2) →
      Near p e t m (closedBall c ρ) (tests k) (F (toWin (tests k) hk))) :
    (∀ z ∈ ball c (ρ / 2), z ∉ e.exterior t → Tendsto (fun u => e.extMean p u z) (𝓝[<] (e.loss z)) (𝓝 (e.mean p t z))) ∧
      Harmonic (ball c (ρ / 2)) (e.mean p t) ∧
      ∀ ψ : Test W, tsupport (ψ : ℂ → ℝ) ⊆ ball c (ρ / 2) → F ψ = (∫ z, e.mean p t z * ψ z) - m * p.r * mass ψ := by
  obtain ⟨l, hsl, hlt, hbef, hle, hdis⟩ := exists_last he hst hB hd
  have h : Loc p e c ρ l := ⟨he, hX, hq, hρ, hbef⟩
  have hsub : ball c (ρ / 2) ⊆ closedBall c ρ := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hc : c ∈ closedBall c ρ := mem_closedBall_self hρ.le
  have hH : ∀ k (hk : tsupport (tests k : ℂ → ℝ) ⊆ ball c (ρ / 2)),
      Tendsto (fun u => ∫ z, e.extMean p u z * tests k z) (𝓝[<] l)
        (𝓝 (F (toWin (tests k) (hk.trans hW)) + m * p.r * ∫ z, tests k z)) := fun k hk => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨u₀, hu₀, hBu, h1⟩ := H k (hk.trans hW) hk (ε / 2) (half_pos hε)
    have hul : u₀ < l := by
      refine (hle u₀ hu₀ hBu).lt_of_ne fun h' => ?_
      subst h'
      exact disjoint_left.1 (hdis hu₀) hc (hBu hc)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hul)] with u hu hu'
    have h2 := h1 u (le_of_lt hu') (lt_of_lt_of_le hu hlt) (hbef u hu)
    rw [Real.dist_eq, abs_sub_comm]
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ h2) (half_lt_self hε)
    congr 1; ring
  obtain ⟨g, hg⟩ := h.exists_limit (x := fun k => if hk : tsupport (tests k : ℂ → ℝ) ⊆ ball c (ρ / 2) then
    F (toWin (tests k) (hk.trans hW)) + m * p.r * ∫ z, tests k z else 0) fun k hk => by
      simp only [hk, dite_true]; exact hH k hk
  -- the bank mean is the limit
  have hmean : ∀ z ∈ ball c (ρ / 2), e.mean p t z = g z ∧ (z ∉ e.exterior t → e.loss z = l) := fun z hz => by
    by_cases hzt : z ∈ e.exterior t
    · have hBt := exterior_connect (convex_closedBall c ρ).isPreconnected hd (hsub hz) hzt
      have hl : l = t := hlt.eq_of_not_lt fun h' =>
        disjoint_left.1 (hdis h') hc (exterior_anti e h'.le (hBt hc))
      refine ⟨?_, fun h' => absurd hzt h'⟩
      have h1 : e.mean p t z = e.extMean p t z := by unfold PlaneRay.mean; exact ite_eq_left hzt
      rw [h1, ← hl]
      exact tendsto_nhds_unique (h.left_cont (hl ▸ hBt) hz) (hg z hz)
    · have hloss : e.loss z = l := by
        refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨s, hB (hsub hz)⟩ (fun u hu => ?_) fun w hw => ?_
        · have hut : u < t := lt_of_not_ge fun h' => hzt (exterior_anti e h' hu)
          exact hle u hut (exterior_connect (convex_closedBall c ρ).isPreconnected
            (hd.mono_right (trace_mono e hut.le)) (hsub hz) hu)
        · exact ⟨(w + l) / 2, hbef _ (by linarith) (hsub hz), by linarith⟩
      refine ⟨?_, fun _ => hloss⟩
      have h1 : e.mean p t z = limUnder (𝓝[<] (e.loss z)) fun u => e.extMean p u z := by
        unfold PlaneRay.mean; exact ite_eq_right hzt
      rw [h1, hloss]
      exact (hg z hz).limUnder_eq
  have hEq : EqOn (e.mean p t) g (ball c (ρ / 2)) := fun z hz => (hmean z hz).1
  refine ⟨fun z hz hzt => ?_, fun z hz => ?_, fun ψ hψ => ?_⟩
  · rw [(hmean z hz).1, (hmean z hz).2 hzt]; exact hg z hz
  · exact (InnerProductSpace.harmonicAt_congr_nhds (eventually_of_mem (isOpen_ball.mem_nhds hz) hEq)).2 (h.limit_harm hg z hz)
  · let V : Window := ⟨ball c (ρ / 2), isOpen_ball⟩
    have hVW : V ≤ W := hW
    have hl : LocallyIntegrableOn g (points V) := (h.limit_cont hg).locallyIntegrableOn isOpen_ball.measurableSet
    have h1 : ∀ χ : Test V, restrictField V F χ + m * p.r * mass χ = regular V g χ := by
      have hm : Continuous fun χ : Test V => mass χ := by
        have : (fun χ : Test V => mass χ) = fun χ => regular V (fun _ => 1) χ := by
          funext χ
          rw [N25_2.regular_apply (locallyIntegrableOn_const _)]
          simp [mass]
        rw [this]; exact (regular V fun _ => 1).continuous
      refine eq_of_tests ((restrictField V F).continuous.add (hm.const_mul _)) (regular V g).continuous fun k hk => ?_
      rw [N25_2.regular_apply hl, restrict_eval hVW F (toWin (tests k) hk) (toWin (tests k) (hk.trans hW)) rfl]
      exact tendsto_nhds_unique (hH k hk) (h.limit_test hg (toWin (tests k) hk))
    obtain ⟨χ, hχ⟩ := exists_test_window (W := V) ψ hψ
    have h2 := h1 χ
    rw [N25_2.regular_apply hl, restrict_eval hVW F χ ψ hχ.symm] at h2
    have h3 : mass χ = mass ψ := by show ∫ z, χ z = ∫ z, ψ z; rw [hχ]
    have h4 : ∫ z, e.mean p t z * ψ z = ∫ z, g z * χ z := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      show e.mean p t z * ψ z = g z * χ z
      rw [hχ]
      by_cases hz : z ∈ ball c (ρ / 2)
      · rw [hEq hz]
      · rw [show ψ z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (hψ h), mul_zero, mul_zero]
    rw [h4, ← h2, h3]; ring

end IGBlueprint.Lib.N21_2Fin

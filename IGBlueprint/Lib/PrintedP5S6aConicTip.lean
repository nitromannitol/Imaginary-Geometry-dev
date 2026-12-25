import IGBlueprint.Lib.PrintedP5S6aConicFresh

/-! At a preimage on the circle of a point of a simple fresh arc, the logarithm of the chart which
vanishes at the centre, less the angle, is the imaginary part of the tip logarithm of the ray. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedP5

open Set Filter Topology Metric Complex
open scoped Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

/-- **The angle of a traced point is the lifted argument of the ray.** -/
theorem tip_angle {arc : ℝ → ℂ} {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {e : PlaneRay} {T : ℝ} {q : ℂ}
    (he : ArcRay e T q arc x ρ) (u t₀ : ℝ) (hut : u < t₀) (ht₀ : t₀ < T)
    (hiu : InjOn e.η (Icc u T)) (hfresh : Disjoint (e.η '' Ioc u T) (e.trace u))
    (hne : ∀ t ≤ T, e.η t ≠ 0) (hl : ContinuousOn e.tipLog (Iic T)) (hx : e.η t₀ + q = x)
    (N : ℂ → ℂ) (hNd : DifferentiableOn ℂ N (ball 0 1)) (hN0 : N 0 = 0)
    (hNe : ∀ v ∈ (puncDisc : Set ℂ), Complex.exp (N v) = v * F (e.trace T) v / Real.exp T)
    (r : ℝ) (hr : r ∈ Ioo (-(e.U T + e.X T)) (-(e.U T + e.X T) + 2 * π))
    (hFr : F (e.trace T) (cis r) = e.η t₀) :
    (cN N (cis r)).im - r = (e.tipLog t₀).im := by
  have h2π : 0 < 2 * π := by positivity
  have hxq : x - q = e.η t₀ := by rw [← hx, add_sub_cancel_right]
  have hxq0 : x - q ≠ 0 := by rw [hxq]; exact hne _ ht₀.le
  set ρ' := min ρ (‖x - q‖ / 2) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (half_pos (norm_pos_iff.2 hxq0))
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have he' : ArcRay e T q arc x ρ' := ⟨he.1, he.2.1,
    fun z hz => he.2.2.1 z (closedBall_subset_closedBall hρ'ρ hz),
    fun z hz => he.2.2.2 z ⟨ball_subset_ball hρ'ρ hz.1, hz.2⟩⟩
  have hg := he.1.1
  set K := e.trace T with hKdef
  have hK : Hull K := hull_trace hg le_rfl
  obtain ⟨-, hex, hjc⟩ := Hull.ray_eq (e := e) (K := K) (by rw [capOf_trace hg le_rfl])
  rw [capOf_trace hg le_rfl] at hex hjc
  have hcap : capOf K = T := capOf_trace hg le_rfl
  -- a branch of the argument with the value of the ray
  have hqfar : q ∉ closedBall x ρ' := by
    rw [mem_closedBall, dist_comm, dist_eq_norm, not_le]
    exact (min_le_right _ _).trans_lt (half_lt_self (norm_pos_iff.2 hxq0))
  obtain ⟨θ₁, hθ₁, hθ₁a⟩ := exists_arg_ball hρ'0 hqfar
  have htip : Complex.exp (e.tipLog t₀) = x - q := by
    rw [hxq]
    exact IGBlueprint.Lib.N29_1.exp_tipLog (hg.2.2.2 t₀ ht₀.le).2.1 (hne _ ht₀.le)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (e.tipLog t₀).im = θ₁ x + n * (2 * π) := by
    have h3 := (hθ₁a x (mem_ball_self hρ'0)).2
    have h4 : Complex.exp (e.tipLog t₀) =
        Complex.exp ((Real.log ‖x - q‖ : ℂ) + (θ₁ x : ℂ) * I) := by
      rw [htip, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hxq0)]
      exact h3
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    refine ⟨n, ?_⟩
    have h5 := congrArg Complex.im hn
    simpa using h5
  set θ : ℂ → ℝ := fun z => θ₁ z + n * (2 * π) with hθdef
  have hθ : ContinuousOn θ (ball x ρ') := hθ₁.add continuousOn_const
  have hθa : ∀ z ∈ ball x ρ', ArgOf (θ z) (z - q) := fun z hz => by
    refine ⟨(hθ₁a z hz).1, ?_⟩
    have h1 : cis (θ z) = cis (θ₁ z) := cis_add_int _ n
    rw [h1]
    exact (hθ₁a z hz).2
  have hθx : θ x = (e.tipLog t₀).im := by rw [hn]
  obtain ⟨δ, hδ, h⟩ := conic_diff_arc 1 1 0 one_pos arc x ρ' hρ'0 e T q he' u t₀ hut ht₀ hiu
    hfresh hne hl hx θ hθ hθa hθx
  have hxarc : x ∈ arc '' Icc 0 1 := by
    refine he'.2.2.1 x (mem_closedBall_self hρ'0.le) ?_
    rw [hxq]
    exact mem_insert_of_mem _ (mem_image_of_mem _ ht₀.le)
  have h1 := h x ⟨hxarc, mem_ball_self hδ.1⟩
  -- the approach from the side of `cis r`
  have hinK : ∀ z ∈ arc '' Icc 0 1, z - q ∈ K := by
    obtain ⟨-, ⟨u₁, t₁, -, htT, -, -, -, himg⟩, -, -⟩ := he
    intro z hz
    rw [← himg] at hz
    obtain ⟨σ, hσ, rfl⟩ := hz
    rw [add_sub_cancel_right]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (hσ.2.trans htT))
  have hsubc : (puncDisc : Set ℂ) ⊆ closedBall (0 : ℂ) 1 \ {0} := fun v hv =>
    ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hv).1.le, (mem_punc.1 hv).2⟩
  have hcm : cis r ∈ closedBall (0 : ℂ) 1 \ {0} :=
    ⟨mem_closedBall_zero_iff.2 (norm_cis' r).le,
      norm_ne_zero_iff.1 (by rw [norm_cis']; exact one_ne_zero)⟩
  have hne' := neBot_punc (norm_cis' r)
  set l : Filter ℂ := 𝓝[(puncDisc : Set ℂ)] cis r with hldef
  have hlp : ∀ᶠ w in l, w ∈ (puncDisc : Set ℂ) := self_mem_nhdsWithin
  have hFt : Tendsto (F K) l (𝓝 (e.η t₀)) := by
    rw [← hFr]
    exact (ContinuousWithinAt.mono (hK.F_cont _ hcm) hsubc).tendsto
  have hzt : Tendsto (fun w => F K w + q) l (𝓝 x) := by
    rw [← hx]
    exact hFt.add_const q
  have hzS : ∀ᶠ w in l, F K w + q ∈ ball x δ \ arc '' Icc 0 1 := by
    filter_upwards [hzt.eventually (ball_mem_nhds x hδ.1), hlp] with w h2 hw
    refine ⟨h2, fun h3 => ?_⟩
    have h4 := hinK _ h3
    rw [add_sub_cancel_right] at h4
    exact Hull.ext_disjoint (hK.F_mem hw) h4
  have h2 := h1.comp (tendsto_nhdsWithin_iff.2 ⟨hzt, hzS⟩)
  -- the formula in the exterior
  obtain ⟨hQd, hQt, hQe⟩ := IGBlueprint.Lib.N21_3.extLog_Q_spec (e := e) (s := T)
    (hg.2.2.2 T le_rfl).2.1.1
  set Q := e.extLog T (fun x => x * e.jCoord T x / Real.exp T) with hQ
  have hmapsE : MapsTo (F K) (puncDisc : Set ℂ) (e.exterior T) := fun v hv => by
    rw [hex]; exact hK.F_mem hv
  have hj : ∀ v ∈ (puncDisc : Set ℂ), e.jCoord T (F K v) = v := fun v hv => by
    rw [hjc]; exact hK.J_F hv
  have hsub : (puncDisc : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (mem_punc.1 hz).1
  have hNc : ContinuousOn N (puncDisc : Set ℂ) := hNd.continuousOn.mono hsub
  have hQN : ∀ v ∈ (puncDisc : Set ℂ), Q (F K v) = N v := by
    set M : ℂ → ℂ := fun v => Q (F K v) - N v with hM
    have hMc : ContinuousOn M (puncDisc : Set ℂ) :=
      (hQd.continuousOn.comp hK.F_diff.continuousOn hmapsE).sub hNc
    have hM1 : ∀ v ∈ (puncDisc : Set ℂ), Complex.exp (M v) = 1 := by
      intro v hv
      have h3 : Complex.exp (Q (F K v)) = Complex.exp (N v) := by
        rw [hQe _ (hmapsE hv), hj v hv, hNe v hv, mul_comm (F K v)]
      simp only [hM]
      rw [Complex.exp_sub, h3, div_self (Complex.exp_ne_zero _)]
    have hMt : Tendsto M (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
      have hN' : Tendsto N (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
        have := (hNd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto
        rw [hN0] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using (hQt.comp (tendsto_F_zero hK)).sub hN'
    have hne0 : (𝓝[(puncDisc : Set ℂ)] (0 : ℂ)).NeBot := by
      rw [nhds_punc]; infer_instance
    intro v hv
    have h3 : Tendsto M (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 (M v)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact const_of_exp_eq_one isPreconnected_punc hMc hM1 hv hz
    exact sub_eq_zero.1 (tendsto_nhds_unique h3 hMt)
  set V : ℝ := -(e.U T + e.X T) with hV
  have hrV : r - V ∈ Ioo 0 (2 * π) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmul : cis r * cis (-V) = cis (r - V) := cis_mul_cis_neg r V
  have hne1 : cis (r - V) ≠ 1 := by
    intro h3
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1
      (show Complex.exp (((r - V : ℝ) : ℂ) * I) = 1 from h3)
    have h4 : r - V = m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have h5 : (0 : ℝ) < m := by
      by_contra h6
      have := hrV.1
      rw [h4] at this
      exact absurd this (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h6) h2π.le))
    have h7 : (m : ℝ) < 1 := by
      by_contra h8
      have := hrV.2
      rw [h4] at this
      exact absurd this (not_lt.2 (le_mul_of_one_le_left h2π.le (not_lt.1 h8)))
    have h9 : (0 : ℤ) < m := by exact_mod_cast h5
    have h10 : m < 1 := by exact_mod_cast h7
    omega
  have hfl : ⌊(r - V) / (2 * π)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg hrV.1.le h2π.le, (div_lt_one h2π).2 hrV.2⟩
  have harg : (1 - cis r * cis (-V)).arg = (r - V - π) / 2 := by
    rw [hmul, arg_one_sub_cis hne1, hfl, Int.cast_zero, mul_zero, sub_zero]
  have hF0 : F K (cis r) ≠ 0 := by rw [hFr]; exact hne _ ht₀.le
  have hNe' : ∀ v ∈ (puncDisc : Set ℂ),
      Complex.exp (N v) = v * (F K v - 0) / Real.exp (capOf K) := fun v hv => by
    rw [sub_zero, hcap]
    exact hNe v hv
  have hbv := exists_boundary_N hK hNc hNe' (norm_cis' r) hF0
  set Φ : ℂ × ℂ → ℝ := fun p => -π - V - 2 * (1 - p.1 * cis (-V)).arg + p.2.im with hΦ
  have hform : ∀ w ∈ (puncDisc : Set ℂ),
      e.mean (Seed.flow 1 1 0) T (F K w + q - q) - e.mean (Seed.flow 1 0 0) T (F K w + q - q)
          - 1 * θ (F K w + q) - 0 * Real.log ‖F K w + q - q‖ =
        Φ (w, N w) - θ (F K w + q) := by
    intro w hw
    rw [add_sub_cancel_right]
    have hzK : F K w ∈ ext K := hK.F_mem hw
    have hzE : F K w ∈ e.exterior T := by rw [hex]; exact hzK
    have h3 := conic_sub_ordinary (α := 1) (β := 0) one_pos (e := e) (T := T) (w := F K w) (y := w)
      hQ hzE (by rw [hj w hw])
    rw [h3, hQN w hw]
    simp only [hΦ, hV]
    ring
  have h3 : Tendsto (fun w => Φ (w, N w) - θ (F K w + q)) l (𝓝 0) :=
    h2.congr' (hlp.mono fun w hw => hform w hw)
  have h4 : Tendsto (fun w => Φ (w, N w) - θ (F K w + q)) l
      (𝓝 (Φ (cis r, cN N (cis r)) - θ x)) := by
    refine Tendsto.sub ?_
      ((hθ.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ'0))).tendsto.comp hzt)
    have hid : Tendsto (fun w : ℂ => w) l (𝓝 (cis r)) := tendsto_id'.2 nhdsWithin_le_nhds
    have hslit : 1 - cis r * cis (-V) ∈ slitPlane :=
      one_sub_mem_slit (by rw [norm_mul, norm_cis', norm_cis', mul_one]) (by rw [hmul]; exact hne1)
    have h5 : Tendsto (fun w => (1 - w * cis (-V)).arg) l (𝓝 (1 - cis r * cis (-V)).arg) :=
      (continuousAt_arg hslit).tendsto.comp ((hid.mul_const _).const_sub 1)
    exact (tendsto_const_nhds.sub (h5.const_mul 2)).add
      ((Complex.continuous_im.tendsto _).comp hbv.2.1)
  have h5 := tendsto_nhds_unique h4 h3
  simp only [hΦ, harg] at h5
  rw [← hθx]
  linarith

end IGBlueprint.PrintedP5

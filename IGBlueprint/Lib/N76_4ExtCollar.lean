import IGBlueprint.Lib.N30_1FinKoebeRiemann

/-! Node 76.4: the exterior Riemann map sends a thin collar of the circle into a given
neighbourhood of the compact set. This turns a transition along a loop which is not round into one
on a round annulus, as sewing needs it. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Bornology
open IGBlueprint.Lib.N30_1FinKoebe

namespace IGBlueprint.Lib.N76_4

/-- The exterior of a closed disk is preconnected. -/
theorem isPreconnected_norm_gt (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z - c‖} := by
  have e : {z : ℂ | r < ‖z - c‖} =
      (fun p : ℝ × ℝ => c + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi r ×ˢ univ) := by
    ext z
    constructor
    · intro h
      refine ⟨(‖z - c‖, (z - c).arg), ⟨h, trivial⟩, ?_⟩
      simp only [Complex.norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have h0 : 0 ≤ t := hr.trans (le_of_lt ht)
      simpa [abs_of_nonneg h0] using ht
  rw [e]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- **The collar.** An exterior map of `K` sends the points near its circle into any given
neighbourhood of `K`. -/
theorem exists_collar {K V : Set ℂ} {c : ℂ} {r : ℝ} {g : ℂ → ℂ} (hr : 0 < r)
    (hg : Uni (closedBall c r) g) (hbij : BijOn g (closedBall c r)ᶜ Kᶜ) (hV : IsOpen V)
    (hKV : K ⊆ V) :
    ∃ ε > 0, ∀ z : ℂ, r < ‖z - c‖ → ‖z - c‖ < r + ε → g z ∈ V := by
  have hmem : ∀ z : ℂ, z ∈ (closedBall c r)ᶜ ↔ r < ‖z - c‖ := fun z => by
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
  have hO : IsOpen (closedBall c r)ᶜ := isClosed_closedBall.isOpen_compl
  have han : AnalyticOnNhd ℂ g (closedBall c r)ᶜ := hg.diff.analyticOnNhd hO
  have hcont : ∀ z : ℂ, r < ‖z - c‖ → ContinuousAt g z := fun z hz =>
    (han z ((hmem z).2 hz)).continuousAt
  have hopen : ∀ z : ℂ, r < ‖z - c‖ → ∀ δ > 0, ball z δ ⊆ (closedBall c r)ᶜ →
      IsOpen (g '' ball z δ) := by
    intro z _ δ hδ hsub
    rcases (han.mono hsub).is_constant_or_isOpen (convex_ball z δ).isPreconnected with ⟨w, hw⟩ | h
    · exfalso
      have h1 : z + (δ / 2 : ℝ) ∈ ball z δ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      have h2 := hg.inj (hsub h1) (hsub (mem_ball_self hδ)) (by rw [hw _ h1, hw _ (mem_ball_self
          hδ)])
      have h3 : ((δ / 2 : ℝ) : ℂ) = 0 := by
        simpa using h2
      exact (half_pos hδ).ne' (by exact_mod_cast h3)
    · exact h _ Subset.rfl isOpen_ball
  obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
    (hg.inf.eventually (ball_mem_nhds (0 : ℂ) one_pos))
  set R := max (M + ‖c‖) r + 1 with hR
  have hRr : r < R := (le_max_right (M + ‖c‖) r).trans_lt (lt_add_one _)
  have hclose : ∀ z : ℂ, R ≤ ‖z - c‖ → ‖g z - z‖ < 1 := by
    intro z hz
    have h1 := norm_sub_le z c
    have h2 := le_max_left (M + ‖c‖) r
    have h3 : M ≤ ‖z‖ := by linarith
    simpa using hM h3
  set S : Set ℂ := {z | R ≤ ‖z - c‖} with hS
  have hSc : IsClosed (g '' S) := by
    refine IsSeqClosed.isClosed fun w w0 hw hlim => ?_
    choose z hzS hzw using hw
    have hb : IsBounded (range z) := by
      obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto w hlim).exists_norm_le
      refine (isBounded_iff_forall_norm_le).2 ⟨C + 1, ?_⟩
      rintro _ ⟨n, rfl⟩
      have h1 := hclose _ (hzS n)
      rw [hzw n, norm_sub_rev] at h1
      have h2 := norm_le_norm_add_norm_sub' (z n) (w n)
      have h3 := hC (w n) (mem_range_self n)
      linarith
    obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded hb fun n => mem_range_self n
    have haS : a ∈ S := (isClosed_le continuous_const (continuous_id.sub
        continuous_const).norm).mem_of_tendsto
      ha (Eventually.of_forall fun n => hzS (φ n))
    refine ⟨a, haS, tendsto_nhds_unique ((hcont a (hRr.trans_le haS)).tendsto.comp ha) ?_⟩
    exact (hlim.comp hφ.tendsto_atTop).congr fun n => (hzw (φ n)).symm
  set W : Set ℂ := {w | R + 1 < ‖w - c‖} with hW
  have hfar : ∀ z : ℂ, R < ‖z - c‖ → IsOpen (g '' {z : ℂ | R < ‖z - c‖}) := by
    intro _ _
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    have hopenS : IsOpen {z : ℂ | R < ‖z - c‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hopenS x hx
    have hsub' : ball x δ ⊆ (closedBall c r)ᶜ := fun y hy => (hmem y).2 (hRr.trans (hsub hy))
    exact mem_of_superset ((hopen x (hRr.trans hx) δ hδ hsub').mem_nhds
      (mem_image_of_mem g (mem_ball_self hδ))) (image_mono hsub)
  have hWS : W ∩ g '' S = W ∩ g '' {z : ℂ | R < ‖z - c‖} := by
    refine Subset.antisymm ?_ (inter_subset_inter_right _ (image_mono fun z (hz : R < ‖z - c‖) =>
      le_of_lt hz))
    rintro w ⟨hw, x, hx, rfl⟩
    refine ⟨hw, x, show R < ‖x - c‖ from lt_of_le_of_ne hx fun h => ?_, rfl⟩
    have h1 := hclose x hx
    have h2 := norm_sub_le_norm_sub_add_norm_sub (g x) x c
    have h3 : R + 1 < ‖g x - c‖ := hw
    linarith
  have hz0 : ‖(c + (R + 3 : ℝ)) - c‖ = R + 3 := by
    have : 0 ≤ R + 3 := by linarith
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this]
  have hcover : W ⊆ g '' S := by
    have hWc : IsPreconnected W := isPreconnected_norm_gt c (by linarith)
    have hWo : IsOpen W := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hR3 : R < ‖(c + (R + 3 : ℝ)) - c‖ := by
      rw [hz0]
      linarith
    have h1 : g (c + (R + 3 : ℝ)) ∈ W ∩ g '' S := by
      refine ⟨?_, mem_image_of_mem g (show R ≤ ‖(c + (R + 3 : ℝ)) - c‖ from hR3.le)⟩
      have h2 := hclose _ hR3.le
      rw [norm_sub_rev] at h2
      have h3 := norm_sub_le_norm_sub_add_norm_sub (c + (R + 3 : ℝ)) (g (c + (R + 3 : ℝ))) c
      rw [hz0] at h3
      change R + 1 < ‖g (c + (R + 3 : ℝ)) - c‖
      linarith
    intro w hw
    by_contra hn
    have h2 := hWc _ _ (hfar _ hR3) hSc.isOpen_compl (fun y hy => by
        by_cases h : y ∈ g '' S
        · exact Or.inl (hWS.subset ⟨hy, h⟩).2
        · exact Or.inr h)
      ⟨_, h1.1, (hWS.subset h1).2⟩ ⟨w, hw, hn⟩
    obtain ⟨y, -, h3, h4⟩ := h2
    exact h4 (image_mono (fun z (hz : R < ‖z - c‖) => le_of_lt hz) h3)
  have hbd : ∀ z : ℂ, r < ‖z - c‖ → ‖z - c‖ < R → g z ∈ closedBall c (R + 1) := by
    intro z hz hzR
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    obtain ⟨x, hx, he⟩ := hcover (not_le.1 h)
    have := hg.inj ((hmem x).2 (hRr.trans_le hx)) ((hmem z).2 hz) he
    rw [this] at hx
    exact absurd hzR (not_lt.2 hx)
  by_contra h
  push Not at h
  choose z hz1 hz2 hzV using fun n : ℕ => h (min (1 / ((n : ℝ) + 1)) (R - r))
    (lt_min (by positivity) (sub_pos.2 hRr))
  have hzr : Tendsto (fun n => ‖z n - c‖) atTop (𝓝 r) := by
    have hu : Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (hz1 n).le) (fun n => ?_)
    exact ((hz2 n).trans_le (add_le_add_right (min_le_left _ _) r)).le
  have hgb : ∀ n, g (z n) ∈ closedBall c (R + 1) := fun n => by
    refine hbd _ (hz1 n) ?_
    have h1 := (hz2 n).trans_le (add_le_add_right (min_le_right (1 / ((n : ℝ) + 1)) (R - r)) r)
    linarith
  obtain ⟨w, -, φ, hφ, hlim⟩ := (isCompact_closedBall c (R + 1)).tendsto_subseq hgb
  have hwV : w ∉ V := fun hw => by
    obtain ⟨n, hn⟩ := (hlim.eventually (hV.mem_nhds hw)).exists
    exact hzV _ hn
  obtain ⟨a, ha, haw⟩ := hbij.surjOn (show w ∈ Kᶜ from fun hw => hwV (hKV hw))
  have har : r < ‖a - c‖ := (hmem a).1 ha
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, δ < ‖a - c‖ - r :=
    ⟨(‖a - c‖ - r) / 2, by linarith, by linarith⟩
  have hsub' : ball a δ ⊆ (closedBall c r)ᶜ := by
    intro y hy
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have h1 := norm_sub_le_norm_sub_add_norm_sub a y c
    exact (hmem y).2 (by linarith)
  have hev : ∀ᶠ n in atTop, ‖a - c‖ - δ ≤ ‖z (φ n) - c‖ := by
    have h1 : g '' ball a δ ∈ 𝓝 w :=
      haw ▸ (hopen a har δ hδ hsub').mem_nhds (mem_image_of_mem g (mem_ball_self hδ))
    filter_upwards [hlim.eventually_mem h1] with n hn
    obtain ⟨y, hy, he⟩ := hn
    have := hg.inj (hsub' hy) ((hmem _).2 (hz1 (φ n))) he
    rw [this, mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have h2 := norm_sub_le_norm_sub_add_norm_sub a (z (φ n)) c
    linarith
  have h1 := ge_of_tendsto (hzr.comp hφ.tendsto_atTop) hev
  linarith

/-- A transition `ψ` on the outer side of `K`, read through the exterior map of `K`, is holomorphic
and injective on a round annulus about the unit circle. -/
theorem exists_annulus {K V : Set ℂ} {c : ℂ} {r : ℝ} {g ψ : ℂ → ℂ} (hr : 0 < r)
    (hg : Uni (closedBall c r) g) (hbij : BijOn g (closedBall c r)ᶜ Kᶜ) (hV : IsOpen V)
    (hKV : K ⊆ V) (hψ : DifferentiableOn ℂ ψ (V \ K)) (hinj : InjOn ψ (V \ K)) :
    ∃ ρ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ r < ρ * a ∧
      (∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → g (c + ρ * z) ∈ V \ K) ∧
      DifferentiableOn ℂ (fun z => ψ (g (c + ρ * z))) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∧
      InjOn (fun z => ψ (g (c + ρ * z))) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  obtain ⟨ε, hε, hcol⟩ := exists_collar hr hg hbij hV hKV
  have hρ : 0 < r + ε / 2 := by positivity
  set ρ := r + ε / 2 with hρd
  set a := (r + ε / 4) / ρ with had
  set b := (r + 3 * ε / 4) / ρ with hbd
  have hρa : ρ * a = r + ε / 4 := mul_div_cancel₀ _ hρ.ne'
  have hρb : ρ * b = r + 3 * ε / 4 := mul_div_cancel₀ _ hρ.ne'
  have hn : ∀ z : ℂ, ‖(c + ρ * z) - c‖ = ρ * ‖z‖ := fun z => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hin : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → r < ‖(c + ρ * z) - c‖ ∧ ‖(c + ρ * z) - c‖ < r + ε := by
    intro z h1 h2
    rw [hn]
    have h3 := mul_lt_mul_of_pos_left h1 hρ
    have h4 := mul_lt_mul_of_pos_left h2 hρ
    rw [hρa] at h3
    rw [hρb] at h4
    constructor <;> linarith
  have hmem : ∀ z : ℂ, r < ‖z - c‖ → z ∈ (closedBall c r)ᶜ := fun z h => by
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
    exact h
  have hmaps : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → g (c + ρ * z) ∈ V \ K := fun z h1 h2 =>
    ⟨hcol _ (hin z h1 h2).1 (hin z h1 h2).2, hbij.mapsTo (hmem _ (hin z h1 h2).1)⟩
  refine ⟨ρ, a, b, div_pos (by linarith) hρ, (div_lt_one hρ).2 (by linarith),
    (one_lt_div hρ).2 (by linarith), by linarith, hmaps, ?_, ?_⟩
  · have hl : DifferentiableOn ℂ (fun z : ℂ => c + ρ * z) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
      ((differentiable_id.const_mul (ρ : ℂ)).const_add c).differentiableOn
    exact hψ.comp (hg.diff.comp hl fun z hz => hmem _ (hin z hz.1 hz.2).1)
      fun z hz => hmaps z hz.1 hz.2
  · intro x hx y hy h
    have h1 := hinj (hmaps x hx.1 hx.2) (hmaps y hy.1 hy.2) h
    have h2 := hg.inj (hmem _ (hin x hx.1 hx.2).1) (hmem _ (hin y hy.1 hy.2).1) h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (add_left_cancel h2)

end IGBlueprint.Lib.N76_4

import IGBlueprint.Lib.LbMeanC
import IGBlueprint.Lib.LbFinB

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Bounded mean delays (second half of `LevelBounds`)

On the good event, the delay of the gap to a level `b` is at most the `liminf` of the localizing
times `σ_N` with level `b_N → b` from the starting side, localization `N` and horizon `N`
(`delay_le_liminf`). By Fatou and `lintegral_sigL_le` the mean delay is at most `Osc / g₀`,
uniformly in the start, the level and `w`, when `ρ < avoid q` (`levelBounds_mean`). -/

namespace IGBlueprint.Lib.LbHit

open InteractingSLE IGBlueprint.Lib.LbMean

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

namespace LbHyp

variable (hH : LbHyp 𝓗 P κ m e x X B G)
include hH

theorem measurable_sigL (s b2 n : ℝ) (T : ℝ≥0) :
    Measurable fun ω => (sigL X B G s b2 n T ω : ℝ≥0∞) := by
  have hσ := hH.isStoppingTime_sigL s b2 n T
  have hm : Measurable fun ω => sigL X B G s b2 n T ω := by
    refine measurable_of_Iic fun i => ?_
    have := 𝓗.le i _ (hσ i)
    convert this using 1
    ext ω
    simp only [mem_preimage, mem_Iic, mem_setOf_eq, WithTop.coe_le_coe]
  exact measurable_coe_nnreal_ennreal.comp hm

theorem Ic_mono {ω : Ω} (hω : ω ∈ G) {t T : ℝ≥0} (ht : t ≤ T) : Ic X t ω ≤ Ic X T ω :=
  intervalIntegral.integral_mono_interval le_rfl t.coe_nonneg (NNReal.coe_le_coe.2 ht)
    (ae_of_all _ fun u => abs_nonneg _) (hH.intervalIntegrable_cot hω T T.coe_nonneg).abs

/-- **The delay is at most the `liminf` of the localizing times.** -/
theorem delay_le_liminf {s b : ℝ} (hs : s = 1 ∨ s = -1) (bN : ℕ → ℝ)
    (hbN : ∀ y, s * (y - b) < 0 → ∀ᶠ N in atTop, s * (y - bN N) < 0) {ω : Ω} (hω : ω ∈ G)
    (hxb : s * (x - b) < 0) :
    delay (fun t => X t ω) b ≤
      liminf (fun N : ℕ => (sigL X B G s (bN N) N (N : ℝ≥0) ω : ℝ≥0∞)) atTop := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hX0 := hH.X_zero hω
  have hfc : Continuous fun v : ℝ≥0 => s * (X v ω - b) :=
    continuous_const.mul ((hH.hXc ω).sub continuous_const)
  refine ENNReal.le_of_forall_nnreal_lt fun c hc => ?_
  have hne : ∀ u ≤ c, X u ω ≠ b := fun u hu heq => by
    have h1 := IGBlueprint.Lib.LbFin.delay_le (X := fun t => X t ω) heq
    have h2 : ((u : ℝ≥0) : ℝ≥0∞) ≤ c := ENNReal.coe_le_coe.2 hu
    exact absurd (lt_of_lt_of_le hc (h1.trans h2)) (lt_irrefl _)
  have hneg : ∀ u ≤ c, s * (X u ω - b) < 0 := by
    intro u hu
    by_contra hpos
    push_neg at hpos
    have hmem : (0 : ℝ) ∈ Icc (s * (X 0 ω - b)) (s * (X u ω - b)) :=
      ⟨by rw [hX0]; exact hxb.le, hpos⟩
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc zero_le hfc.continuousOn hmem
    have hvb : X v ω = b := by
      rcases mul_eq_zero.1 hv0 with h | h
      · exact absurd h hs0
      · linarith
    exact hne v (hv.2.trans hu) hvb
  obtain ⟨u0, hu0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := c)).exists_isMaxOn
    (nonempty_Icc.2 zero_le) hfc.continuousOn
  have hu0neg := hneg u0 hu0.2
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := c)).exists_bound_of_continuousOn
    (hH.hBc ω).continuousOn
  have hev1 := hbN _ hu0neg
  have hev2 : ∀ᶠ N : ℕ in atTop, max (max R (Ic X c ω)) (c : ℝ) < N :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop _
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hev1, hev2] with N hN1 hN2
  rw [ENNReal.coe_le_coe]
  by_contra hlt
  push_neg at hlt
  have hcN : c ≤ (N : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    linarith [le_max_right (max R (Ic X c ω)) (c : ℝ)]
  simp only [sigL, hω, if_true] at hlt
  obtain ⟨j, hj, hjs⟩ := (hittingBtwn_lt_iff c hcN).1 hlt
  have hjc : j ≤ c := hj.2.le
  simp only [phiL, hω, if_true, mem_Ici, le_max_iff] at hjs
  rcases hjs with h1 | h1 | h1
  · have hm := hmax (show j ∈ Icc 0 c from ⟨zero_le, hjc⟩)
    simp only [mem_setOf_eq] at hm
    have : s * (X j ω - bN N) = s * (X j ω - b) + s * (b - bN N) := by ring
    have : s * (X u0 ω - bN N) = s * (X u0 ω - b) + s * (b - bN N) := by ring
    linarith
  · have := hR j ⟨zero_le, hjc⟩
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left R (Ic X c ω), le_max_left (max R (Ic X c ω)) (c : ℝ)]
  · have := hH.Ic_mono hω hjc
    linarith [le_max_right R (Ic X c ω), le_max_left (max R (Ic X c ω)) (c : ℝ)]

end LbHyp

end IGBlueprint.Lib.LbHit

namespace IGBlueprint.Lib.LbFin

open IGBlueprint IGBlueprint.Lib.LbHit IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
  IGBlueprint.Lib.OneUnique IGBlueprint.Lib.LbMean InteractingSLE

theorem eventually_one_div_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine eventually_atTop.2 ⟨n, fun N hN => lt_of_le_of_lt ?_ hn⟩
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : (n : ℝ) ≤ N := Nat.cast_le.2 hN
  linarith

/-- **Bounded mean delays** (second half of `LevelBounds`). -/
theorem levelBounds_mean {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hav : ρ < avoid q) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ x ∈ Icc (0 : ℝ) (2 * π), ∀ w : ℝ, ∀ b ∈ Icc (0 : ℝ) (2 * π),
      (∫⁻ r, delay r.oneGap b ∂OneRadial q ρ μ w x) ≤ M := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (ρ + 2) / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = -4 * κ / q := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by rw [hκdef]; linarith
  have hβq : q * β = -4 * κ := by rw [hβdef]; field_simp
  have hβ0 : -1 < β := by
    rw [hβdef, lt_div_iff₀ hq]
    unfold avoid at hav
    rw [hκdef]
    linarith
  have hβ1 : β ≤ 1 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hl : q * (2 * μ) = 2 * (q * μ) := by ring
  have he2 : (-Real.sqrt q) ^ 2 = q := by rw [neg_sq, Real.sq_sqrt hq.le]
  have hg0 := g0C_pos hq (2 * μ)
  refine ⟨ENNReal.ofReal (oscC (2 * μ) β / g0C q (2 * μ)), ENNReal.ofReal_lt_top,
    fun x hx w b hb => ?_⟩
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := exists_goodBM
  have hf := measurable_radProc (q := q) (μ := μ) (w := w) (x := x) hBm hBc hρ
  have hH := lbHyp (q := q) (μ := μ) hB hBm hBc hB0 hρ hx
  rw [← hκdef] at hH
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB hBm hBc hρ hx
  rw [OneRadial, radial_eq_map hρ hx hB hBm hBc hB0]
  refine (lintegral_map_le _ hf.aemeasurable).trans ?_
  have hgap : ∀ ω ∈ Gd q ρ μ x B P,
      (radProc q ρ μ w x B ω).oneGap = fun t => Xg q ρ μ x B P t ω := fun ω hω => by
    funext t
    rw [radProc_of_mem hω, oneGap_build, Xg_of_mem hω]
  have hae : ∀ᵐ ω ∂P, ω ∈ Gd q ρ μ x B P := by
    rw [ae_iff]
    exact hnull
  rcases lt_trichotomy x b with hxb | hxb | hxb
  · -- the gap climbs to `b`
    set bN : ℕ → ℝ := fun N => max x (min b (2 * π - 1 / ((N : ℝ) + 1))) with hbN
    have hbN2 : ∀ N, bN N < 2 * π := fun N => by
      have h1 : 0 < 1 / ((N : ℝ) + 1) := by positivity
      simp only [hbN]
      refine max_lt (by linarith [hb.2]) ?_
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hside : ∀ N, ∀ y ∈ Icc (0 : ℝ) (2 * π), 1 * (y - bN N) ≤ 0 → y ∈ Icc 0 (bN N) :=
      fun N y hy h => ⟨hy.1, by linarith⟩
    have hxs : ∀ N, 1 * (x - bN N) ≤ 0 := fun N => by
      have := le_max_left x (min b (2 * π - 1 / ((N : ℝ) + 1)))
      simp only [hbN]
      linarith
    have hint : ∀ N : ℕ, ∫⁻ ω, (sigL (Xg q ρ μ x B P) B (Gd q ρ μ x B P) 1 (bN N) N
        (N : ℝ≥0) ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (oscC (2 * μ) β / g0C q (2 * μ)) := fun N =>
      hH.lintegral_sigL_le he2 (upLy hq hκ hl hβq hβ0 hβ1 (hbN2 N)) hg0 (hside N) (hxs N)
        (Nat.cast_nonneg N) N
    have hbev : ∀ y, 1 * (y - b) < 0 → ∀ᶠ N in atTop, 1 * (y - bN N) < 0 := by
      intro y hy
      filter_upwards [eventually_one_div_lt (show 0 < 2 * π - y by linarith [hb.2])] with N hN
      have : y < min b (2 * π - 1 / ((N : ℝ) + 1)) := lt_min (by linarith) (by linarith)
      have := lt_of_lt_of_le this (le_max_right x _)
      simp only [hbN]
      linarith
    calc ∫⁻ ω, delay (radProc q ρ μ w x B ω).oneGap b ∂P
        ≤ ∫⁻ ω, liminf (fun N : ℕ => (sigL (Xg q ρ μ x B P) B (Gd q ρ μ x B P) 1 (bN N) N
            (N : ℝ≥0) ω : ℝ≥0∞)) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with ω hω
          rw [hgap ω hω]
          exact hH.delay_le_liminf (Or.inl rfl) bN hbev hω (by linarith)
      _ ≤ liminf (fun N : ℕ => ∫⁻ ω, (sigL (Xg q ρ μ x B P) B (Gd q ρ μ x B P) 1 (bN N) N
            (N : ℝ≥0) ω : ℝ≥0∞) ∂P) atTop :=
          lintegral_liminf_le fun N => hH.measurable_sigL _ _ _ _
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hint)
  · -- the gap starts at `b`
    calc ∫⁻ ω, delay (radProc q ρ μ w x B ω).oneGap b ∂P = ∫⁻ _, 0 ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with ω hω
          rw [hgap ω hω]
          refine le_antisymm ?_ zero_le
          have := delay_le (X := fun t => Xg q ρ μ x B P t ω) (b := b) (v := 0)
            (by show Xg q ρ μ x B P 0 ω = b; rw [hH.X_zero hω, hxb])
          simpa using this
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le
  · -- the gap descends to `b`
    set bN : ℕ → ℝ := fun N => min x (max b (1 / ((N : ℝ) + 1))) with hbN
    have hbN0 : ∀ N, 0 < bN N := fun N => by
      have h1 : 0 < 1 / ((N : ℝ) + 1) := by positivity
      simp only [hbN]
      exact lt_min (by linarith [hb.1]) (lt_of_lt_of_le h1 (le_max_right _ _))
    have hside : ∀ N, ∀ y ∈ Icc (0 : ℝ) (2 * π), -1 * (y - bN N) ≤ 0 →
        y ∈ Icc (bN N) (2 * π) := fun N y hy h => ⟨by linarith, hy.2⟩
    have hxs : ∀ N, -1 * (x - bN N) ≤ 0 := fun N => by
      have := min_le_left x (max b (1 / ((N : ℝ) + 1)))
      simp only [hbN]
      linarith
    have hint : ∀ N : ℕ, ∫⁻ ω, (sigL (Xg q ρ μ x B P) B (Gd q ρ μ x B P) (-1) (bN N) N
        (N : ℝ≥0) ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (oscC (2 * μ) β / g0C q (2 * μ)) := fun N =>
      hH.lintegral_sigL_le he2 (downLy hq hκ hl hβq hβ0 hβ1 (hbN0 N)) hg0 (hside N) (hxs N)
        (Nat.cast_nonneg N) N
    have hbev : ∀ y, -1 * (y - b) < 0 → ∀ᶠ N in atTop, -1 * (y - bN N) < 0 := by
      intro y hy
      have hyb : b < y := by linarith
      filter_upwards [eventually_one_div_lt (show 0 < y by linarith [hb.1])] with N hN
      have : max b (1 / ((N : ℝ) + 1)) < y := max_lt hyb hN
      have := lt_of_le_of_lt (min_le_right x _) this
      simp only [hbN]
      linarith
    calc ∫⁻ ω, delay (radProc q ρ μ w x B ω).oneGap b ∂P
        ≤ ∫⁻ ω, liminf (fun N : ℕ => (sigL (Xg q ρ μ x B P) B (Gd q ρ μ x B P) (-1) (bN N) N
            (N : ℝ≥0) ω : ℝ≥0∞)) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with ω hω
          rw [hgap ω hω]
          exact hH.delay_le_liminf (Or.inr rfl) bN hbev hω (by linarith)
      _ ≤ liminf (fun N : ℕ => ∫⁻ ω, (sigL (Xg q ρ μ x B P) B (Gd q ρ μ x B P) (-1) (bN N) N
            (N : ℝ≥0) ω : ℝ≥0∞) ∂P) atTop :=
          lintegral_liminf_le fun N => hH.measurable_sigL _ _ _ _
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hint)

/-- **`LevelBounds`** for `q > 0`, `ρ > -2`. -/
theorem levelBounds {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) : LevelBounds q ρ μ :=
  ⟨fun _ hb => levelBounds_tail hq hρ hb, fun hav => levelBounds_mean hq hρ hav⟩

end IGBlueprint.Lib.LbFin

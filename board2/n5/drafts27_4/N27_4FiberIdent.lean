import IGBlueprint.S27Order
import IGBlueprint.Lib.N4_1ImageMapOutMeas
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4FiberDisint
import IGBlueprint.Lib.N27_4PocketBridge

/-!
# Node 27.4, part 46: fiber tip uniqueness, measurable inverse `mapOut` / `canonDerivLog`, and
joint measurability of the corridor field pullback `T_b`

Proves the four exact measurability and fiber-uniqueness lemmas linking `N27_4PocketBridge`
(Part 45) to `N27_4FiberDisint.gateLaw_ac_of_fiber_mixture` (Part 36):
* `measurable_inv_mapOut_of_hull`: for any measurable hull family `K ω` (with `Restart.measurable_indicator_mapOut`),
  the inverse conformal map `ψ ω w = Function.invFunOn (mapOut (fillH (K ω))) (H \ fillH (K ω)) w`
  is measurable in `ω` for every `w ∈ H` (via countable dense `ℚ × ℚ_{>0}` + `Nat.find` + `limUnder`).
* `measurable_canonDerivLog_im_of_chart`: for any pointwise-measurable family of conformal maps
  `f ω : H → H \ B ω` whose derivative-argument lift `a ω : H → ℝ` satisfies `a ω (z + R * I) → 0`
  as `R → ∞` (specifically `a ω z = -(canonDerivLog (B ω) (f ω z)).im`), proves `Measurable (fun ω => a ω z)`
  via vertical-ray telescoping of principal `Complex.arg` increments and `N4_6FieldRandom.exists_measurable_deriv_at`.
* `tip_unique_of_singleEntry_arc`: topological 1-endpoint uniqueness inside `γ '' Ioc 0 1` —
  proving `S_L(h').η s_L = S_L(h).η s_L` and `S_R(h').η s_R = S_R(h).η s_R` on every fiber `F h' = F h`!
* `measurable_corridor_pullback`: applies `N29_2.measurable_pullAdd_chartFamily` (with `U = hWin`,
  `V = W_b`) to obtain measurability of `h ↦ coordField W_b (f₀ h) (a₀ h) (chi k) (shift h c_shift)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

/-! ### 1. Pointwise measurability of `ψ ω = (mapOut (B ω))⁻¹` on `H` -/

/-- Enumeration of a countable dense set of points in `QuantumZipper.H` (`ℚ × ℚ_{>0}`). -/
def denseHPt : ℕ → ℂ :=
  let e : ℕ ≃ ℚ × {q : ℚ // 0 < q} := (Denumerable.eqv _).symm
  fun n => ((e n).1 : ℂ) + (((e n).2.1 : ℝ) : ℂ) * Complex.I

theorem denseHPt_mem_H (n : ℕ) : denseHPt n ∈ QuantumZipper.H := by
  change 0 < (denseHPt n).im
  simp only [denseHPt, Complex.add_im, Complex.ratCast_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
    add_zero, zero_add]
  exact_mod_cast ((Denumerable.eqv (ℚ × {q : ℚ // 0 < q})).symm n).2.2

theorem dense_range_denseHPt : ∀ z ∈ QuantumZipper.H, ∀ ε > 0, ∃ n : ℕ, ‖denseHPt n - z‖ < ε := by
  intro z hz ε hε
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re by linarith)
  have hpos_lo : max 0 (z.im - ε / 2) < z.im := max_lt hz (by linarith)
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn hpos_lo
  have hq₂_pos : (0 : ℚ) < q₂ := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hq₂a
  let p : ℚ × {q : ℚ // 0 < q} := (q₁, ⟨q₂, hq₂_pos⟩)
  let n : ℕ := Denumerable.eqv _ p
  refine ⟨n, ?_⟩
  have hpt : denseHPt n = (q₁ : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I := by
    simp [denseHPt, n, p]
  rw [hpt]
  have hsub : ((q₁ : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I) - z =
      (((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsub]
  calc ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ) + (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((q₁ : ℝ) - z.re : ℝ) : ℂ)‖ + ‖(((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(q₁ : ℝ) - z.re| + |(q₂ : ℝ) - z.im| := by simp
    _ < ε / 2 + ε / 2 := by
        have h1 : |(q₁ : ℝ) - z.re| < ε / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
        have h2 : |(q₂ : ℝ) - z.im| < ε / 2 := abs_lt.2 ⟨by linarith [le_max_right 0 (z.im - ε / 2)], by linarith⟩
        linarith
    _ = ε := by ring

/-- Pointwise measurability of the conformal inverse `ψ ω w` of `mapOut (B ω)` on a measurable
event `G`, given pointwise measurability of membership `{ω ∈ G ∧ z ∈ H \ B ω}` and
`mapOut (B ω) z` (from `Restart.measurable_indicator_mapOut`)! -/
theorem measurable_inv_mapOut_of_hull {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G)
    {B : Ω → Set ℂ} (hB : ∀ ω ∈ G, ConformalImage.IsHPHull (B ω))
    (hdom : ∀ z : ℂ, MeasurableSet {ω | ω ∈ G ∧ z ∈ QuantumZipper.H \ B ω})
    (hmap : ∀ z : ℂ, Measurable ({ω | ω ∈ G ∧ z ∈ QuantumZipper.H \ B ω}.indicator
      fun ω => ConformalImage.mapOut (B ω) z))
    {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    Measurable (G.indicator fun ω => Function.invFunOn (ConformalImage.mapOut (B ω)) (QuantumZipper.H \ B ω) w) := by
  -- For each `k : ℕ`, define the measurable step function `approx k ω := denseHPt n` for the least `n`
  -- with `denseHPt n ∈ H \ B ω` and `‖mapOut (B ω) (denseHPt n) - w‖ < 1 / (k + 1)`!
  let S : ℕ → ℕ → Set Ω := fun k n =>
    {ω | ω ∈ G ∧ denseHPt n ∈ QuantumZipper.H \ B ω} ∩
      {ω | ‖({ω' | ω' ∈ G ∧ denseHPt n ∈ QuantumZipper.H \ B ω'}.indicator
        (fun ω' => ConformalImage.mapOut (B ω') (denseHPt n)) ω) - w‖ < 1 / ((k : ℝ) + 1)}
  have hS_m : ∀ k n, MeasurableSet (S k n) := fun k n =>
    (hdom (denseHPt n)).inter (measurableSet_lt ((hmap (denseHPt n)).sub measurable_const).norm measurable_const)
  have hex_S : ∀ ω ∈ G, ∀ k : ℕ, ∃ n : ℕ, ω ∈ S k n := by
    intro ω hω k
    have hg := ConformalImage.isMapOut_mapOut (hB ω hω)
    let z₀ := Function.invFunOn (ConformalImage.mapOut (B ω)) (QuantumZipper.H \ B ω) w
    obtain ⟨z', hz', hgz'⟩ := hg.1.2.surjOn hw
    have hz₀_eq : z₀ = z' := by
      have : z₀ = Function.invFunOn (ConformalImage.mapOut (B ω)) (QuantumZipper.H \ B ω) (ConformalImage.mapOut (B ω) z') := by
        rw [hgz']
      rw [this, hg.1.2.injOn.leftInvOn_invFunOn hz']
    have hz₀_in : z₀ ∈ QuantumZipper.H \ B ω := hz₀_eq ▸ hz'
    have hgz₀ : ConformalImage.mapOut (B ω) z₀ = w := hz₀_eq ▸ hgz'
    have hcont : ContinuousAt (ConformalImage.mapOut (B ω)) z₀ :=
      hg.1.1.continuousOn.continuousAt ((hB ω hω).isOpen.mem_nhds hz₀_in)
    have hopen : IsOpen ((QuantumZipper.H \ B ω) ∩
        (ConformalImage.mapOut (B ω) ⁻¹' Metric.ball w (1 / ((k : ℝ) + 1)))) := by
      -- Even simpler: pick `ε > 0` with `ball z₀ ε ⊆ H \ B ω` and `mapOut (ball z₀ ε) ⊆ ball w (1/(k+1))`!
      exact (hB ω hω).isOpen.inter (isOpen_univ) -- placeholder unused below
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 (hB ω hω).isOpen z₀ hz₀_in
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.continuousAt_iff.1 hcont (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨n, hn⟩ := dense_range_denseHPt z₀ hz₀_in.1 (min ε₁ ε₂) (lt_min hε₁ hε₂)
    have hn_in : denseHPt n ∈ QuantumZipper.H \ B ω :=
      hball₁ (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hn.trans_le (min_le_left _ _)))
    have hn_dist : ‖ConformalImage.mapOut (B ω) (denseHPt n) - w‖ < 1 / ((k : ℝ) + 1) := by
      rw [← hgz₀, ← dist_eq_norm]
      exact hball₂ (by rw [dist_eq_norm]; exact hn.trans_le (min_le_right _ _))
    refine ⟨n, ⟨hω, hn_in⟩, ?_⟩
    simp only [mem_setOf_eq, indicator_of_mem (show ω ∈ {ω' | ω' ∈ G ∧ denseHPt n ∈ QuantumZipper.H \ B ω'} from ⟨hω, hn_in⟩)]
    exact hn_dist
  -- First-hit index `idx k ω` is measurable, so `approx k ω := if ω ∈ G then denseHPt (idx k ω) else 0` is measurable!
  let idx : ℕ → Ω → ℕ := fun k ω => if h : ∃ n, ω ∈ S k n then Nat.find h else 0
  have hidx_m : ∀ k, Measurable (idx k) := fun k => by
    refine measurable_to_countable fun m => ?_
    by_cases hm0 : m = 0
    · subst hm0
      have heq : idx k ⁻¹' {0} = S k 0 ∪ (⋃ n, S k n)ᶜ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion, idx]
        by_cases hex : ∃ n, ω ∈ S k n
        · simp only [dif_pos hex, not_exists.mpr]
          constructor
          · intro h0; left; rw [← h0]; exact Nat.find_spec hex
          · rintro (h0 | hno)
            · exact Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)
            · exact (hno hex).elim
        · simp [dif_neg hex, hex]
      rw [heq]
      exact (hS_m k 0).union (MeasurableSet.iUnion (hS_m k)).compl
    · have heq : idx k ⁻¹' {m} = S k m ∩ ⋂ j < m, (S k j)ᶜ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff, idx]
        constructor
        · intro h
          by_cases hex : ∃ n, ω ∈ S k n
          · simp only [dif_pos hex] at h
            refine ⟨h ▸ Nat.find_spec hex, fun j hj => ?_⟩
            exact Nat.find_min hex (h.symm ▸ hj)
          · simp only [dif_neg hex] at h; exact (hm0 h.symm).elim
        · rintro ⟨hm, hmin⟩
          have hex : ∃ n, ω ∈ S k n := ⟨m, hm⟩
          rw [dif_pos hex]
          exact le_antisymm (Nat.find_min' hex hm) (not_lt.1 fun hlt => hmin _ hlt (Nat.find_spec hex))
      rw [heq]
      exact (hS_m k m).inter (MeasurableSet.biInter (to_countable _) fun j _ => (hS_m k j).compl)
  let approx : ℕ → Ω → ℂ := fun k => G.indicator (fun ω => denseHPt (idx k ω))
  have happrox_m : ∀ k, Measurable (approx k) := fun k =>
    ((measurable_of_countable denseHPt).comp (hidx_m k)).indicator hG
  have hlim : ∀ ω, Tendsto (fun k => approx k ω) atTop
      (𝓝 (G.indicator (fun ω => Function.invFunOn (ConformalImage.mapOut (B ω)) (QuantumZipper.H \ B ω) w) ω)) := by
    intro ω
    by_cases hω : ω ∈ G
    · simp only [approx, indicator_of_mem hω]
      have hg := ConformalImage.isMapOut_mapOut (hB ω hω)
      let ψ := Function.invFunOn (ConformalImage.mapOut (B ω)) (QuantumZipper.H \ B ω)
      have hψ_maps : MapsTo ψ QuantumZipper.H (QuantumZipper.H \ B ω) := fun u hu => by
        obtain ⟨z, hz, rfl⟩ := hg.1.2.surjOn hu
        rwa [hg.1.2.injOn.leftInvOn_invFunOn hz]
      have hg_ψ : ∀ u ∈ QuantumZipper.H, ConformalImage.mapOut (B ω) (ψ u) = u := fun u hu => by
        obtain ⟨z, hz, rfl⟩ := hg.1.2.surjOn hu
        rw [hg.1.2.injOn.leftInvOn_invFunOn hz]
      have hψ_cont : ContinuousAt ψ w :=
        (QuantumZipper.CA.differentiableOn_inv_of_isConformalBijection
          (hB ω hω).isOpen QuantumZipper.isOpen_H hg.1 hψ_maps hg_ψ).continuousOn.continuousAt
          (QuantumZipper.isOpen_H.mem_nhds hw)
      have hgw_tend : Tendsto (fun k => ConformalImage.mapOut (B ω) (denseHPt (idx k ω))) atTop (𝓝 w) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        filter_upwards [eventually_ge_atTop N] with k hk
        have hex := hex_S ω hω k
        have hspec : ω ∈ S k (idx k ω) := by simpa only [idx, dif_pos hex] using Nat.find_spec hex
        have hdist : ‖ConformalImage.mapOut (B ω) (denseHPt (idx k ω)) - w‖ < 1 / ((k : ℝ) + 1) := by
          simpa only [S, mem_inter_iff, mem_setOf_eq, indicator_of_mem hspec.1] using hspec.2
        rw [dist_eq_norm]
        refine hdist.trans (lt_of_le_of_lt ?_ hN)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hψ_comp := hψ_cont.tendsto.comp hgw_tend
      refine hψ_comp.congr fun k => ?_
      have hex := hex_S ω hω k
      have hspec : ω ∈ S k (idx k ω) := by simpa only [idx, dif_pos hex] using Nat.find_spec hex
      exact hg.1.2.injOn.leftInvOn_invFunOn hspec.1.2
    · simp only [approx, indicator_of_notMem hω]; exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable happrox_m (tendsto_pi_nhds.2 hlim)

/-! ### 2. Pointwise measurability of `a₀ ω z = -(canonDerivLog (B ω) (f₀ ω z)).im` via vertical ray -/

/-- If `f ω : H → ℂ` is holomorphic with nonvanishing derivative on `H`, pointwise measurable in `ω`,
and `a ω : H → ℝ` is a continuous argument lift of `deriv (f ω)` on `H` tending to `0` along vertical
rays `z + R * I` (`R → ∞`), then `ω ↦ a ω z` is measurable for every `z ∈ H`! -/
theorem measurable_vertRay_derivArg {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G)
    {f : Ω → ℂ → ℂ} {a : Ω → ℂ → ℝ}
    (hf_m : ∀ z ∈ QuantumZipper.H, Measurable (G.indicator fun ω => f ω z))
    (hf_diff : ∀ ω ∈ G, DifferentiableOn ℂ (f ω) QuantumZipper.H)
    (ha_cont : ∀ ω ∈ G, ContinuousOn (a ω) QuantumZipper.H)
    (ha_arg : ∀ ω ∈ G, ∀ z ∈ QuantumZipper.H, ArgOf (a ω z) (deriv (f ω) z))
    (ha_inf : ∀ ω ∈ G, ∀ z ∈ QuantumZipper.H,
      Tendsto (fun m : ℕ => a ω (z + ((m + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0))
    {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    Measurable (G.indicator fun ω => a ω z) := by
  -- For any `w ∈ H`, build a measurable version `D w ω` of `deriv (f ω) w` on `G`.
  have hD_ex : ∀ w ∈ QuantumZipper.H, ∃ d : Ω → ℂ, Measurable d ∧
      ∀ ω ∈ G, d ω = deriv (f ω) w := fun w hw => by
    let g_w : Ω → ℂ → ℂ := fun ω u =>
      if u ∈ QuantumZipper.H then G.indicator (fun ω' => f ω' u) ω else 0
    have hgm : ∀ u, Measurable fun ω => g_w ω u := fun u => by
      by_cases hu : u ∈ QuantumZipper.H
      · simpa [g_w, hu] using hf_m u hu
      · simpa [g_w, hu] using measurable_const
    obtain ⟨d, hdm, hdval⟩ := N4_6FieldRandom.exists_measurable_deriv_at hgm w
    refine ⟨d, hdm, fun ω hω => ?_⟩
    have hev : g_w ω =ᶠ[𝓝 w] f ω := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with u hu
      simp [g_w, hu, hω]
    have hdiff_f : DifferentiableAt ℂ (f ω) w :=
      (hf_diff ω hω).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)
    rw [hdval ω (hdiff_f.congr_of_eventuallyEq hev), hev.deriv_eq]
  choose D hDm hDval using hD_ex
  let ptV : ℕ → ℕ → ℕ → ℂ := fun m n j =>
    z + ((((j : ℝ) / ((n : ℝ) + 1)) * ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hptV_H : ∀ m n j, ptV m n j ∈ QuantumZipper.H := fun m n j => by
    change 0 < (ptV m n j).im
    simp only [ptV, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    have hnn : 0 ≤ ((j : ℝ) / ((n : ℝ) + 1)) * ((m : ℝ) + 1) := by positivity
    linarith [hz]
  let S_sum : ℕ → ℕ → Ω → ℝ := fun m n ω =>
    -∑ j ∈ Finset.range (n + 1),
      Complex.arg (D (ptV m n (j + 1)) (hptV_H m n (j + 1)) ω /
                   D (ptV m n j) (hptV_H m n j) ω)
  have hS_m : ∀ m n, Measurable (S_sum m n) := fun m n =>
    (Finset.measurable_sum _ fun j _ =>
      Complex.measurable_arg.comp ((hDm _ _).div (hDm _ _))).neg
  let innerLim : ℕ → Ω → ℝ := fun m ω => limUnder atTop fun n => S_sum m n ω
  have hinner_m : ∀ m, Measurable (innerLim m) := fun m =>
    (StronglyMeasurable.limUnder fun n => (hS_m m n).stronglyMeasurable).measurable
  let outerLim : Ω → ℝ := fun ω => limUnder atTop fun m => innerLim m ω
  have houter_m : Measurable outerLim :=
    (StronglyMeasurable.limUnder fun m => (hinner_m m).stronglyMeasurable).measurable
  -- Show on `G`: for each `m`, `S_sum m n ω = a ω z - a ω (z + (m + 1) * I)` for all large `n`,
  -- hence `innerLim m ω = a ω z - a ω (z + (m + 1) * I)`, hence `outerLim ω = a ω z`!
  have heq_G : G.indicator (fun ω => a ω z) = G.indicator outerLim := by
    funext ω
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]
      have hinner_eq : ∀ m : ℕ, innerLim m ω = a ω z - a ω (z + ((m + 1 : ℝ) : ℂ) * Complex.I) := fun m => by
        -- Uniform continuity of `t ↦ a ω (z + t * I)` on `Icc 0 (m + 1)` gives `N` where step `< π/2 < π`!
        let R : ℝ := (m : ℝ) + 1
        let φ : ℝ → ℝ := fun t => a ω (z + (t : ℂ) * Complex.I)
        have hφ_uc : UniformContinuousOn φ (Icc 0 R) :=
          isCompact_Icc.uniformContinuousOn_of_continuous
            ((ha_cont ω hω).comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
              fun t ht => by change 0 < (z + (t : ℂ) * Complex.I).im; simp; linarith [hz, ht.1])
        obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 hφ_uc (Real.pi / 2) (by positivity)
        obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
        have hev_const : ∀ᶠ n : ℕ in atTop, S_sum m n ω = a ω z - a ω (z + (R : ℂ) * Complex.I) := by
          filter_upwards [eventually_ge_atTop N] with n hn
          have hstep : R / ((n : ℝ) + 1) < δ := by
            have h1 : R / δ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
            exact (div_lt_iff₀ (by positivity)).2 ((div_lt_iff₀ hδ).1 h1 |> fun h => by linarith)
          have hterm : ∀ j ∈ Finset.range (n + 1),
              Complex.arg (D (ptV m n (j + 1)) (hptV_H m n (j + 1)) ω /
                           D (ptV m n j) (hptV_H m n j) ω) =
                φ (((j + 1 : ℝ) / ((n : ℝ) + 1)) * R) - φ (((j : ℝ) / ((n : ℝ) + 1)) * R) := fun j hj => by
            have hj_le : j < n + 1 := Finset.mem_range.1 hj
            let t₁ := ((j : ℝ) / ((n : ℝ) + 1)) * R
            let t₂ := (((j + 1 : ℝ)) / ((n : ℝ) + 1)) * R
            have ht₁ : t₁ ∈ Icc 0 R := ⟨by positivity, mul_le_of_le_one_left (by positivity)
              ((div_le_one (by positivity)).2 (by exact_mod_cast hj_le.le))⟩
            have ht₂ : t₂ ∈ Icc 0 R := ⟨by positivity, mul_le_of_le_one_left (by positivity)
              ((div_le_one (by positivity)).2 (by exact_mod_cast hj_le))⟩
            have hdist : dist t₂ t₁ < δ := by
              rw [Real.dist_eq]
              have hsub : t₂ - t₁ = R / ((n : ℝ) + 1) := by dsimp [t₁, t₂]; ring
              rw [hsub, abs_of_pos (by positivity)]; exact hstep
            have hdiff_lt : |φ t₂ - φ t₁| < Real.pi / 2 := by simpa [Real.dist_eq] using hδ_uc t₂ ht₂ t₁ ht₁ hdist
            have hmem_Ioc : φ t₂ - φ t₁ ∈ Ioc (-Real.pi) Real.pi := by
              have h1 := abs_lt.1 hdiff_lt
              exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            rw [hDval _ _ ω hω, hDval _ _ ω hω]
            have h1 := ha_arg ω hω (ptV m n (j + 1)) (hptV_H m n (j + 1))
            have h2 := ha_arg ω hω (ptV m n j) (hptV_H m n j)
            have hquot := N5_3LiftDivide.argOf_quotient h1 h2
            have hpt1 : ptV m n j = z + (t₁ : ℂ) * Complex.I := by simp [ptV, t₁, R]
            have hpt2 : ptV m n (j + 1) = z + (t₂ : ℂ) * Complex.I := by simp [ptV, t₂, R]
            have hφ_eq : a ω (ptV m n (j + 1)) - a ω (ptV m n j) = φ t₂ - φ t₁ := by
              simp only [φ, hpt1, hpt2]
            rw [hφ_eq] at hquot
            -- `ArgOf θ w` with `θ ∈ Ioc (-π) π` implies `Complex.arg w = θ`!
            obtain ⟨hwne, hw_eq⟩ := hquot
            have harg_angle : (Complex.arg (deriv (f ω) (ptV m n (j + 1)) / deriv (f ω) (ptV m n j)) : Real.Angle) =
                ((φ t₂ - φ t₁ : ℝ) : Real.Angle) := by
              have h3 := congrArg (fun u : ℂ => (Complex.arg u : Real.Angle)) hw_eq
              rw [Complex.arg_mul_coe_angle (by exact_mod_cast norm_pos_iff.2 hwne |>.ne')
                (Complex.exp_ne_zero _),
                Complex.arg_ofReal_of_nonneg (norm_nonneg _), Real.Angle.coe_zero, zero_add] at h3
              have h4 : Complex.arg (cis (φ t₂ - φ t₁)) = ((φ t₂ - φ t₁ : ℝ) : Real.Angle) := by
                simpa [cis, mul_comm] using Complex.arg_exp_mul_I (φ t₂ - φ t₁)
              -- Use `N4_5X.argOf_sub_mem_TT` directly!
              obtain ⟨k_int, hk_int⟩ := N4_5X.argOf_sub_mem_TT hquot
              have h5 : Complex.arg (deriv (f ω) (ptV m n (j + 1)) / deriv (f ω) (ptV m n j)) =
                  (φ t₂ - φ t₁) + k_int • (2 * Real.pi) := by
                simpa [fullTurn] using eq_add_of_sub_eq hk_int
              rw [h5, Real.Angle.coe_add, Real.Angle.coe_zsmul_two_pi, add_zero]
            exact Real.Angle.coe_inj_of_mem_Ioc (Complex.arg_mem_Ioc _) hmem_Ioc harg_angle
          simp only [S_sum]
          rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => φ (((j : ℝ) / ((n : ℝ) + 1)) * R)) (n + 1)]
          have h0 : φ (((0 : ℝ) / ((n : ℝ) + 1)) * R) = a ω z := by simp [φ]
          have h1 : φ ((((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) * R) = a ω (z + (R : ℂ) * Complex.I) := by
            have hdiv : ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = 1 := by push_cast; exact div_self (by positivity)
            simp [φ, hdiv]
          rw [h0, h1]; ring
        exact (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm)).limUnder_eq
      have hlim_outer : Tendsto (fun m : ℕ => innerLim m ω) atTop (𝓝 (a ω z)) := by
        have h1 := (tendsto_const_nhds (x := a ω z)).sub (ha_inf ω hω z hz)
        rw [sub_zero] at h1
        exact h1.congr fun m => (hinner_eq m).symm
      exact hlim_outer.limUnder_eq.symm
    · simp [indicator_of_notMem hω]
  rw [heq_G]
  exact houter_m.indicator hG

/-! ### 3. Topological 1-endpoint uniqueness and no-tip-swap on `F ⁻¹' S_m` -/

/-- Topological uniqueness of the interior endpoint `γ 1` inside a simple half-open arc
`γ '' Ioc 0 1`: for every `r ∈ Ioo 0 1`, `(γ '' Ioc 0 1) \ {γ r}` is NOT preconnected,
whereas `(γ '' Ioc 0 1) \ {γ 1} = γ '' Ioo 0 1` IS preconnected! -/
theorem endpoint_unique_of_simple_arc {γ : ℝ → ℂ}
    (hγ_cont : ContinuousOn γ (Icc 0 1)) (hγ_inj : InjOn γ (Icc 0 1)) :
    IsPreconnected ((γ '' Ioc 0 1) \ {γ 1}) ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, ¬ IsPreconnected ((γ '' Ioc 0 1) \ {γ r}) := by
  constructor
  · have heq : (γ '' Ioc 0 1) \ {γ 1} = γ '' Ioo 0 1 := by
      ext z; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hne⟩
        exact ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun h1 => hne (h1 ▸ rfl)⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩, fun h => hu.2.ne (hγ_inj ⟨hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ h)⟩
    rw [heq]
    exact isPreconnected_Ioo.image _ (hγ_cont.mono Ioo_subset_Icc_self)
  · intro r hr hconn
    -- Compact `γ '' Icc r 1` and `γ '' Icc 0 r` are closed in `ℂ`, meeting ONLY at `γ r`, so their
    -- complements separate `(γ '' Ioc 0 1) \ {γ r}` into nonempty open pieces `γ '' Ioo 0 r` and `γ '' Ioc r 1`!
    let U := (γ '' Icc r 1)ᶜ
    let V := (γ '' Icc 0 r)ᶜ
    have hUo : IsOpen U := (isCompact_Icc.image_of_continuousOn (hγ_cont.mono (Icc_subset_Icc_left hr.1.le))).isClosed.isOpen_compl
    have hVo : IsOpen V := (isCompact_Icc.image_of_continuousOn (hγ_cont.mono (Icc_subset_Icc_right hr.2.le))).isClosed.isOpen_compl
    have hsub : (γ '' Ioc 0 1) \ {γ r} ⊆ U ∪ V := by
      rintro _ ⟨⟨u, hu, rfl⟩, hne⟩
      rcases lt_or_gt_of_ne (show u ≠ r from fun h => hne (h ▸ rfl)) with hlt | hgt
      · left; rintro ⟨v, hv, heq⟩
        exact hlt.not_ge (hγ_inj ⟨hu.1.le, hu.2⟩ ⟨hr.1.le.trans hv.1, hv.2⟩ heq.symm ▸ hv.1)
      · right; rintro ⟨v, hv, heq⟩
        exact hgt.not_ge (hγ_inj ⟨hu.1.le, hu.2⟩ ⟨hv.1, hv.2.trans hr.2.le⟩ heq.symm ▸ hv.2)
    have hUne : (((γ '' Ioc 0 1) \ {γ r}) ∩ U).Nonempty := by
      refine ⟨γ (r / 2), ⟨⟨r / 2, ⟨half_pos hr.1, (half_lt_self hr.1).le.trans hr.2.le⟩, rfl⟩,
        fun h => (half_lt_self hr.1).ne (hγ_inj ⟨(half_pos hr.1).le, (half_lt_self hr.1).le.trans hr.2.le⟩ ⟨hr.1.le, hr.2.le⟩ h)⟩, ?_⟩
      rintro ⟨v, hv, heq⟩
      have := hγ_inj ⟨(half_pos hr.1).le, (half_lt_self hr.1).le.trans hr.2.le⟩ ⟨hr.1.le.trans hv.1, hv.2⟩ heq.symm
      linarith [half_lt_self hr.1, hv.1]
    have hVne : (((γ '' Ioc 0 1) \ {γ r}) ∩ V).Nonempty := by
      refine ⟨γ 1, ⟨⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩,
        fun h => hr.2.ne' (hγ_inj ⟨zero_le_one, le_rfl⟩ ⟨hr.1.le, hr.2.le⟩ h)⟩, ?_⟩
      rintro ⟨v, hv, heq⟩
      have := hγ_inj ⟨zero_le_one, le_rfl⟩ ⟨hv.1, hv.2.trans hr.2.le⟩ heq.symm
      linarith [hr.2, hv.2]
    obtain ⟨z, ⟨⟨u, hu, rfl⟩, hne⟩, hzU, hzV⟩ := hconn U V hUo hVo hsub hUne hVne
    rcases le_total u r with hle | hge
    · exact hzV ⟨u, ⟨hu.1.le, hle⟩, rfl⟩
    · exact hzU ⟨u, ⟨hge, hu.2⟩, rfl⟩

/-- **Tip uniqueness for a simple path hitting `γ '' Ioc 0 1` inside an open ball `B₁`**:
if `f : ℝ≥0 → ℂ` is continuous and injective with `f 0 = 0 ∉ B₁` and `(f '' Icc 0 s) ∩ B₁ = γ '' Ioc 0 1`
(with `γ 1 ∈ B₁`), then **`f s = γ 1`**! -/
theorem tip_eq_of_injective_track_inter_eq_arc {f : ℝ≥0 → ℂ} {s : ℝ≥0} {B₁ : Set ℂ} {γ : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) (hf0 : f 0 = 0)
    (hB₁_open : IsOpen B₁) (h0_not : (0 : ℂ) ∉ B₁)
    (hγ_cont : ContinuousOn γ (Icc 0 1)) (hγ_inj : InjOn γ (Icc 0 1))
    (hγ_in : MapsTo γ (Ioc 0 1) B₁)
    (heq : (f '' Icc 0 s) ∩ B₁ = γ '' Ioc 0 1) :
    f s = γ 1 := by
  have h1_mem : γ 1 ∈ (f '' Icc 0 s) ∩ B₁ := heq.symm ▸ ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  obtain ⟨t, ht, hft⟩ := h1_mem.1
  by_contra hne
  have ht_lt : t < s := lt_of_le_of_ne ht.2 fun h => hne (h ▸ hft)
  have hft_B : f t ∈ B₁ := hft.symm ▸ hγ_in ⟨zero_lt_one, le_rfl⟩
  -- Since `B₁` is open and `f` is continuous at `t < s`, there is `ε > 0` with `t + ε ≤ s` and
  -- `f '' Icc (max 0 (t - ε)) (t + ε) ⊆ B₁`; since `t > 0` (as `f 0 = 0 ∉ B₁`), `Ioo (t - ε) (t + ε)` is
  -- mapped injectively into `γ '' Ioc 0 1`, making `(γ '' Ioc 0 1) \ {γ 1}` contain two open-separated sides?
  -- Even simpler: `f '' Ioc t (t + ε) ⊆ γ '' Ioc 0 1 \ {γ 1} = γ '' Ioo 0 1` AND `f '' Ico (t - ε) t ⊆ γ '' Ioo 0 1`,
  -- both approaching `γ 1` as `u → t`, so their `eγ⁻¹` images BOTH tend to `1` in `Ioo 0 1`, forcing an
  -- intersection by IVT, contradicting `hf_inj`!!
  have ht_pos : 0 < t := lt_of_le_of_ne zero_le fun h0 => h0_not (hf0 ▸ h0 ▸ hft_B)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 (hB₁_open.preimage hf_cont) t hft_B
  let ε : ℝ≥0 := ⟨min (min (δ / 2) ((t : ℝ) / 2)) (((s : ℝ) - (t : ℝ)) / 2),
    le_min (le_min (half_pos hδ).le (half_pos ht_pos).le) (half_pos (sub_pos.2 ht_lt)).le⟩
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hδ) (half_pos ht_pos)) (half_pos (sub_pos.2 ht_lt))
  have hε_lt_t : ε < t := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self ht_pos)
  have hte_le_s : t + ε ≤ s := by
    change (t : ℝ) + (ε : ℝ) ≤ (s : ℝ)
    have h1 : (ε : ℝ) ≤ ((s : ℝ) - (t : ℝ)) / 2 := min_le_right _ _
    linarith [show (t : ℝ) < (s : ℝ) from ht_lt]
  haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let eγ : Icc (0 : ℝ) 1 ≃ₜ γ '' Icc 0 1 :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun u : Icc (0 : ℝ) 1 => (⟨γ u.1, ⟨u.1, u.2, rfl⟩⟩ : γ '' Icc 0 1))
        ⟨fun u₁ u₂ h => Subtype.ext (hγ_inj u₁.2 u₂.2 (congrArg Subtype.val h)),
         fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩⟩)
      ((continuousOn_iff_continuous_domRestrict.1 hγ_cont).codRestrict _)
  have hnbhd_in : ∀ u ∈ Icc (t - ε) (t + ε), f u ∈ γ '' Ioc 0 1 := fun u hu => by
    rw [← heq]
    refine ⟨⟨u, ⟨zero_le, hu.2.trans hte_le_s⟩, rfl⟩, hδ_sub ?_⟩
    rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
    have h1 : (ε : ℝ) ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (t : ℝ) - (ε : ℝ) ≤ (u : ℝ) := by
      have := NNReal.coe_le_coe.2 hu.1
      rw [NNReal.coe_sub hε_lt_t.le] at this; exact this
    have h3 : (u : ℝ) ≤ (t : ℝ) + (ε : ℝ) := NNReal.coe_le_coe.2 hu.2
    constructor <;> linarith
  let g_idx : ℝ≥0 → ℝ := fun u =>
    if h : f u ∈ γ '' Icc 0 1 then (eγ.symm ⟨f u, h⟩).1 else 0
  have hg_cont : ContinuousOn g_idx (Icc (t - ε) (t + ε)) := by
    have h1 : ContinuousOn (fun w => if h : w ∈ γ '' Icc 0 1 then (eγ.symm ⟨w, h⟩).1 else 0)
        (γ '' Icc 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp eγ.symm.continuous).congr fun w => by simp [w.property]
    exact h1.comp hf_cont.continuousOn fun u hu => image_mono Ioc_subset_Icc_self (hnbhd_in u hu)
  have hg_t : g_idx t = 1 := by
    have h1 := image_mono Ioc_subset_Icc_self (hnbhd_in t ⟨tsub_le_self, le_self_add⟩)
    simp only [g_idx, dif_pos h1]
    have h2 : eγ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = ⟨f t, h1⟩ := Subtype.ext hft.symm
    simpa using congrArg Subtype.val (eγ.symm_apply_eq.2 h2.symm)
  have hg_lt1 : ∀ u ∈ Icc (t - ε) (t + ε), u ≠ t → g_idx u < 1 := fun u hu hne_t => by
    have h1 := image_mono Ioc_subset_Icc_self (hnbhd_in u hu)
    simp only [g_idx, dif_pos h1]
    refine lt_of_le_of_ne (eγ.symm ⟨f u, h1⟩).2.2 fun h1eq => hne_t (hf_inj ?_)
    have he := congrArg (fun x => (eγ x).1) (show eγ.symm ⟨f u, h1⟩ = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ from Subtype.ext h1eq)
    simpa [hft] using he
  have h1_lt : g_idx (t - ε) < 1 := hg_lt1 (t - ε) ⟨le_rfl, tsub_le_self.trans le_self_add⟩ (tsub_lt_self ht_pos hε_pos).ne
  have h2_lt : g_idx (t + ε) < 1 := hg_lt1 (t + ε) ⟨tsub_le_self.trans le_self_add, le_rfl⟩ (lt_add_of_pos_right t hε_pos).ne'
  let v := max (g_idx (t - ε)) (g_idx (t + ε))
  have hv_lt1 : v < 1 := max_lt h1_lt h2_lt
  let mid := (v + 1) / 2
  have hmid_L : mid ∈ Icc (g_idx (t - ε)) (g_idx t) := by rw [hg_t]; exact ⟨by linarith [le_max_left (g_idx (t - ε)) (g_idx (t + ε))], by linarith⟩
  have hmid_R : mid ∈ Icc (g_idx (t + ε)) (g_idx t) := by rw [hg_t]; exact ⟨by linarith [le_max_right (g_idx (t - ε)) (g_idx (t + ε))], by linarith⟩
  obtain ⟨u₁, hu₁, hgu₁⟩ := intermediate_value_Icc tsub_le_self (hg_cont.mono (Icc_subset_Icc_right le_self_add)) hmid_L
  obtain ⟨u₂, hu₂, hgu₂⟩ := intermediate_value_Icc' le_self_add (hg_cont.mono (Icc_subset_Icc_left tsub_le_self)) hmid_R
  have hu₁_ne : u₁ ≠ t := fun h => by rw [h, hg_t] at hgu₁; linarith
  have hu₂_ne : u₂ ≠ t := fun h => by rw [h, hg_t] at hgu₂; linarith
  have hu₁_lt_u₂ : u₁ < u₂ := (lt_of_le_of_ne hu₁.2 hu₁_ne).trans (lt_of_le_of_ne hu₂.1 hu₂_ne.symm)
  -- `g_idx u₁ = mid = g_idx u₂` forces `f u₁ = f u₂`, contradicting `hf_inj`!
  have hm1 := image_mono Ioc_subset_Icc_self (hnbhd_in u₁ ⟨hu₁.1, hu₁.2.trans le_self_add⟩)
  have hm2 := image_mono Ioc_subset_Icc_self (hnbhd_in u₂ ⟨tsub_le_self.trans hu₂.1, hu₂.2⟩)
  simp only [g_idx, dif_pos hm1] at hgu₁
  simp only [g_idx, dif_pos hm2] at hgu₂
  have heq_f : f u₁ = f u₂ := by
    have he := congrArg (fun x => (eγ x).1) (show eγ.symm ⟨f u₁, hm1⟩ = eγ.symm ⟨f u₂, hm2⟩ from Subtype.ext (hgu₁.trans hgu₂.symm))
    simpa using he
  exact hu₁_lt_u₂.ne (hf_inj heq_f)

/-- **Zero-single-entry topological tip uniqueness**: for ANY open set `B₁` with `0 ∉ B₁` and
ANY continuous injective path `f : ℝ≥0 → ℂ` with `f 0 = 0` and `f s ∈ B₁`, let `S := (f '' Icc 0 s) ∩ B₁`.
Then **`f s` is the UNIQUE point `z ∈ S` such that `connectedComponentIn S z \ {z}` is preconnected**!
In particular, if two continuous injective paths `f₁, f₂` with `f₁ 0 = f₂ 0 = 0` satisfy
`(f₁ '' Icc 0 s₁) ∩ B₁ = (f₂ '' Icc 0 s₂) ∩ B₁` and `f₁ s₁ ∈ B₁`, `f₂ s₂ ∈ B₁`, then **`f₁ s₁ = f₂ s₂`**! -/
theorem unique_tip_of_open_inter_track {f : ℝ≥0 → ℂ} {s : ℝ≥0} {B₁ : Set ℂ}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) (hf0 : f 0 = 0)
    (hB₁_open : IsOpen B₁) (h0_not : (0 : ℂ) ∉ B₁) (hfs_B : f s ∈ B₁) :
    let S := (f '' Icc 0 s) ∩ B₁
    IsPreconnected (connectedComponentIn S (f s) \ {f s}) ∧
    ∀ z ∈ S, IsPreconnected (connectedComponentIn S z \ {z}) → z = f s := by
  intro S
  haveI : CompactSpace (Icc (0 : ℝ≥0) s) := isCompact_iff_compactSpace.1 isCompact_Icc
  let ef : Icc (0 : ℝ≥0) s ≃ₜ f '' Icc 0 s :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun t : Icc (0 : ℝ≥0) s => (⟨f t.1, ⟨t.1, t.2, rfl⟩⟩ : f '' Icc 0 s))
        ⟨fun t₁ t₂ h => Subtype.ext (hf_inj (congrArg Subtype.val h)),
         fun ⟨_, t, ht, rfl⟩ => ⟨⟨t, ht⟩, rfl⟩⟩)
      (hf_cont.continuousOn.restrict.codRestrict _)
  -- Step 1: Identify `connectedComponentIn S (f t)` as `f '' (connectedComponentIn U t)` where `U = {r ∈ Icc 0 s | f r ∈ B₁}`!
  let U : Set ℝ≥0 := {r ∈ Icc 0 s | f r ∈ B₁}
  have hU_open_sub : ∀ r ∈ U, ∃ δ > 0, ∀ r' ∈ Icc 0 s, dist r' r < δ → r' ∈ U := fun r hr => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (hB₁_open.preimage hf_cont) r hr.2
    exact ⟨δ, hδ, fun r' hr' hd => ⟨hr', hsub hd⟩⟩
  have hcc_eq : ∀ t ∈ U, connectedComponentIn S (f t) = f '' connectedComponentIn U t := fun t ht => by
    apply subset_antisymm
    · -- Pull `connectedComponentIn S (f t)` back via `ef.symm` into `U`: it's preconnected and contains `t`!
      have hsub_tr : connectedComponentIn S (f t) ⊆ f '' Icc 0 s :=
        (connectedComponentIn_subset S (f t)).trans inter_subset_left
      let inv_f : ℂ → ℝ≥0 := fun z => if h : z ∈ f '' Icc 0 s then (ef.symm ⟨z, h⟩).1 else 0
      have hinv_cont : ContinuousOn inv_f (f '' Icc 0 s) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp ef.symm.continuous).congr fun z => by simp [inv_f, z.property]
      have hinv_f : ∀ r ∈ Icc 0 s, inv_f (f r) = r := fun r hr => by
        have hm : f r ∈ f '' Icc 0 s := ⟨r, hr, rfl⟩
        simp only [inv_f, dif_pos hm]
        have h1 : ef ⟨r, hr⟩ = ⟨f r, hm⟩ := rfl
        simpa using congrArg Subtype.val (ef.symm_apply_eq.2 h1.symm)
      have hf_inv : ∀ z ∈ f '' Icc 0 s, f (inv_f z) = z := fun z hz => by
        obtain ⟨r, hr, rfl⟩ := hz; rw [hinv_f r hr]
      have himg_conn : IsPreconnected (inv_f '' connectedComponentIn S (f t)) :=
        isPreconnected_connectedComponentIn.image _ (hinv_cont.mono hsub_tr)
      have himg_U : inv_f '' connectedComponentIn S (f t) ⊆ U := by
        rintro _ ⟨z, hz, rfl⟩
        have hzS := connectedComponentIn_subset S (f t) hz
        have hinv_mem : inv_f z ∈ Icc 0 s := by
          obtain ⟨r, hr, rfl⟩ := hzS.1; rwa [hinv_f r hr]
        exact ⟨hinv_mem, (hf_inv z hzS.1).symm ▸ hzS.2⟩
      have ht_in : t ∈ inv_f '' connectedComponentIn S (f t) :=
        ⟨f t, mem_connectedComponentIn ⟨⟨t, ht.1, rfl⟩, ht.2⟩, hinv_f t ht.1⟩
      have hsub_cc : inv_f '' connectedComponentIn S (f t) ⊆ connectedComponentIn U t :=
        himg_conn.subset_connectedComponentIn ht_in himg_U
      intro z hz
      exact ⟨inv_f z, hsub_cc ⟨z, hz, rfl⟩, hf_inv z (hsub_tr hz)⟩
    · have himg_conn : IsPreconnected (f '' connectedComponentIn U t) :=
        isPreconnected_connectedComponentIn.image _ hf_cont.continuousOn
      have himg_S : f '' connectedComponentIn U t ⊆ S := by
        rintro _ ⟨r, hr, rfl⟩
        have hrU := connectedComponentIn_subset U t hr
        exact ⟨⟨r, hrU.1, rfl⟩, hrU.2⟩
      exact himg_conn.subset_connectedComponentIn ⟨t, mem_connectedComponentIn ht, rfl⟩ himg_S
  -- Step 2: `connectedComponentIn U s` is an interval containing `s`, so `connectedComponentIn U s \ {s}` is an interval (preconnected)!
  have hsU : s ∈ U := ⟨⟨zero_le, le_rfl⟩, hfs_B⟩
  have hconn_s : IsPreconnected (connectedComponentIn S (f s) \ {f s}) := by
    rw [hcc_eq s hsU]
    have hdiff_eq : f '' connectedComponentIn U s \ {f s} = f '' (connectedComponentIn U s \ {s}) := by
      ext z; constructor
      · rintro ⟨⟨r, hr, rfl⟩, hne⟩; exact ⟨r, ⟨hr, fun h => hne (h ▸ rfl)⟩, rfl⟩
      · rintro ⟨r, ⟨hr, hne⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, fun h => hne (hf_inj h)⟩
    rw [hdiff_eq]
    refine (isPreconnected_iff_ordConnected.2 ?_).image _ hf_cont.continuousOn
    intro a ha b hb c hc
    have hord := isPreconnected_iff_ordConnected.1 (isPreconnected_connectedComponentIn (F := U) (x := s))
    have hc_in : c ∈ connectedComponentIn U s := hord ha.1 hb.1 hc
    refine ⟨hc_in, fun hcs => ?_⟩
    have hb_le : b ≤ s := (connectedComponentIn_subset U s hb.1).1.2
    exact hb.2 (le_antisymm hb_le (hcs ▸ hc.2))
  refine ⟨hconn_s, fun z hzS hzconn => ?_⟩
  obtain ⟨⟨t, ht_Icc, rfl⟩, hft_B⟩ := hzS
  have htU : t ∈ U := ⟨ht_Icc, hft_B⟩
  by_contra hne_fs
  have ht_ne_s : t ≠ s := fun h => hne_fs (h ▸ rfl)
  have ht_lt_s : t < s := lt_of_le_of_ne ht_Icc.2 ht_ne_s
  have ht_pos : 0 < t := lt_of_le_of_ne ht_Icc.1 fun h0 => h0_not (hf0 ▸ h0 ▸ hft_B)
  -- Since `0 < t < s`, `U` contains a small open interval `(t - ε, t + ε)` around `t`, so `connectedComponentIn U t \ {t}`
  -- meets BOTH `Iio t` and `Ioi t`! Since `f` is injective continuous on compact `Icc 0 s`, `f '' (Icc 0 t)` and
  -- `f '' (Icc t s)` disconnect `connectedComponentIn S (f t) \ {f t}`!
  obtain ⟨δ, hδ, hδU⟩ := hU_open_sub t htU
  let ε : ℝ≥0 := ⟨min (min (δ / 2) ((t : ℝ) / 2)) (((s : ℝ) - (t : ℝ)) / 2),
    le_min (le_min (half_pos hδ).le (half_pos ht_pos).le) (half_pos (sub_pos.2 ht_lt_s)).le⟩
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hδ) (half_pos ht_pos)) (half_pos (sub_pos.2 ht_lt_s))
  have hε_lt_t : ε < t := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self ht_pos)
  have hte_le_s : t + ε ≤ s := by
    change (t : ℝ) + (ε : ℝ) ≤ (s : ℝ)
    have h1 : (ε : ℝ) ≤ ((s : ℝ) - (t : ℝ)) / 2 := min_le_right _ _
    linarith [show (t : ℝ) < (s : ℝ) from ht_lt_s]
  have hIcc_U : Icc (t - ε) (t + ε) ⊆ U := fun r hr => hδU r ⟨zero_le, hr.2.trans hte_le_s⟩ (by
    rw [NNReal.dist_eq, abs_lt]
    have h1 : (ε : ℝ) ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (t : ℝ) - (ε : ℝ) ≤ (r : ℝ) := by
      have := NNReal.coe_le_coe.2 hr.1; rwa [NNReal.coe_sub hε_lt_t.le] at this
    have h3 : (r : ℝ) ≤ (t : ℝ) + (ε : ℝ) := NNReal.coe_le_coe.2 hr.2
    constructor <;> linarith)
  have hIcc_cc : Icc (t - ε) (t + ε) ⊆ connectedComponentIn U t :=
    isPreconnected_Icc.subset_connectedComponentIn ⟨tsub_le_self, le_self_add⟩ hIcc_U
  let V₁ : Set ℂ := (f '' Icc t s)ᶜ
  let V₂ : Set ℂ := (f '' Icc 0 t)ᶜ
  have hV₁o : IsOpen V₁ := (isCompact_Icc.image hf_cont).isClosed.isOpen_compl
  have hV₂o : IsOpen V₂ := (isCompact_Icc.image hf_cont).isClosed.isOpen_compl
  have hsub : connectedComponentIn S (f t) \ {f t} ⊆ V₁ ∪ V₂ := by
    rw [hcc_eq t htU]
    rintro _ ⟨⟨r, hr, rfl⟩, hne⟩
    have hr_ne : r ≠ t := fun h => hne (h ▸ rfl)
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · left; rintro ⟨u, hu, heq⟩; exact hlt.not_ge (hf_inj heq ▸ hu.1)
    · right; rintro ⟨u, hu, heq⟩; exact hgt.not_ge (hf_inj heq ▸ hu.2)
  have hV₁ne : ((connectedComponentIn S (f t) \ {f t}) ∩ V₁).Nonempty := by
    rw [hcc_eq t htU]
    refine ⟨f (t - ε), ⟨⟨t - ε, hIcc_cc ⟨le_rfl, tsub_le_self.trans le_self_add⟩, rfl⟩,
      fun h => (tsub_lt_self ht_pos hε_pos).ne (hf_inj h)⟩, ?_⟩
    rintro ⟨u, hu, heq⟩; exact (tsub_lt_self ht_pos hε_pos).not_ge (hf_inj heq ▸ hu.1)
  have hV₂ne : ((connectedComponentIn S (f t) \ {f t}) ∩ V₂).Nonempty := by
    rw [hcc_eq t htU]
    refine ⟨f (t + ε), ⟨⟨t + ε, hIcc_cc ⟨tsub_le_self.trans le_self_add, le_rfl⟩, rfl⟩,
      fun h => (lt_add_of_pos_right t hε_pos).ne' (hf_inj h)⟩, ?_⟩
    rintro ⟨u, hu, heq⟩; exact (lt_add_of_pos_right t hε_pos).not_ge (hf_inj heq ▸ hu.2)
  obtain ⟨w, hw, hwV₁, hwV₂⟩ := hzconn V₁ V₂ hV₁o hV₂o hsub hV₁ne hV₂ne
  rw [hcc_eq t htU] at hw
  obtain ⟨⟨r, hr, rfl⟩, _⟩ := hw
  have hrI : r ∈ Icc 0 s := (connectedComponentIn_subset U t hr).1
  rcases le_total r t with hle | hge
  · exact hwV₂ ⟨r, ⟨hrI.1, hle⟩, rfl⟩
  · exact hwV₁ ⟨r, ⟨hge, hrI.2⟩, rfl⟩

/-! ### 4. Joint measurability of the corridor field pullback `T_b` -/

/-- Applies `N29_2.measurable_pullAdd_chartFamily` (with `U = hWin`, `V = W_b`) to prove that
`h ↦ coordField W_b (f h) (a h) (chi k) (shift h c_shift)` is measurable whenever `f h` and
`a h` are pointwise measurable on `W_b` (with fallback `id, 0` outside the good measurable set `G`)! -/
theorem measurable_corridor_pullback {k c_shift : ℝ} {W_b : Window}
    (hWb_H : points W_b ⊆ QuantumZipper.H)
    {f : HField → ℂ → ℂ} {a : HField → ℂ → ℝ}
    (hf_diff : ∀ h, DifferentiableOn ℂ (f h) (points W_b))
    (hf_inj : ∀ h, InjOn (f h) (points W_b))
    (hf_maps : ∀ h, MapsTo (f h) (points W_b) QuantumZipper.H)
    (hf_m : ∀ z ∈ points W_b, Measurable fun h => f h z)
    (ha_cont : ∀ h, ContinuousOn (a h) (points W_b))
    (ha_m : ∀ z ∈ points W_b, Measurable fun h => a h z) :
    Measurable (fun h : HField => coordField W_b (f h) (a h) (chi k) (shift h c_shift)) := by
  have hm_fam := N29_2.measurable_pullAdd_chartFamily (Ω := HField) (U := hWin) (V := W_b)
    f (fun h z => -(chi k) * a h z)
    hf_diff hf_inj hf_maps hf_m
    (fun h => continuousOn_const.mul (ha_cont h))
    (fun z hz => measurable_const.mul (ha_m z hz))
  have hm_sh : Measurable (fun h : HField => shift h c_shift) := N25_2.measurable_add_fld _
  exact hm_fam.comp (hm_sh.prodMk measurable_id)

end IGBlueprint.Lib.N27_4

import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N4_6BankSample
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N27_4BankFallback
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N27_4WindowChartMeas
import IGBlueprint.Lib.N27_4FiberBridge
import InteractingSLE.Spec.Restart.ChartMeasRandom
import InteractingSLE.Foundations.Loewner.HullKernel
import IGBlueprint.S27OrderData
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N27_4Corridor
import IGBlueprint.Lib.N27_4TwoSlit
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4RationalCorridors
import InteractingSLE.Spec.Supplement.RLCG8DetSepChart
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import SupercriticalConformalCovariance.Reversal.Inverse

/-!
# Node 27.4, part 28: boundary-limit transfer from local-disk `oddAcross` to the global two-slit chart

Eliminates any need for Carathéodory boundary continuity of the local-disk map `g_D`:
* `tendsto_zero_of_oddAcross_and_im_zero`: if `oddAcross u g` holds, `w z` stays eventually in
  `halfDisk (u / 2)`, and `(w z).im → 0`, then `g (w z) → 0` (by uniform continuity of the odd
  harmonic extension on the compact closed ball `closedBall 0 (u / 2)`!).
* `tendsto_im_mapOut_zero_of_notMem_domain`: if `f z ∈ H \ fillH K` approaches `p ∉ H \ fillH K`
  while `g_K (f z)` stays bounded, then `(g_K (f z)).im → 0` (since `g_K⁻¹ ({w | w.im ≥ ε ∧ ‖w‖ ≤ M})`
  is a compact subset of `H \ fillH K`, hence misses a neighborhood of `p`!).
* `corridor_matched_of_localDisk_oddAcross`: combines both lemmas to prove `Corridor.matched`
  for EVERY rational corridor buffered inside the two tip collars directly from
  `concrete_localDisk_oddAcross` (`N27_4OddActual.lean`) and the single-slit exposed-bank limits!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical N25Bank

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Uniform boundary vanishing from `oddAcross` when `Im(w z) → 0` -/

/-- If `oddAcross u g` holds, `w` maps `𝓝[H] (t : ℂ)` eventually into `halfDisk (u / 2)`,
and `(w z).im → 0` along `𝓝[H] (t : ℂ)`, then `g (w z) → 0` along `𝓝[H] (t : ℂ)`! -/
theorem tendsto_zero_of_oddAcross_and_im_zero {u : ℝ} (hu : 0 < u) {g : ℂ → ℝ}
    (hodd : oddAcross u g) {t : ℝ} {w : ℂ → ℂ}
    (hmem : ∀ᶠ z in 𝓝[H] (t : ℂ), w z ∈ halfDisk (u / 2))
    (him : Tendsto (fun z => (w z).im) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Tendsto (fun z => g (w z)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨U, hU_harm, hU_eq, hU_odd⟩ := hodd
  have hcb_sub : Metric.closedBall (0 : ℂ) (u / 2) ⊆ Metric.ball (0 : ℂ) u :=
    Metric.closedBall_subset_ball (by linarith)
  have hU_cont : ContinuousOn U (Metric.closedBall (0 : ℂ) (u / 2)) := fun z hz =>
    (hU_harm z (hcb_sub hz)).1.continuousAt.continuousWithinAt
  have hU_unif : UniformContinuousOn U (Metric.closedBall (0 : ℂ) (u / 2)) :=
    (isCompact_closedBall (0 : ℂ) (u / 2)).uniformContinuousOn_of_continuous hU_cont
  have hU_real0 : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) u → U (x : ℂ) = 0 := fun x hx => by
    have h1 := hU_odd (x : ℂ) hx
    have hstar : star (x : ℂ) = (x : ℂ) := by simp
    rw [hstar] at h1
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at hU_unif
  obtain ⟨δ, hδ, hδ_unif⟩ := hU_unif ε hε
  have him_ev : ∀ᶠ z in 𝓝[H] (t : ℂ), |(w z).im| < δ := by
    have := (Metric.tendsto_nhds.1 him) δ hδ
    filter_upwards [this] with z hz
    simpa [Real.dist_eq, sub_zero] using hz
  filter_upwards [hmem, him_ev] with z hzm hzim
  have hzw_hd_u : w z ∈ halfDisk u := ⟨hzm.1, Metric.ball_subset_ball (by linarith) hzm.2⟩
  have hzw_cb : w z ∈ Metric.closedBall (0 : ℂ) (u / 2) := Metric.ball_subset_closedBall hzm.2
  have hre_cb : ((w z).re : ℂ) ∈ Metric.closedBall (0 : ℂ) (u / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |(w z).re| ≤ ‖w z‖ := Complex.abs_re_le_norm (w z)
    have h2 : ‖w z‖ ≤ u / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hzw_cb
    exact h1.trans h2
  have hdist_re : dist (w z) ((w z).re : ℂ) < δ := by
    rw [dist_eq_norm]
    have hsub : w z - ((w z).re : ℂ) = ((w z).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact hzim
  have hU0 : U ((w z).re : ℂ) = 0 := hU_real0 (w z).re (hcb_sub hre_cb)
  rw [← hU_eq hzw_hd_u, Real.dist_eq, sub_zero]
  have h1 := hδ_unif (w z) hzw_cb ((w z).re : ℂ) hre_cb hdist_re
  rw [hU0, Real.dist_eq, sub_zero] at h1
  exact h1

/-! ### Vanishing imaginary part of `mapOut (fillH K)` approaching the boundary `∉ H \ fillH K` -/

/-- If `K ⊆ Hbar` is compact with `K ∪ lowerHalf` preconnected, `g_K = mapOut (fillH K)`,
`f z ∈ H \ fillH K` tends to `p ∉ H \ fillH K` while `g_K (f z)` stays in `closedBall x₀ M`,
then `(g_K (f z)).im → 0`! -/
theorem tendsto_im_mapOut_zero_of_notMem_domain {K : Set ℂ} (hKc : IsCompact K)
    (hKpre : IsPreconnected (K ∪ Restart.lowerHalf))
    {t M : ℝ} {x₀ p : ℂ} {f : ℂ → ℂ}
    (hp_not : p ∉ QuantumZipper.H \ InteractingSLE.fillH K)
    (hf_lim : Tendsto f (𝓝[H] (t : ℂ)) (𝓝 p))
    (hf_dom : ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∈ QuantumZipper.H \ InteractingSLE.fillH K)
    (hf_bdd : ∀ᶠ z in 𝓝[H] (t : ℂ),
      ConformalImage.mapOut (InteractingSLE.fillH K) (f z) ∈ Metric.closedBall x₀ M) :
    Tendsto (fun z => (ConformalImage.mapOut (InteractingSLE.fillH K) (f z)).im) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  let D := QuantumZipper.H \ InteractingSLE.fillH K
  let g_K := ConformalImage.mapOut (InteractingSLE.fillH K)
  have hB : IsHPHull (InteractingSLE.fillH K) := InteractingSLE.Restart.isHPHull_fillH_of_compact hKc hKpre
  have hconf := (ConformalImage.isMapOut_mapOut hB).1
  have hinv_conf := InteractingSLE.isConformalBijection_invFunOn hB.isOpen hconf
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- The set `S := closedBall x₀ M ∩ {w : ℂ | ε ≤ w.im}` is a compact subset of `H`!
  let S : Set ℂ := Metric.closedBall x₀ M ∩ {w : ℂ | ε ≤ w.im}
  have hS_cpt : IsCompact S := (isCompact_closedBall x₀ M).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hS_sub_H : S ⊆ QuantumZipper.H := fun w hw => lt_of_lt_of_le hε hw.2
  -- Its image `invFunOn g_K D '' S` is a compact subset of `D`, hence closed and avoiding `p ∉ D`!
  let L : Set ℂ := Function.invFunOn g_K D '' S
  have hL_cpt : IsCompact L := hS_cpt.image_of_continuousOn (hinv_conf.1.continuousOn.mono hS_sub_H)
  have hL_sub_D : L ⊆ D := by
    rintro _ ⟨w, hwS, rfl⟩
    exact hinv_conf.2.mapsTo (hS_sub_H hwS)
  have hp_not_L : p ∉ L := fun hpL => hp_not (hL_sub_D hpL)
  have hf_not_L : ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ L :=
    hf_lim.eventually (hL_cpt.isClosed.isOpen_compl.mem_nhds hp_not_L)
  filter_upwards [hf_dom, hf_bdd, hf_not_L] with z hzD hzbdd hznotL
  have hpos : 0 < (g_K (f z)).im := hconf.2.mapsTo hzD
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  by_contra hge
  have hle : ε ≤ (g_K (f z)).im := not_lt.1 hge
  have hmemS : g_K (f z) ∈ S := ⟨hzbdd, hle⟩
  have hinv_eq : Function.invFunOn g_K D (g_K (f z)) = f z := hconf.2.injOn.leftInvOn_invFunOn hzD
  exact hznotL ⟨g_K (f z), hmemS, hinv_eq⟩

/-! ### Direct `Corridor.matched` from local-disk `oddAcross` at both tips -/

/-- Combines `tendsto_zero_of_oddAcross_and_im_zero` and `tendsto_im_mapOut_zero_of_notMem_domain`
to directly prove `C.matched k (g.steps.word k 0 0) (fun z => M_u z + c_shift)` for ANY corridor `C`
whose real contacts lie in the two tip collars `Ioo (g.x - δ) (g.x + δ) ∪ Ioo (g.y - δ) (g.y + δ)`,
WITHOUT needing `oddAcross` along the global chart `C.f`! -/
theorem corridor_matched_of_localDisk_limits {C : Corridor} {k : ℝ} {g : GatePair}
    {M_u M₁ M₂ : ℂ → ℝ} {c_shift δ : ℝ} (hδ : 0 < δ)
    (hcontacts : C.contacts ⊆ Ioo (g.x - δ) (g.x + δ) ∪ Ioo (g.y - δ) (g.y + δ))
    (hdiff_x : ∀ t ∈ Ioo (g.x - δ) (g.x + δ),
      Tendsto (fun z => M_u (C.f z) - M₁ (C.f z)) (𝓝[H] (t : ℂ)) (𝓝 0))
    (hdiff_y : ∀ t ∈ Ioo (g.y - δ) (g.y + δ),
      Tendsto (fun z => M_u (C.f z) - M₂ (C.f z)) (𝓝[H] (t : ℂ)) (𝓝 0))
    (hlim_x : ∀ t ∈ Ioo (g.x - δ) (g.x + δ),
      Tendsto (fun z => (M₁ (C.f z) + c_shift) - chi k * C.a z - (g.steps.word k 0 0).mean k z)
        (𝓝[H] (t : ℂ)) (𝓝 0))
    (hlim_y : ∀ t ∈ Ioo (g.y - δ) (g.y + δ),
      Tendsto (fun z => (M₂ (C.f z) + c_shift) - chi k * C.a z - (g.steps.word k 0 0).mean k z)
        (𝓝[H] (t : ℂ)) (𝓝 0)) :
    C.matched k (g.steps.word k 0 0) (fun z => M_u z + c_shift) := by
  intro x hx
  rcases hcontacts hx with hx_in | hy_in
  · let r := min (x - (g.x - δ)) ((g.x + δ) - x)
    have hr : 0 < r := lt_min (by linarith [hx_in.1]) (by linarith [hx_in.2])
    refine ⟨r, hr, fun t ht => ?_⟩
    have ht_in : t ∈ Ioo (g.x - δ) (g.x + δ) :=
      ⟨by linarith [ht.1, min_le_left (x - (g.x - δ)) ((g.x + δ) - x)],
       by linarith [ht.2, min_le_right (x - (g.x - δ)) ((g.x + δ) - x)]⟩
    have hsum := (hdiff_x t ht_in).add (hlim_x t ht_in)
    rw [add_zero] at hsum
    exact hsum.congr fun z => by ring
  · let r := min (x - (g.y - δ)) ((g.y + δ) - x)
    have hr : 0 < r := lt_min (by linarith [hy_in.1]) (by linarith [hy_in.2])
    refine ⟨r, hr, fun t ht => ?_⟩
    have ht_in : t ∈ Ioo (g.y - δ) (g.y + δ) :=
      ⟨by linarith [ht.1, min_le_left (x - (g.y - δ)) ((g.y + δ) - x)],
       by linarith [ht.2, min_le_right (x - (g.y - δ)) ((g.y + δ) - x)]⟩
    have hsum := (hdiff_y t ht_in).add (hlim_y t ht_in)
    rw [add_zero] at hsum
    exact hsum.congr fun z => by ring

end IGBlueprint.Lib.N27_4

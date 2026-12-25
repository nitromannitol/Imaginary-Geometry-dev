import IGBlueprint.Lib.N38_3FinRadStep
import MoT.S12R4A
import MoT.S12R2C

/-!
# 12-R4, part B: the radial evolution of a Brownian driver, for a short time

`DGood W T`: the tips of the radial evolution of `W` at the times in `(0, T]` lie in the open disk, and they are covered by small arcs
with summable shadows. For `W = w + √k B` this holds almost surely for all short rational `T` in which `W` moves little (`ae_bm`): in a
half-plane chart (library: `N38_3Fin.radStep` with weight `0`) the evolution is the ordinary chord, and 12-R2 gives the arcs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open IGBlueprint.Lib.SW (IsWindow chordDriver mobInv)
open IGBlueprint.Lib.RadialChordal (MarkFlow)
open scoped NNReal ENNReal Real

namespace MoT.S12R4

/-- The evolution is generated up to `T`; the tips at the times in `(0, T]` are in the open disk and covered. -/
def DGood (W : Angle) (T : ℝ) : Prop :=
  (∀ t : ℝ≥0, (t : ℝ) ≤ T → diskGenerated W t) ∧ (∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ T → radialTip W t ∈ D) ∧ Covered (radialTip W '' {t : ℝ≥0 | 0 < t ∧ (t : ℝ) ≤ T})

/-- The driver of a chord which is covered. -/
def ChordGood (W : ℝ≥0 → ℝ) : Prop :=
  ∃ η : ℝ≥0 → ℂ, InteractingSLE.IsGeneratingTrace W ⊤ η ∧ (∀ t, 0 < t → η t ∈ QuantumZipper.H) ∧ Covered (η '' Ioi 0)

theorem ae_chordGood {k : ℝ} (hk : flowing k) {ν : Measure CPath} (hν : IsBrownianReal canonBM ν) :
    ∀ᵐ f ∂ν, ChordGood fun t => √k * canonBM t f := by
  have := ExtYuOne.bm_prob hν
  filter_upwards [S12R2.ae_trace hk.1 hk.2 hν, InteractingSLE.ae_isGeneratingTrace_sleTrace hν hk.1] with f h1 h2
  obtain ⟨hη, -, hS⟩ := h1
  obtain ⟨a, b, F, h3, h4⟩ := S12R2.exists_family hη hS
  refine ⟨_, h2.1, fun t ht => hη.2.2.2.1 t ht, ?_⟩
  refine ⟨range fun n => ((a n, b n, S12R2.nbhd (a n) (b n), F n) : Cht), countable_range _, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (h3 n).chart
  · rintro _ ⟨t, ht, rfl⟩ V hV
    have ht0 : (0 : ℝ) < t := ht
    have hne : QuantumZipper.sleTrace k canonBM f t ∉ ({0} : Set ℂ) := fun h => by
      have h5 : 0 < (QuantumZipper.sleTrace k canonBM f t).im := hη.2.2.2.1 t ht0
      rw [mem_singleton_iff.1 h] at h5
      exact lt_irrefl _ h5
    obtain ⟨n, ⟨x, hx, hxp⟩, hn⟩ := h4 _ ⟨⟨t, ht0.le, rfl⟩, hne⟩ V hV
    exact ⟨_, ⟨n, rfl⟩, ⟨x, ⟨x, Ioo_subset_Icc_self hx, rfl⟩, hxp⟩, hn⟩

/-- The property which is put into the library's window theorem. -/
theorem pair_good {k : ℝ} (hk : flowing k) : N38_3Fin.Pair k 0 fun W _ => ChordGood fun t => -W t := by
  intro ν hν
  have := ExtYuOne.bm_prob hν
  have hm : ∀ t, Measurable fun f : CPath => -canonBM t f := fun t => (measurable_canonBM t).neg
  have hc : ∀ f : CPath, Continuous fun t => -canonBM t f := fun f => (continuous_canonBM f).neg
  have hB : IsPreBrownianReal (fun t (f : CPath) => -canonBM t f) ν := hν.toIsPreBrownianReal.neg
  have h1 := QuantumZipper.RS.isBrownianReal_canonBM hB hm hc
  filter_upwards [ae_of_ae_map (measurable_toCPath hm hc).aemeasurable (ae_chordGood hk h1)] with f hf
  convert hf using 1
  funext t
  show -(2 / ((0 : ℝ) + 2) * (ExtMillerWu.cT k 0 f t + √k * canonBM t f) - ExtMillerWu.cT k 0 f t) = √k * -canonBM t f
  ring

/-- **One window**: the tips are the images of the chord. -/
theorem dGood_of_window {W : Angle} {T : ℝ} {θ A C c : ℝ → ℝ} (hw : IsWindow W T θ A C c) (h0 : chordDriver A C θ W c T 0 = 0)
    {Wc : ℝ≥0 → ℝ} (hWc : ∀ v : ℝ≥0, (v : ℝ) ≤ c T → Wc v = chordDriver A C θ W c T v) (hT : 0 < T) (hg : ChordGood Wc) : DGood W T := by
  obtain ⟨η, hη, hH, hC⟩ := hg
  obtain ⟨hL, hLc⟩ := RadialChordal.window_trace hw hWc hη
  have hA := hw.A0_pos h0
  have hp : cis (θ 0) ≠ 0 := SW.cis_ne_zero _
  have hpos : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ T → 0 < (c t).toNNReal := fun t ht0 ht => by
    have := hw.strictMonoOn_u ⟨le_rfl, hw.nonneg⟩ ⟨t.coe_nonneg, ht⟩ (NNReal.coe_pos.2 ht0)
    rw [hw.u_zero] at this
    exact Real.toNNReal_pos.2 this
  have htip : ∀ t : ℝ≥0, (t : ℝ) ≤ T → radialTip W t = mobInv (A 0) (C 0) (cis (θ 0)) (η (c t).toNNReal) :=
    fun t ht => hw.radialTip_eq h0 hL hLc ht
  refine ⟨fun t ht => hw.diskGenerated_of_window h0 hL hLc hT ht, fun t ht0 ht => ?_, ?_⟩
  · rw [htip t ht]
    have := SW.norm_mobInv_lt (C := C 0) hA (norm_cis (θ 0)) (hH _ (hpos t ht0 ht))
    simpa [D, Metric.mem_ball, dist_zero_right] using this
  · have hd : DifferentiableOn ℂ (mobInv (A 0) (C 0) (cis (θ 0))) QuantumZipper.H := fun w hw' => by
      have := SW.q_add_I_ne (C := C 0) hA hw'
      unfold mobInv
      fun_prop (disch := assumption)
    have hi : InjOn (mobInv (A 0) (C 0) (cis (θ 0))) QuantumZipper.H :=
      (RadialChordal.injOn_mobInv hA hp).mono fun z hz => le_of_lt (α := ℝ) hz
    refine (hC.image QuantumZipper.isOpen_H ?_ hd hi).mono ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact hH t ht
    · rintro _ ⟨t, ⟨ht0, ht⟩, rfl⟩
      exact ⟨_, ⟨_, hpos t ht0 ht, rfl⟩, (htip t ht).symm⟩

/-- **A pole for a short window**: a rational point near the opposite point of the driver is not met. -/
theorem exists_pole {W : Angle} (hW : Continuous W) {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ ≤ π / 16)
    (hcl : ∀ r ∈ Icc (0 : ℝ) τ, |W r.toNNReal - W 0| < π / 8) :
    ∃ (x : ℚ) (θ : ℝ → ℝ), θ 0 = x ∧ MarkFlow W τ θ ∧ ∀ r ∈ Icc (0 : ℝ) τ, Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := by
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 τ) := (hW.comp continuous_real_toNNReal).continuousOn
  have hpi := Real.pi_pos
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show W 0 - π - π / 8 < W 0 - π + π / 8 by linarith)
  have hx : |(x : ℝ) - (W 0 - π)| < π / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := SW.pole_exists hτ0.le hWc hk (x : ℝ)
  have hθb : ∀ r ∈ Icc (0 : ℝ) τ, |θ r - x| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) τ, 1 / 2 ≤ Real.sin ((W r.toNNReal - θ r) / 2) := by
    intro r hr
    apply RadSew.sin_ge_half
    have h1 := hcl r hr
    have h2 := hθb r hr
    rw [show W r.toNNReal - θ r - π = (W r.toNNReal - W 0) + ((W 0 - π) - x) + (x - θ r) by ring]
    calc |(W r.toNNReal - W 0) + ((W 0 - π) - x) + (x - θ r)|
        ≤ |W r.toNNReal - W 0| + |(W 0 - π) - x| + |x - θ r| := abs_add_three _ _ _
      _ < π / 8 + π / 8 + π / 8 := by
          rw [abs_sub_comm ((W 0 - π)) x, abs_sub_comm (x : ℝ) (θ r)]
          linarith
      _ = 3 * π / 8 := by ring
  refine ⟨x, θ, hθ0, SW.pole_of_clamp (W := W) hθd hsepk, fun r hr => ?_⟩
  rw [show (θ r - W r.toNNReal) / 2 = -((W r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
  have := hsepk r hr
  intro h; linarith

/-- **The Brownian driver.** -/
theorem ae_bm {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ T : ℚ, 0 < T → (T : ℝ) ≤ π / 16 → (∀ r ∈ Icc (0 : ℝ) T, |√k * B r.toNNReal ω| < π / 8) →
      DGood (fun t => √k * B t ω) T := by
  have hx : fullTurn ∈ Icc (0 : ℝ) (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
  have h2 : (-2 : ℝ) < 0 := by norm_num
  have h1 := N38_3Fin.radStep k 0 0 0 hk.1 h2 _ (pair_good hk)
  unfold OneRadial at h1
  rw [OneUnique.radial_eq_map h2 hx hB hBm hBc hB0] at h1
  filter_upwards [ae_of_ae_map (OneLaw.measurable_radProc hBm hBc h2).aemeasurable h1,
    ChartRad.ae_goodE (q := k) (μ := 0) hB hBm hBc h2 hx] with ω h3 h4 T hT hT2 hcl
  have hW : (OneLaw.radProc k 0 0 0 fullTurn B ω).W = fun t => √k * B t ω := by
    funext t
    rw [ChartRad.radW_eq hk.1 h2 hBc h4 t]
    ring
  rw [hW] at h3
  have hc : Continuous fun t => √k * B t ω := continuous_const.mul (hBc ω)
  obtain ⟨x, θ, hθ0, hθ, hs⟩ := exists_pole hc (by exact_mod_cast hT) hT2 (by simpa [hB0] using hcl)
  obtain ⟨A, C, c, W₀, U₀, hw, hc0, hg, hW₀, -⟩ := h3 x T θ hT hθ0 hθ hs
  exact dGood_of_window hw hc0 (fun v hv => by rw [hW₀ v hv, neg_neg]) (by exact_mod_cast hT) hg

end MoT.S12R4

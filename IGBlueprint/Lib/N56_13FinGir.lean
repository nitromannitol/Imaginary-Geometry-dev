import IGBlueprint.Lib.N56_13FinDefs
import IGBlueprint.Lib.ChartGirs
import IGBlueprint.Lib.ChartRad
import IGBlueprint.Lib.N38_3FinNoh
import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N20_1ForceFlow
import InteractingSLE.Spec.Supplement.GW0

/-!
# Node 56.13: from the Brownian driver to the driver with a force

`pln_bm`: a Brownian motion of variance eight has the property `Pln`. `local_pln`: while the gap keeps away from `0` and `2π`, the drift of the
driver is a bounded continuous function of the gap; so by Girsanov the driver is on `[0, N]` equal to a path with `Pln`. `live_force`: with an
open gap the force itself is an alive circle point. `gapStep`: `GapStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_13Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.ChartRad
open IGBlueprint.Lib.N38_6Fin (Vis)
open IGBlueprint.Lib.N38_3Fin (Live live_rat)
open IGBlueprint.Lib.RadialChordal (MarkFlow)

theorem full_mem : (2 * π) ∈ Icc (0 : ℝ) (2 * π) := ⟨by positivity, le_rfl⟩

/-- **The property of the Brownian driver.** -/
theorem pln_bm (hP : PlainStep) {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {b : ℝ≥0 → Ω → ℝ}
    (hb : IsBrownianReal b Q) (hbm : ∀ t, Measurable (b t)) (hbc : ∀ ω, Continuous (b · ω)) (hb0 : ∀ ω, b 0 ω = 0) (w : ℝ) :
    ∀ᵐ ω ∂Q, Pln fun t => w + Real.sqrt 8 * b t ω := by
  have h0 : (-2 : ℝ) < 0 := by norm_num
  have h1 := hP w
  rw [show OneRadial 8 0 0 w fullTurn = _ from OneUnique.radial_eq_map h0 full_mem hb hbm hbc hb0] at h1
  filter_upwards [ae_of_ae_map (measurable_radProc hbm hbc h0).aemeasurable h1,
    ae_goodE (q := 8) (μ := 0) hb hbm hbc h0 full_mem] with ω h2 h3
  have e : (radProc 8 0 0 w (2 * π) b ω).W = fun t => w + Real.sqrt 8 * b t ω := funext fun t => by
    rw [radW_eq (by norm_num) h0 hbc h3 t]; ring
  rwa [e] at h2

/-- `Live` reads the driver only up to the time. -/
theorem live_congr {W W' : Angle} {a T : ℝ} (h : ∀ u : ℝ≥0, (u : ℝ) ≤ T → W u = W' u) (hL : Live W a T) : Live W' a T := by
  obtain ⟨θ, h1, h2, h3⟩ := hL
  have e : ∀ s ∈ Icc (0 : ℝ) T, W s.toNNReal = W' s.toNNReal := fun s hs => h _ (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2)
  exact ⟨θ, h1, fun s hs => by rw [← e s hs]; exact h2 s hs, fun s hs => by rw [← e s hs]; exact h3 s hs⟩

/-- The drift, cut off near the two ends. -/
def dr (μ ε y : ℝ) : ℝ := (8 * μ - Real.cot (max ε (min (2 * π - ε) y) / 2)) / Real.sqrt 8

theorem dr_spec (μ : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ π) : Continuous (dr μ ε) ∧ ∃ M, ∀ y, |dr μ ε y| ≤ M := by
  have hm : ∀ y, max ε (min (2 * π - ε) y) ∈ Icc ε (2 * π - ε) := fun y =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hc : ContinuousOn (fun y : ℝ => (8 * μ - Real.cot (y / 2)) / Real.sqrt 8) (Icc ε (2 * π - ε)) := by
    intro y hy
    have hs : Real.sin (y / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])).ne'
    refine ContinuousAt.continuousWithinAt ?_
    simp only [Real.cot_eq_cos_div_sin]
    exact (continuousAt_const.sub ((by fun_prop : ContinuousAt (fun y : ℝ => Real.cos (y / 2)) y).div
      (by fun_prop : ContinuousAt (fun y : ℝ => Real.sin (y / 2)) y) hs)).div_const _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨hc.comp_continuous (by fun_prop) hm, M, fun y => hM _ (hm y)⟩

/-- **The driver on an interval on which the gap keeps away from the ends.** -/
theorem local_pln (hP : PlainStep) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {μ w x : ℝ}
    (hx : x ∈ Icc 0 (2 * π)) (N : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ π) :
    ∀ᵐ ω ∂P, (∀ t ≤ N, (radProc 8 2 μ w x B ω).oneGap t ∈ Icc ε (2 * π - ε)) →
      ∃ W', Pln W' ∧ ∀ t ≤ N, (radProc 8 2 μ w x B ω).W t = W' t := by
  have hρ : (-2 : ℝ) < 2 := by norm_num
  obtain ⟨hFc, M, hFb⟩ := dr_spec μ hε hε1
  obtain ⟨Q, hQ, βt, hβt, hβtc, hgir⟩ := ChartGirs.exists_girsanov (isFilteredBrownianReal_βS (q := 8) (μ := μ) hB hBm hBc hρ hx 0)
    (continuous_βS hBc 0) (Y := gS 8 2 μ w x B 0) (measurable_gS hBm hBc hρ 0) (continuous_gS hBc hρ 0) hFc hFb N
  have : IsProbabilityMeasure Q := hQ.isProb
  obtain ⟨b, hbm, hbc, hb0, hbB, hbe⟩ := QuantumZipper.RS.exists_good_version0 hβt.1
  filter_upwards [hQ.ac'.ae_le (pln_bm hP hbB hbm hbc hb0 w), hQ.ac'.ae_le hbe, ae_goodE (q := 8) (μ := μ) hB hBm hBc hρ hx]
    with ω h1 h2 h3 h4
  refine ⟨_, h1, fun t ht => ?_⟩
  have hs : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hg := goodGap_gapPath (μ := μ) hBc hρ h3.1 h3.2
  have hci := GapContraction.intervalIntegrable_cot hg.1 (hg.2.2.1 t)
  have e0 : βS B 0 t ω = B t ω := by unfold βS; rw [zero_add, hB0, sub_zero]
  have eg : ∀ s, gS 8 2 μ w x B 0 s ω = gapPath 8 2 μ x B ω s := fun s => by rw [gS_eq_of_fin h3.1, zero_add]
  have eg' : ∀ s, (radProc 8 2 μ w x B ω).oneGap s = gapPath 8 2 μ x B ω s := fun s => by
    rw [← eg]; show _ = _ - _; rw [zero_add]; rfl
  have hint : ∫ s in (0 : ℝ)..t, dr μ ε (gS 8 2 μ w x B 0 s.toNNReal ω) =
      (8 * μ * t - cotInt (gapPath 8 2 μ x B ω) t) / Real.sqrt 8 := by
    have e1 : ∫ s in (0 : ℝ)..t, dr μ ε (gS 8 2 μ w x B 0 s.toNNReal ω) =
        ∫ s in (0 : ℝ)..t, (8 * μ - Real.cot (gapPath 8 2 μ x B ω s.toNNReal / 2)) / Real.sqrt 8 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
      have h5 := h4 s.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht)
      rw [eg'] at h5
      simp only [dr, eg]
      rw [min_eq_right h5.2, max_eq_right h5.1]
    rw [e1, intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const hci,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm (t : ℝ)]
    rfl
  show _ = w + Real.sqrt 8 * b t ω
  rw [h2 t, hgir ω t ht, e0, hint, radW_eq (by norm_num) hρ hBc h3 t]
  field_simp
  ring

/-- **The force is an alive circle point.** -/
theorem live_force {r : Radial} (hV : Continuous (r.V 0)) (hW : Continuous r.W)
    (hf : ∀ t, noCollisionTime r.oneGap t ∧ r.V 0 t = r.V 0 0 + cotInt r.oneGap t) (ho : ∀ t, r.oneGap t ∈ Ioo 0 (2 * π)) (T : ℝ) :
    Live r.W (r.V 0 0) T := by
  have hsin : ∀ t : ℝ≥0, Real.sin (r.oneGap t / 2) ≠ 0 := fun t =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(ho t).1]) (by linarith [(ho t).2])).ne'
  refine ⟨fun t => r.V 0 t.toNNReal, by simp, fun s hs => ?_, fun s _ => hsin _⟩
  have hG : Continuous r.oneGap := hV.sub hW
  let f : ℝ → ℝ := fun u => Real.cot (r.oneGap u.toNNReal / 2)
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    have hs := hsin u.toNNReal
    have h1 : Continuous fun u : ℝ => r.oneGap u.toNNReal / 2 := (hG.comp continuous_real_toNNReal).div_const _
    simp only [f, Real.cot_eq_cos_div_sin]
    exact (Real.continuous_cos.comp h1).continuousAt.div (Real.continuous_sin.comp h1).continuousAt hs
  have h2 : HasDerivWithinAt (fun u : ℝ => r.V 0 0 + ∫ v in (0 : ℝ)..u, f v) (f s) (Icc 0 T) s :=
    ((intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable _ _) (hfc.stronglyMeasurableAtFilter _ _)
      hfc.continuousAt).const_add _).hasDerivWithinAt
  refine h2.congr (fun u hu => ?_) ?_
  · rw [(hf _).2]; unfold cotInt; rw [Real.coe_toNNReal _ hu.1]
  · rw [(hf _).2]; unfold cotInt; rw [Real.coe_toNNReal _ hs.1]

/-- **`GapStep` holds.** -/
theorem gapStep : GapStep := by
  intro hP μ w x hx
  have hρ : (-2 : ℝ) < 2 := by norm_num
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨P, hPr, hB, hP0⟩ := RadTransfer.exists_wiener
  have := hPr
  have hloc : ∀ᵐ r ∂OneRadial 8 2 μ w x, ∀ N n : ℕ, (∀ t ≤ (N : ℝ≥0), r.oneGap t ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1))) →
      ∃ W', Pln W' ∧ ∀ t ≤ (N : ℝ≥0), r.W t = W' t := by
    refine ae_all_iff.2 fun N => ae_all_iff.2 fun n => ?_
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact RadTransfer.ae_radial_of_ae (p := fun r => (∀ t ≤ (N : ℝ≥0), r.oneGap t ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1))) →
      ∃ W', Pln W' ∧ ∀ t ≤ (N : ℝ≥0), r.W t = W' t) h8 hρ hx' hB hP0
      (local_pln hP hB RadTransfer.measurable_canonBM0 RadTransfer.continuous_canonBM0 RadTransfer.canonBM0_zero hx' N (by positivity)
        (by linarith [Real.pi_gt_three]))
  filter_upwards [hloc, N38_3Fin.noHit_interior (q := 8) (ρ := 2) (μ := μ) (w := w) h8 hρ (by unfold avoid; norm_num) hx,
    N20_1.ae_force_regularity (μ := μ) (w := w) h8 hρ hx', N23_1Fin.ae_allGen (μ := μ) (w := w) h8 hρ hx'] with r h1 h2 h3 hA
  rintro z hz - ⟨t, ht, htz⟩
  obtain ⟨a, T, hT, hL⟩ := live_rat hA.cont (t 2).2 (live_force h3.1 hA.cont h3.2.2 h2 (t 2))
  have hT0 : (0 : ℚ) < T := by exact_mod_cast (t 2).2.trans_lt hT
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  have hK : IsCompact (Icc (0 : ℝ≥0) N) := isCompact_Icc
  obtain ⟨u, -, hu⟩ := hK.exists_isMinOn ⟨0, ⟨le_rfl, zero_le⟩⟩ h3.2.1.continuousOn
  obtain ⟨v, -, hv⟩ := hK.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le⟩⟩ h3.2.1.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (r.oneGap u) (2 * π - r.oneGap v) from
    lt_min (h2 u).1 (by linarith [(h2 v).2]))
  obtain ⟨W', hW', he⟩ := h1 N n fun s hs => by
    have k1 : r.oneGap u ≤ r.oneGap s := hu ⟨zero_le, hs⟩
    have k2 : r.oneGap s ≤ r.oneGap v := hv ⟨zero_le, hs⟩
    have k3 := hn.trans_le (min_le_left _ _)
    have k4 := hn.trans_le (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have he' : ∀ s : ℝ≥0, (s : ℝ) ≤ T → r.W s = W' s := fun s hs => he s (by
    rw [← NNReal.coe_le_coe]; exact hs.trans (by simpa using hN))
  have h01 : t 0 < t 1 := ht (by decide)
  have h12 : t 1 < t 2 := ht (by decide)
  have htip : ∀ i, radialTip W' (t i) = z := fun i => by
    have hi : t i ≤ t 2 := ht.monotone (Fin.le_last i)
    rw [← htz i]
    exact (N61_2Fin.tip_congr fun s hs => he' s ((NNReal.coe_le_coe.2 (hs.trans hi)).trans hT.le)).symm
  refine hW' a T hT0 (live_congr he' hL) _ _ _ h01 h12 hT.le ((htip 0).trans (htip 1).symm) ((htip 1).trans (htip 2).symm) ?_
  rw [htip 0]; exact hz

end IGBlueprint.Lib.N56_13Fin

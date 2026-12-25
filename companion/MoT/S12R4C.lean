import IGBlueprint.Lib.N27_1DiskCongr
import MoT.S12R4B

/-!
# 12-R4, part C: windows with positive gap (Girsanov)

While the gap to the force stays in `[δ, 2π - δ]` the drift of the radial driver is bounded, so the driver on `[0, T]` is absolutely
continuous with respect to `√q B` (`ae_ac`). The null set does not depend on the starting data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open IGBlueprint.Lib.ChartRad IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
open scoped NNReal ENNReal Real

namespace MoT.S12R4

/-- The increments of the driver, stopped at `T`. -/
def stp (T : ℝ≥0) (W : Angle) : Angle := fun t => W (min t T) - W 0

theorem continuous_stp {T : ℝ≥0} {W : Angle} (hW : Continuous W) : Continuous (stp T W) :=
  (hW.comp (continuous_id.min continuous_const)).sub continuous_const

theorem measurable_stp (T : ℝ≥0) : Measurable (stp T) :=
  measurable_pi_iff.2 fun t => (measurable_pi_apply (min t T)).sub (measurable_pi_apply 0)

/-- The angle clamped away from the ends. -/
def clampA (δ y : ℝ) : ℝ := max δ (min y (2 * π - δ))

/-- The drift which is removed, over `√q`. -/
def drf (q ρ μ δ y : ℝ) : ℝ := √q * μ - ρ / (2 * √q) * Real.cot (clampA δ y / 2)

theorem clampA_mem {δ : ℝ} (hδ : δ ≤ π) (y : ℝ) : clampA δ y ∈ Icc δ (2 * π - δ) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clampA_eq {δ y : ℝ} (hy : y ∈ Icc δ (2 * π - δ)) : clampA δ y = y := by
  rw [clampA, min_eq_left hy.2, max_eq_right hy.1]

theorem continuousOn_drf0 {q ρ μ δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun y => √q * μ - ρ / (2 * √q) * Real.cot (y / 2)) (Icc δ (2 * π - δ)) := by
  refine continuousOn_const.sub (continuousOn_const.mul ?_)
  have e : (fun y : ℝ => Real.cot (y / 2)) = fun y => Real.cos (y / 2) / Real.sin (y / 2) :=
    funext fun y => Real.cot_eq_cos_div_sin _
  rw [e]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])).ne'

theorem continuous_drf {q ρ μ δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π) : Continuous (drf q ρ μ δ) :=
  (continuousOn_drf0 hδ).comp_continuous (by unfold clampA; fun_prop) (clampA_mem hδ')

theorem bound_drf (q ρ μ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π) : ∃ M, ∀ y, |drf q ρ μ δ y| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_drf0 (q := q) (ρ := ρ) (μ := μ) hδ)
  exact ⟨M, fun y => hM _ (clampA_mem hδ' y)⟩

/-- **Absolute continuity while the gap is positive.** A measurable set of paths which has probability zero for `√q B` stopped at `T`
has probability zero for the increments of the radial driver, on the event that the gap stays in `[δ, 2π - δ]` up to `T`. -/
theorem ae_ac {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) (T : ℝ≥0) {N : Set C(ℝ≥0, ℝ)}
    (hN : ∀ ν : Measure CPath, IsBrownianReal canonBM ν → ∀ᵐ f ∂ν, N20_1T.toC (stp T fun t => √q * canonBM t f) ∉ N)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, (∀ t ≤ T, r.oneGap t ∈ Icc δ (2 * π - δ)) → N20_1T.toC (stp T r.W) ∉ N := by
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  refine RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq hρ hx hB hP0
    (p := fun r => (∀ t ≤ T, r.oneGap t ∈ Icc δ (2 * π - δ)) → N20_1T.toC (stp T r.W) ∉ N) ?_
  set 𝓗s := ChartRad.𝓗 q ρ μ x hBm hBc hρ P 0 with h𝓗s
  obtain ⟨M, hM⟩ := bound_drf q ρ μ hδ hδ'
  obtain ⟨Q, hQ, βt, hβt, hβtc, hgir⟩ := ChartGirs.exists_girsanov (𝓗 := 𝓗s)
    (isFilteredBrownianReal_βS (q := q) (μ := μ) hB hBm hBc hρ hx 0) (continuous_βS hBc 0)
    (Y := gS q ρ μ w x RadTransfer.canonBM0 0) (measurable_gS hBm hBc hρ 0) (continuous_gS hBc hρ 0)
    (continuous_drf (q := q) (ρ := ρ) (μ := μ) hδ hδ') hM T
  have := hQ.isProb
  have hβm : ∀ t, Measurable (βt t) := fun t => (hβt.2.1 t).mono (𝓗s.le t) le_rfl
  have hβB : IsPreBrownianReal βt Q := hβt.1.toIsPreBrownianReal
  have hν := QuantumZipper.RS.isBrownianReal_canonBM hβB hβm hβtc
  have h1 := hQ.ac'.ae_le (ae_of_ae_map (measurable_toCPath hβm hβtc).aemeasurable (hN _ hν))
  filter_upwards [h1, ae_goodE (q := q) (μ := μ) hB hBm hBc hρ hx] with f h2 h3 hgap
  have hsq : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hg := goodGap_gapPath (μ := μ) hBc hρ h3.1 h3.2
  set G := gapPath q ρ μ x RadTransfer.canonBM0 f with hG
  have hgG : ∀ t : ℝ≥0, (radProc q ρ μ w x RadTransfer.canonBM0 f).oneGap t = G t := fun t => by
    have h4 := gS_eq_of_fin (w := w) h3.1 0 t
    rw [zero_add] at h4
    refine Eq.trans ?_ h4
    rw [gS, zero_add]; rfl
  suffices h4 : stp T (radProc q ρ μ w x RadTransfer.canonBM0 f).W = stp T fun t => √q * canonBM t (toCPath βt hβtc f) by
    rw [h4]; exact h2
  have hW := radW_eq (w := w) (μ := μ) hq hρ hBc h3
  have hB0 := RadTransfer.canonBM0_zero f
  have key : ∀ u ≤ T, √q * βt u f = √q * RadTransfer.canonBM0 u f + q * μ * u - ρ / 2 * cotInt G u := by
    intro u hu
    have hint : ∫ s in (0 : ℝ)..(u : ℝ), drf q ρ μ δ (gS q ρ μ w x RadTransfer.canonBM0 0 s.toNNReal f) =
        ∫ s in (0 : ℝ)..(u : ℝ), (√q * μ - ρ / (2 * √q) * Real.cot (G s.toNNReal / 2)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le u.coe_nonneg] at hs
      have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans hu
      show drf q ρ μ δ _ = _
      rw [drf, gS_eq_of_fin h3.1, zero_add, clampA_eq (by rw [← hG, ← hgG]; exact hgap _ hsT)]
    have hci : IntervalIntegrable (fun s : ℝ => Real.cot (G s.toNNReal / 2)) volume 0 u :=
      GapContraction.intervalIntegrable_cot hg.1 (hg.2.2.1 u)
    rw [hgir f u hu, hint, intervalIntegral.integral_sub intervalIntegrable_const (hci.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    show √q * (RadTransfer.canonBM0 (0 + u) f - RadTransfer.canonBM0 0 f + _) = _
    rw [zero_add, hB0, smul_eq_mul, show (∫ s in (0 : ℝ)..(u : ℝ), Real.cot (G s.toNNReal / 2)) = cotInt G u from rfl]
    have h5 : √q * √q = q := Real.mul_self_sqrt hq.le
    field_simp
    linear_combination (2 * u * μ : ℝ) * h5
  have h0 := key 0 zero_le
  funext t
  simp only [stp]
  rw [hW, hW]
  show _ = √q * βt (min t T) f - √q * βt 0 f
  rw [key _ (min_le_right _ _), h0]
  ring

/-- **The null set of the short windows.** -/
theorem exists_null {k : ℝ} (hk : flowing k) {T : ℚ} (hT : 0 < T) (hT2 : (T : ℝ) ≤ π / 16) :
    ∃ N : Set C(ℝ≥0, ℝ), MeasurableSet N ∧
      (∀ ν : Measure CPath, IsBrownianReal canonBM ν →
        ∀ᵐ f ∂ν, N20_1T.toC (stp (T : ℝ).toNNReal fun t => √k * canonBM t f) ∉ N) ∧
      ∀ W : Angle, Continuous W → N20_1T.toC (stp (T : ℝ).toNNReal W) ∉ N →
        (∀ r ∈ Icc (0 : ℝ) T, |W r.toNNReal - W 0| < π / 8) → DGood (fun t => W t - W 0) T := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set T' : ℝ≥0 := (T : ℝ).toNNReal with hT'
  have hTT : (T' : ℝ) = T := Real.coe_toNNReal _ hT0.le
  -- a change of the driver after `T` does not matter
  have hcg : ∀ {W W' : Angle}, EqOn W W' (Iic T') → DGood W T → DGood W' T := by
    intro W W' h ⟨h1, h2, h3⟩
    have hle : ∀ t : ℝ≥0, (t : ℝ) ≤ T → t ≤ T' := fun t ht => by rw [← NNReal.coe_le_coe, hTT]; exact ht
    have ht : ∀ t : ℝ≥0, (t : ℝ) ≤ T → radialTip W t = radialTip W' t := fun t ht => N27_1.DiskCongr.radialTip_congr h (hle t ht)
    refine ⟨fun t h4 => N27_1.DiskCongr.diskGenerated_congr (h.mono (Iic_subset_Iic.2 (hle t h4))) (h1 t h4),
      fun t h4 h5 => ht t h5 ▸ h2 t h4 h5, ?_⟩
    have : radialTip W '' {t : ℝ≥0 | 0 < t ∧ (t : ℝ) ≤ T} = radialTip W' '' {t : ℝ≥0 | 0 < t ∧ (t : ℝ) ≤ T} :=
      image_congr fun t h4 => ht t h4.2
    rwa [← this]
  let Bad : Set C(ℝ≥0, ℝ) := {g | ¬ ((∀ r ∈ Icc (0 : ℝ) T, |g r.toNNReal| < π / 8) → DGood g T)}
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  have hB' : IsBrownianReal canonBM P := by
    refine ⟨hB.toIsPreBrownianReal.congr fun t => ?_, Eventually.of_forall continuous_canonBM⟩
    filter_upwards [hP0] with f hf
    simp [RadTransfer.canonBM0, canonBM, hf]
  let Φ : CPath → C(ℝ≥0, ℝ) := fun f => N20_1T.toC (stp T' fun t => √k * canonBM t f)
  have hΦ : Measurable Φ := N20_1T.measurable_toC.comp ((measurable_stp T').comp
    (measurable_pi_iff.2 fun t => (measurable_canonBM t).const_mul _))
  have hbad : ∀ᵐ f ∂P, Φ f ∉ Bad := by
    filter_upwards [ae_bm hk hB hBm hBc RadTransfer.canonBM0_zero] with f hf
    have hc : Continuous fun t => √k * canonBM t f := continuous_const.mul (continuous_canonBM f)
    have hval : ∀ t ≤ T', (Φ f) t = √k * RadTransfer.canonBM0 t f := fun t ht => by
      show (N20_1T.toC _) t = _
      rw [N20_1T.toC_of_continuous (continuous_stp hc)]
      show √k * canonBM (min t T') f - √k * canonBM 0 f = √k * (canonBM t f - canonBM 0 f)
      rw [min_eq_left ht]; ring
    refine not_not.2 fun hcl => hcg (fun t ht => (hval t ht).symm) (hf T hT hT2 fun r hr => ?_)
    rw [← hval _ (Real.toNNReal_le_toNNReal hr.2)]
    exact hcl r hr
  have : StandardBorelSpace CPath := ExtMillerWu.borel_cpath
  have h1 : (P.map Φ) Bad = 0 := measure_eq_zero_iff_ae_notMem.2 (ExtMillerWu.ae_map_of_ae hΦ (p := fun g => g ∉ Bad) hbad)
  refine ⟨toMeasurable (P.map Φ) Bad, measurableSet_toMeasurable _ _, fun ν hν => ?_, fun W hW hWN hcl => ?_⟩
  · rw [ExtMillerWu.wiener_unique hν hB']
    refine ae_of_ae_map (f := Φ) hΦ.aemeasurable (measure_eq_zero_iff_ae_notMem.1 ?_)
    rw [measure_toMeasurable, h1]
  · have h2 := not_not.1 fun h => hWN (subset_toMeasurable (P.map Φ) Bad h)
    rw [N20_1T.toC_of_continuous (continuous_stp hW)] at h2
    have hval : ∀ t ≤ T', stp T' W t = W t - W 0 := fun t ht => by rw [stp, min_eq_left ht]
    refine hcg (fun t ht => hval t ht) (h2 fun r hr => ?_)
    show |stp T' W r.toNNReal| < _
    rw [hval _ (Real.toNNReal_le_toNNReal hr.2)]
    exact hcl r hr

end MoT.S12R4

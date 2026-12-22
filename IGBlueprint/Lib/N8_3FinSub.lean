import IGBlueprint.Lib.N8_3FinReal
import InteractingSLE.WangWu.SideValues
import InteractingSLE.Spec.Sec7.Lemma71BBound
import InteractingSLE.Spec.Sec2.TerminalPath

/-!
# Node 8.3: sublinear images and occupation of small gaps

For a driving path with infinite lifetime whose Brownian path is sublinear and whose weights have
sums above `-2` on both sides:

* `image_sublinear`: `rightImg W 0 T / T → 0` (and the same for `-W`).
* `occupation`: the time in `(0, T]` at which the gap from the driver to the image of `0+` is less
  than `K` is at most `(K / 2) rightImg W 0 T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow InteractingSLE.Ito
  InteractingSLE.Sec7.Lemma71B

theorem twoSeed_linear (rL rR : ℝ) : ∃ α β : ℝ, ∀ S C, twoSeedBound rL rR S C =
    α * C + β * capConst S := by
  refine ⟨((1 + rL / 2) + max rL 0 / 2) / ((1 + rL / 2) * (1 + rR / 2) - max rL 0 * max rR 0 / 4) +
      ((1 + rR / 2) + max rR 0 / 2) / ((1 + rR / 2) * (1 + rL / 2) - max rR 0 * max rL 0 / 4),
    ((1 + rL / 2) * (|rR| / 2 + max rL 0 / 2) + max rL 0 / 2 * (|rL| / 2 + max rR 0 / 2)) /
        ((1 + rL / 2) * (1 + rR / 2) - max rL 0 * max rR 0 / 4) +
      ((1 + rR / 2) * (|rL| / 2 + max rR 0 / 2) + max rR 0 / 2 * (|rR| / 2 + max rL 0 / 2)) /
        ((1 + rR / 2) * (1 + rL / 2) - max rR 0 * max rL 0 / 4), fun S C => ?_⟩
  simp only [twoSeedBound, eOne, eTwo]
  ring

variable {κ : ℝ} {nL nR : ℕ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ}
  {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}

/-- A right image starts and stays within its mark of the image of `0+`. -/
theorem img_near {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ rightImg g x t - rightImg g 0 t ∧ rightImg g x t - rightImg g 0 t ≤ x := by
  have h1 := rightImg_mono_index hg ht hx
  have h2 := InteractingSLE.Restart.FCDet.rightImg_sub_anti hg hx le_rfl ht
  rw [rightImg_zero hg h0 hx, rightImg_zero hg h0 le_rfl] at h2
  constructor <;> linarith

theorem sum_near {n : ℕ} {ρ x v : Fin n → ℝ} {V : ℝ}
    (h : ∀ i, 0 ≤ v i - V ∧ v i - V ≤ x i) :
    |∑ i, ρ i * (v i - x i) - (∑ i, ρ i) * V| ≤ ∑ i, |ρ i| * |x i| := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [show ρ i * (v i - x i) - ρ i * V = ρ i * (v i - V - x i) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := h i
  rw [abs_le, abs_of_nonneg (h1.1.trans h1.2)]
  constructor <;> linarith

/-- The two-sided martingale part differs from `√κ b` by a constant. -/
theorem mart_near (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ⊤) (hw : Continuous w) :
    ∀ t : ℝ, 0 ≤ t → |rpath w t - (∑ i, ρL i) / 2 * rightImg (fun s => -rpath w s) 0 t +
      (∑ i, ρR i) / 2 * rightImg (rpath w) 0 t| ≤
        √κ * |b t.toNNReal| + (∑ i, |ρL i| * |xL i|) + ∑ i, |ρR i| * |xR i| := by
  intro t ht
  obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, (u : ℝ) = t := ⟨⟨t, ht⟩, rfl⟩
  have hg : Continuous (rpath w) := hw.comp continuous_real_toNNReal
  have hg0 : rpath w 0 = 0 := by simpa [rpath] using h.1
  have hu : (u : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have hxR : ∀ i, 0 ≤ xR i := fun i => by
    have := h.isForcePath.w_le_vR h0 i
    rwa [h.1, h.2.2.1] at this
  have hxL : ∀ i, 0 ≤ -xL i := fun i => by
    have := h.isForcePath.vL_le_w h0 i
    rw [h.1, h.2.1] at this
    linarith
  have hN := h.isForcePath.w_eq_N1 h.driverEq hu
  have hR := sum_near (ρ := ρR) (x := xR) (v := fun i => vR i u) (V := rightImg (rpath w) 0 u)
    fun i => by
      show 0 ≤ vR i u - _ ∧ vR i u - _ ≤ _
      rw [WangWu.vR_eq_rightImg h hw hu i]
      exact img_near hg hg0 (hxR i) u.coe_nonneg
  have hL := sum_near (ρ := ρL) (x := fun i => -xL i) (v := fun i => -vL i u)
    (V := rightImg (fun s => -rpath w s) 0 u) fun i => by
      show 0 ≤ -vL i u - _ ∧ -vL i u - _ ≤ _
      rw [WangWu.vL_eq_neg_rightImg h hw hu i, neg_neg]
      exact img_near hg.neg (by simp [hg0]) (hxL i) u.coe_nonneg
  have e : ∑ i, ρL i * (-vL i u - -xL i) = -∑ i, ρL i * (vL i u - xL i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [abs_neg] at hL
  rw [e] at hL
  rw [Real.toNNReal_coe, rpath_coe, hN]
  have hb : |√κ * b u| = √κ * |b u| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hSL : 0 ≤ ∑ i, |ρL i| * |xL i| := Finset.sum_nonneg fun i _ => by positivity
  have hSR : 0 ≤ ∑ i, |ρR i| * |xR i| := Finset.sum_nonneg fun i _ => by positivity
  have h1 := abs_le.1 hR
  have h2 := abs_le.1 hL
  have h3 := abs_le.1 hb.le
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem tendsto_capConst : Tendsto (fun T : ℝ => capConst T / T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => T⁻¹ + 2 * (√T)⁻¹) atTop (𝓝 (0 + 2 * 0)) :=
    tendsto_inv_atTop_zero.add ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 2)
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hs : √T * √T = T := Real.mul_self_sqrt hT.le
  have h0 : √T ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  unfold capConst
  rw [add_div, one_div]
  congr 1
  rw [mul_div_assoc]
  congr 1
  rw [eq_div_iff hT.ne']
  nth_rewrite 2 [← hs]
  field_simp

/-- **The images of `0±` grow sublinearly.** -/
theorem image_sublinear (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ⊤) (hw : Continuous w)
    (hL : -2 < ∑ i, ρL i) (hR : -2 < ∑ i, ρR i)
    (hb : ∀ ε > 0, ∃ C, ∀ u : ℝ≥0, |b u| ≤ C + ε * u) :
    Tendsto (fun T : ℝ => rightImg (rpath w) 0 T / T) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ => rightImg (fun s => -rpath w s) 0 T / T) atTop (𝓝 0) := by
  have hg : Continuous (rpath w) := hw.comp continuous_real_toNNReal
  have hg0 : rpath w 0 = 0 := by simpa [rpath] using h.1
  obtain ⟨α, β, hαβ⟩ := twoSeed_linear (∑ i, ρL i) (∑ i, ρR i)
  set D := (∑ i, |ρL i| * |xL i|) + ∑ i, |ρR i| * |xR i| with hD
  have hbd : ∀ ε > 0, ∃ C, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc 0 T,
      |rpath w t| ≤ |α| * (C + ε * T) + β * capConst T := by
    intro ε hε
    have hκ : 0 < √κ + 1 := by positivity
    obtain ⟨C, hC⟩ := hb (ε / (√κ + 1)) (by positivity)
    have hC0 : 0 ≤ C := by
      have := (abs_nonneg _).trans (hC 0)
      simpa using this
    have hD0 : 0 ≤ D := add_nonneg (Finset.sum_nonneg fun i _ => by positivity)
      (Finset.sum_nonneg fun i _ => by positivity)
    refine ⟨√κ * C + D, by positivity, fun T hT t ht => ?_⟩
    have h1 := abs_le_twoSeedBound (S' := T) (C := √κ * C + D + ε * T) hg hg0 hL hR le_rfl
      (fun s hs => (mart_near h hw s hs.1).trans ?_) ht
    · rw [hαβ] at h1
      have h2 : α * (√κ * C + D + ε * T) ≤ |α| * (√κ * C + D + ε * T) :=
        mul_le_mul_of_nonneg_right (le_abs_self α) (by positivity)
      linarith
    · have h2 := hC s.toNNReal
      rw [Real.coe_toNNReal _ hs.1] at h2
      have h3 : √κ * |b s.toNNReal| ≤ √κ * C + ε * T := by
        calc √κ * |b s.toNNReal| ≤ √κ * (C + ε / (√κ + 1) * s) :=
              mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
          _ = √κ * C + (√κ / (√κ + 1)) * ε * s := by ring
          _ ≤ √κ * C + 1 * ε * T := by
              have h4 : √κ / (√κ + 1) ≤ 1 := by
                rw [div_le_one hκ]
                linarith
              gcongr
              · exact hs.1
              · exact hs.2
          _ = _ := by ring
      linarith
  have key : ∀ g' : ℝ → ℝ, Continuous g' → g' 0 = 0 → (∀ s, |g' s| = |rpath w s|) →
      Tendsto (fun T : ℝ => rightImg g' 0 T / T) atTop (𝓝 0) := by
    intro g' hg' hg0' he
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set ε := δ / (2 * (|α| + 1)) with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨C, hC0, hC⟩ := hbd ε hε
    have hlim : Tendsto (fun T : ℝ => |α| * C / T + (β + 1) * (capConst T / T)) atTop
        (𝓝 (0 + (β + 1) * 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_capConst.const_mul _)
    rw [mul_zero, add_zero] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds (half_pos hδ))).and
      (eventually_gt_atTop 0))
    refine ⟨N, fun T hT => ?_⟩
    obtain ⟨h1, hT0⟩ := hN T hT
    have hbdT := fun u hu => (le_abs_self (g' u)).trans ((he u).le.trans (hC T hT0.le u hu))
    have h00 : 0 ≤ |α| * (C + ε * T) + β * capConst T :=
      (abs_nonneg _).trans (hC T hT0.le 0 ⟨le_rfl, hT0.le⟩)
    obtain ⟨h2, -, h3⟩ := rightImg_mem_of_le hg' hg0' (s := T) (t := T) (S := T)
      ⟨hT0.le, le_rfl⟩ le_rfl h00 hbdT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h2 hT0.le), div_lt_iff₀ hT0]
    have h4 : (|α| * C / T + (β + 1) * (capConst T / T)) * T < δ / 2 * T :=
      mul_lt_mul_of_pos_right h1 hT0
    rw [add_mul, div_mul_cancel₀ _ hT0.ne', mul_assoc, div_mul_cancel₀ _ hT0.ne'] at h4
    have h5 : |α| * ε ≤ δ / 2 := by
      rw [hεdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg α]
    nlinarith
  exact ⟨key _ hg hg0 fun _ => rfl, key _ hg.neg (by simp [hg0]) fun s => abs_neg _⟩

/-- **Small gaps occupy little time.** -/
theorem occupation (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR b ⊤) (hw : Continuous w)
    {j : Fin nR} (hj : xR j = 0) {K : ℝ} (hK : 0 < K) {T : ℝ} (hT : 0 ≤ T) :
    volume {s | s ∈ Ioc 0 T ∧ gapR (rpath w) s < K} ≤
      ENNReal.ofReal (K / 2 * rightImg (rpath w) 0 T) := by
  have hv : ∀ s : ℝ, 0 ≤ s → vR j s.toNNReal = rightImg (rpath w) 0 s := fun s hs => by
    have := WangWu.vR_eq_rightImg h hw (t := s.toNNReal) ENNReal.coe_lt_top j
    rwa [hj, Real.coe_toNNReal _ hs] at this
  have hint := h.isForcePath.integrable_gapR (t := T.toNNReal) ENNReal.coe_lt_top j
  have heq := h.isForcePath.vR_eq (t := T.toNNReal) ENNReal.coe_lt_top j
  rw [Real.coe_toNNReal _ hT] at hint heq
  rw [hv T hT, hj, zero_add] at heq
  set f : ℝ → ℝ := fun s => 2 / (vR j s.toNNReal - w s.toNNReal) with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => div_nonneg zero_le_two
    (sub_nonneg.2 (h.isForcePath.w_le_vR (t := s.toNNReal) ENNReal.coe_lt_top j))
  have hfi : IntegrableOn f (Ioc 0 T) := by
    have e : f = fun s : ℝ => (-2) * (w s.toNNReal - vR j s.toNNReal)⁻¹ := by
      funext s
      rw [hf]
      show 2 / _ = _
      rw [← neg_sub (w s.toNNReal), div_neg, div_eq_mul_inv]
      ring
    rw [e]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hint).const_mul _
  have h1 : ENNReal.ofReal (K / 2 * rightImg (rpath w) 0 T) =
      ∫⁻ s in Ioc 0 T, ENNReal.ofReal (K / 2 * f s) := by
    rw [heq, intervalIntegral.integral_of_le hT, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hfi.const_mul _)
        (ae_of_all _ fun s => mul_nonneg (by positivity) (hf0 s))]
  have hgc : ContinuousOn (gapR (rpath w)) (Ici 0) :=
    (continuousOn_rightImg (hw.comp continuous_real_toNNReal) 0).sub
      (hw.comp continuous_real_toNNReal).continuousOn
  have hnull := h.isForcePath.volume_collisionR j
  rw [h1]
  calc volume {s | s ∈ Ioc 0 T ∧ gapR (rpath w) s < K}
      ≤ volume ({s | s ∈ Ioc 0 T ∧ 1 ≤ ENNReal.ofReal (K / 2 * f s)} ∪
          {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ⊤ ∧ w s.toNNReal = vR j s.toNNReal}) := by
        refine measure_mono fun s hs => ?_
        by_cases hc : w s.toNNReal = vR j s.toNNReal
        · exact .inr ⟨hs.1.1.le, ENNReal.coe_lt_top, hc⟩
        · refine .inl ⟨hs.1, ?_⟩
          have h2 : 0 < vR j s.toNNReal - w s.toNNReal := sub_pos.2 (lt_of_le_of_ne
            (h.isForcePath.w_le_vR (t := s.toNNReal) ENNReal.coe_lt_top j) hc)
          have h3 : vR j s.toNNReal - w s.toNNReal < K := by
            rw [hv s hs.1.1.le]
            exact hs.2
          rw [ENNReal.one_le_ofReal, hf]
          show 1 ≤ K / 2 * (2 / _)
          rw [div_mul_div_cancel₀ (by norm_num), one_le_div h2]
          exact h3.le
    _ ≤ volume {s | s ∈ Ioc 0 T ∧ 1 ≤ ENNReal.ofReal (K / 2 * f s)} + 0 :=
        (measure_union_le _ _).trans (by rw [hnull])
    _ ≤ ∫⁻ s in Ioc 0 T, ENNReal.ofReal (K / 2 * f s) := by
        rw [add_zero]
        have h2 := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Ioc 0 T))
          (f := fun s => ENNReal.ofReal (K / 2 * f s))
          ((hfi.const_mul (K / 2)).aestronglyMeasurable.aemeasurable.ennreal_ofReal) 1
        rw [one_mul, Measure.restrict_apply' measurableSet_Ioc] at h2
        refine le_trans (measure_mono fun s hs => ?_) h2
        exact ⟨hs.2, hs.1⟩

end IGBlueprint.Lib.N8_3Fin

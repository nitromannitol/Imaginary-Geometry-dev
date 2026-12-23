import IGBlueprint.Lib.N37_4FinBnkStp
import IGBlueprint.Lib.N20_1ForceFlow
import IGBlueprint.Lib.N20_1ControlArc

/-!
# Node 37.4, part `HoldFlow`

`Hld.kb u = (1+u)²/u` is the reciprocal Koebe function: for the constant driver it decays like `exp (-t)` along the radial flow, and
`(1-u)² = u (kb u - 4)`. For a driver close to a constant the error is a linear perturbation as long as the point stays away from the tip
(`hold_core`). `hold_point`, `hold_closure` read this for the inverse map. Result: `holdFlow : HoldFlow`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin.Hld
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The reciprocal Koebe function. -/
def kb (u : ℂ) : ℂ := (1 + u) ^ 2 / u

theorem kb_sub {u : ℂ} (h : u ≠ 0) : (1 - u) ^ 2 = u * (kb u - 4) := by
  unfold kb; field_simp; ring

theorem kb_mul {u : ℂ} (h : u ≠ 0) : (1 + u) ^ 2 = u * kb u := by
  unfold kb; field_simp

theorem norm_kb_le {u : ℂ} {m : ℝ} (hm : 0 < m) (h : m ≤ ‖u‖) (h1 : ‖u‖ ≤ 1) : ‖kb u‖ ≤ 4 / m := by
  unfold kb
  rw [norm_div, norm_pow]
  have h2 : ‖1 + u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h3 : ‖1 + u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + u)]
  exact div_le_div₀ (by norm_num) h3 hm h

/-- The function `exp r * kb (u r)` along the radial flow. -/
theorem kb_deriv {u : ℝ → ℂ} {c : ℂ} {s : Set ℝ} {r : ℝ}
    (hd : HasDerivWithinAt u (u r * radQ (u r * c)) s r) (h0 : u r ≠ 0) (h1 : 1 - u r * c ≠ 0) :
    HasDerivWithinAt (fun r => (Real.exp r : ℂ) * kb (u r))
      (-(Real.exp r : ℂ) * (2 * (1 + u r) * (c - 1) / (1 - u r * c))) s r := by
  have he : HasDerivWithinAt (fun r : ℝ => (Real.exp r : ℂ)) (Real.exp r : ℂ) s r :=
    (Real.hasDerivAt_exp r).ofReal_comp.hasDerivWithinAt
  have hk : HasDerivWithinAt (fun r => kb (u r))
      ((2 * (1 + u r) * (u r * radQ (u r * c)) * u r - (1 + u r) ^ 2 * (u r * radQ (u r * c))) / u r ^ 2) s r := by
    have h2 := ((hd.const_add 1).pow 2).div hd h0
    refine h2.congr_deriv ?_
    simp
  refine (he.mul hk).congr_deriv ?_
  unfold kb radQ
  field_simp
  ring

/-- **The estimate.** The driver `c` is `ε`-close to `1`; the point `u 0` stays `δ`-far from the tip for the constant driver. -/
theorem hold_core {u : ℝ → ℂ} {c : ℝ → ℂ} {T L m δ κ ε M : ℝ} (hTL : T ≤ L)
    (hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt u (u r * radQ (u r * c r)) (Icc 0 T) r)
    (hu : ∀ r ∈ Icc 0 T, m ≤ ‖u r‖ ∧ ‖u r‖ ≤ 1) (hc : ∀ r ∈ Icc 0 T, ‖c r - 1‖ ≤ ε)
    (hm : 0 < m) (hκ : 0 < κ) (hκ2 : κ ^ 2 ≤ m * (δ / 2)) (hε : ε ≤ κ / 2)
    (hM : L * (Real.exp L * (8 * ε / κ)) ≤ M) (hMδ : M < δ / 2)
    (hsep : ∀ r ∈ Icc 0 T, δ ≤ ‖(Real.exp (-r) : ℂ) * kb (u 0) - 4‖) :
    ∀ r ∈ Icc 0 T, ‖kb (u r) - (Real.exp (-r) : ℂ) * kb (u 0)‖ ≤ M := by
  have hn0 : ∀ r ∈ Icc 0 T, u r ≠ 0 := fun r hr h => by
    have := (hu r hr).1
    rw [h, norm_zero] at this
    linarith
  have huc : ContinuousOn u (Icc 0 T) := fun r hr => (hd r hr).continuousWithinAt
  have hkc : ContinuousOn (fun r => kb (u r)) (Icc 0 T) :=
    ((continuousOn_const.add huc).pow 2).div huc hn0
  have hec : Continuous fun r : ℝ => (Real.exp (-r) : ℂ) := by fun_prop
  refine N20_1J.stay (φ := fun r => ‖kb (u r) - (Real.exp (-r) : ℂ) * kb (u 0)‖) (M := δ / 2)
    (hkc.sub (hec.continuousOn.mul continuousOn_const)).norm hMδ fun t ht hbelow => ?_
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hc t ht)
  -- away from the tip up to `t`
  have hfar : ∀ r ∈ Ico 0 t, κ / 2 ≤ ‖1 - u r * c r‖ := by
    intro r hr
    have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.le.trans ht.2⟩
    have h1 := hbelow r hr
    have h2 := hsep r hr'
    have h3 : δ / 2 ≤ ‖kb (u r) - 4‖ := by
      have h4 := norm_sub_norm_le ((Real.exp (-r) : ℂ) * kb (u 0) - 4) ((Real.exp (-r) : ℂ) * kb (u 0) - kb (u r))
      rw [show (Real.exp (-r) : ℂ) * kb (u 0) - 4 - ((Real.exp (-r) : ℂ) * kb (u 0) - kb (u r)) = kb (u r) - 4 by ring,
        norm_sub_rev _ (kb (u r))] at h4
      linarith
    have h5 : κ ^ 2 ≤ ‖1 - u r‖ ^ 2 := by
      rw [← norm_pow, kb_sub (hn0 r hr'), norm_mul]
      have h9 := (norm_nonneg _).trans_lt h1
      exact hκ2.trans (mul_le_mul (hu r hr').1 h3 h9.le (norm_nonneg _))
    have h6 : κ ≤ ‖1 - u r‖ := le_of_sq_le_sq h5 (norm_nonneg _)
    have h7 := norm_sub_norm_le (1 - u r) (u r * (c r - 1))
    rw [show 1 - u r - u r * (c r - 1) = 1 - u r * c r by ring, norm_mul] at h7
    have h8 : ‖u r‖ * ‖c r - 1‖ ≤ 1 * ε := mul_le_mul (hu r hr').2 (hc r hr') (norm_nonneg _) zero_le_one
    linarith
  have hT0 : (0 : ℝ) ≤ t := ht.1
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hL0 : 0 ≤ L := hT0.trans (ht.2.trans hTL)
  have hg := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun r => (Real.exp r : ℂ) * kb (u r))
    (f' := fun r => -(Real.exp r : ℂ) * (2 * (1 + u r) * (c r - 1) / (1 - u r * c r))) (a := 0) (b := t)
    (C := Real.exp t * (8 * ε / κ))
    ((show Continuous fun r : ℝ => (Real.exp r : ℂ) by fun_prop).continuousOn.mul (hkc.mono hsub))
    (fun r hr => by
      have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.le.trans ht.2⟩
      have h1 := hfar r hr
      refine (kb_deriv (hd r hr') (hn0 r hr') fun h => ?_).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE (hr.2.trans_le ht.2)) (Icc_subset_Icc hr.1 le_rfl))
      rw [h, norm_zero] at h1
      linarith)
    (fun r hr => by
      have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.le.trans ht.2⟩
      have h1 := hfar r hr
      have h2 : ‖1 + u r‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [(hu r hr').2])
      rw [norm_mul, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      refine mul_le_mul (Real.exp_le_exp.2 hr.2.le) ?_ (by positivity) (Real.exp_pos _).le
      calc 2 * ‖1 + u r‖ * ‖c r - 1‖ / ‖1 - u r * c r‖ ≤ 2 * 2 * ε / (κ / 2) := by
            gcongr
            exact hc r hr'
        _ = 8 * ε / κ := by field_simp; ring)
    t (right_mem_Icc.2 hT0)
  have hk : kb (u t) - (Real.exp (-t) : ℂ) * kb (u 0) =
      (Real.exp (-t) : ℂ) * ((Real.exp t : ℂ) * kb (u t) - (Real.exp 0 : ℂ) * kb (u 0)) := by
    have h1 : (Real.exp (-t) : ℂ) * (Real.exp t : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    rw [mul_sub, ← mul_assoc, h1, Real.exp_zero, Complex.ofReal_one, one_mul, one_mul]
  show ‖kb (u t) - (Real.exp (-t) : ℂ) * kb (u 0)‖ ≤ M
  rw [hk, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.exp t ≤ Real.exp L := Real.exp_le_exp.2 (ht.2.trans hTL)
  have h3 : 0 ≤ 8 * ε / κ := by positivity
  calc _ ≤ 1 * ‖(Real.exp t : ℂ) * kb (u t) - (Real.exp 0 : ℂ) * kb (u 0)‖ := by gcongr
    _ ≤ Real.exp t * (8 * ε / κ) * (t - 0) := by rw [one_mul]; exact hg
    _ ≤ Real.exp L * (8 * ε / κ) * L := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h2 h3) (by linarith [ht.2]) (by linarith) (by positivity)
    _ ≤ M := by rw [mul_comm]; exact hM

theorem hold_core' {u : ℝ → ℂ} {c : ℝ → ℂ} {T L m δ κ ε M : ℝ} (hT : 0 ≤ T) (hTL : T ≤ L)
    (hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt u (u r * radQ (u r * c r)) (Icc 0 T) r)
    (hu : ∀ r ∈ Icc 0 T, m ≤ ‖u r‖ ∧ ‖u r‖ ≤ 1) (hc : ∀ r ∈ Icc 0 T, ‖c r - 1‖ ≤ ε)
    (hm : 0 < m) (hκ : 0 < κ) (hκ2 : κ ^ 2 ≤ m * (δ / 2)) (hε : ε ≤ κ / 2)
    (hM : L * (Real.exp L * (8 * ε / κ)) ≤ M) (hMδ : M < δ / 2)
    (hsep : ∀ r ∈ Icc 0 T, δ ≤ ‖(Real.exp (-r) : ℂ) * kb (u 0) - 4‖) :
    κ ≤ ‖1 - u T‖ ∧ ‖1 + u T‖ ^ 2 ≤ Real.exp (-T) * (4 / m) + M := by
  have hTT : T ∈ Icc 0 T := right_mem_Icc.2 hT
  have h := hold_core hTL hd hu hc hm hκ hκ2 hε hM hMδ hsep T hTT
  have h2 := hsep T hTT
  have hn0 : u T ≠ 0 := fun h => by
    have := (hu T hTT).1
    rw [h, norm_zero] at this
    linarith
  have h0 := norm_kb_le hm (hu 0 (left_mem_Icc.2 hT)).1 (hu 0 (left_mem_Icc.2 hT)).2
  have hk0 := norm_nonneg (kb (u T) - (Real.exp (-T) : ℂ) * kb (u 0))
  constructor
  · have h3 : δ / 2 ≤ ‖kb (u T) - 4‖ := by
      have h4 := norm_sub_norm_le ((Real.exp (-T) : ℂ) * kb (u 0) - 4) ((Real.exp (-T) : ℂ) * kb (u 0) - kb (u T))
      rw [show (Real.exp (-T) : ℂ) * kb (u 0) - 4 - ((Real.exp (-T) : ℂ) * kb (u 0) - kb (u T)) = kb (u T) - 4 by ring,
        norm_sub_rev _ (kb (u T))] at h4
      linarith
    have h5 : κ ^ 2 ≤ ‖1 - u T‖ ^ 2 := by
      rw [← norm_pow, kb_sub hn0, norm_mul]
      exact hκ2.trans (mul_le_mul (hu T hTT).1 h3 (by linarith) (norm_nonneg _))
    exact le_of_sq_le_sq h5 (norm_nonneg _)
  · rw [← norm_pow, kb_mul hn0, norm_mul]
    have h4 : ‖kb (u T)‖ ≤ Real.exp (-T) * (4 / m) + M := by
      have h5 := norm_add_le ((Real.exp (-T) : ℂ) * kb (u 0)) (kb (u T) - (Real.exp (-T) : ℂ) * kb (u 0))
      rw [add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] at h5
      have h6 := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (-T)).le
      linarith
    calc _ ≤ 1 * ‖kb (u T)‖ := by gcongr; exact (hu T hTT).2
      _ ≤ _ := by rw [one_mul]; exact h4

/-- The estimate for the inverse map at a point of the disk. -/
theorem hold_point {W : Angle} (hW : Continuous W) {w : ℝ} {t L : ℝ≥0} (htL : t ≤ L) {m δ κ ε M : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (hκ2 : κ ^ 2 ≤ m * (δ / 2)) (hε : ε ≤ κ / 2)
    (hM : L * (Real.exp L * (8 * ε / κ)) ≤ M) (hMδ : M < δ / 2) (hc : ∀ s ≤ L, |W s - w| ≤ ε) {y : ℂ} (hy : y ∈ D)
    (hz : m ≤ ‖radialInv W t y‖)
    (hsep : ∀ r ∈ Icc (0 : ℝ) L, δ ≤ ‖(Real.exp (-r) : ℂ) * kb (radialInv W t y * cis (-w)) - 4‖) :
    κ ≤ ‖1 - y * cis (-w)‖ ∧ ‖1 + y * cis (-w)‖ ^ 2 ≤ Real.exp (-t) * (4 / m) + M := by
  obtain ⟨⟨Y, hY⟩, h2⟩ := radialInv_spec (RadSew.contW hW t) hy
  have hYt : Y t = y := (radialMap_eq hY).symm.trans h2
  have hsol : SolOn W 0 t Y := fun r hr => ⟨hY.2.1 hr, hY.2.2 r hr⟩
  have htL' : (t : ℝ) ≤ L := NNReal.coe_le_coe.2 htL
  rw [← hY.1] at hz hsep
  rw [← hYt]
  refine hold_core' (u := fun r => Y r * cis (-w)) (c := fun r => cis (w - W r.toNNReal)) t.2 htL'
    (fun r hr => ((hY.2.2 r hr).mul_const (cis (-w))).congr_deriv ?_) (fun r hr => ?_) (fun r hr => ?_)
    hm hκ hκ2 hε hM hMδ fun r hr => hsep r ⟨hr.1, hr.2.trans htL'⟩
  · rw [mul_assoc (Y r) (cis (-w)) (cis (w - W r.toNNReal)), cis_mul_cis,
      show -w + (w - W r.toNNReal) = -W r.toNNReal by ring]
    ring
  · show m ≤ ‖Y r * cis (-w)‖ ∧ ‖Y r * cis (-w)‖ ≤ 1
    rw [norm_mul, norm_cis, mul_one]
    exact ⟨hz.trans (hsol.norm_mono (left_mem_Icc.2 t.2) hr hr.1), (mem_ball_zero_iff.1 (hY.2.1 hr)).le⟩
  · have h := N20_1T.norm_cis_sub_le (w - W r.toNNReal) 0
    rw [show cis 0 = 1 by simp [cis], sub_zero, abs_sub_comm] at h
    exact h.trans (hc _ (Real.toNNReal_le_iff_le_coe.2 (hr.2.trans htL')))

/-- The estimate for the inverse map at a point of the closed disk. -/
theorem hold_closure {W : Angle} (hW : Continuous W) {w : ℝ} {t L : ℝ≥0} (htL : t ≤ L) (hg : diskGenerated W t)
    {m δ κ ε M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hκ : 0 < κ) (hκ2 : κ ^ 2 ≤ m * (δ / 2)) (hε : ε ≤ κ / 2)
    (hM : L * (Real.exp L * (8 * ε / κ)) ≤ M) (hMδ : M < δ / 2) (hc : ∀ s ≤ L, |W s - w| ≤ ε) {y : ℂ} (hy : y ∈ closure D)
    (hz : 2 * m ≤ ‖radialInv W t y‖)
    (hsep : ∀ r ∈ Icc (0 : ℝ) L, 2 * δ ≤ ‖(Real.exp (-r) : ℂ) * kb (radialInv W t y * cis (-w)) - 4‖) :
    κ ≤ ‖1 - y * cis (-w)‖ ∧ ‖1 + y * cis (-w)‖ ^ 2 ≤ Real.exp (-t) * (4 / m) + M := by
  have : NeBot (𝓝[D] y) := mem_closure_iff_nhdsWithin_neBot.1 hy
  have hlim : Tendsto (radialInv W t) (𝓝[D] y) (𝓝 (radialInv W t y)) :=
    ((hg.1 y hy).mono subset_closure).tendsto
  have hz0 : radialInv W t y * cis (-w) ≠ 0 := by
    rw [Ne, ← norm_eq_zero, norm_mul, norm_cis, mul_one]
    linarith
  have hkb : ContinuousAt kb (radialInv W t y * cis (-w)) :=
    ((continuousAt_const.add continuousAt_id).pow 2).div continuousAt_id hz0
  have h1 : ∀ᶠ v in 𝓝[D] y, m < ‖radialInv W t v‖ := hlim.norm.eventually (Ioi_mem_nhds (by linarith))
  have h2 : ∀ᶠ v in 𝓝[D] y, ‖kb (radialInv W t v * cis (-w)) - kb (radialInv W t y * cis (-w))‖ < δ := by
    have h := hkb.tendsto.comp (hlim.mul_const (cis (-w)))
    filter_upwards [h.eventually (ball_mem_nhds _ hδ)] with v hv
    have hv' := mem_ball.1 hv
    rwa [dist_eq_norm] at hv'
  have key : ∀ᶠ v in 𝓝[D] y,
      κ ≤ ‖1 - v * cis (-w)‖ ∧ ‖1 + v * cis (-w)‖ ^ 2 ≤ Real.exp (-t) * (4 / m) + M := by
    filter_upwards [h1, h2, self_mem_nhdsWithin] with v hv1 hv2 hv
    refine hold_point hW htL hm hκ hκ2 hε hM hMδ hc hv hv1.le fun r hr => ?_
    have h3 := hsep r hr
    have h4 : ‖(Real.exp (-r) : ℂ) * (kb (radialInv W t v * cis (-w)) - kb (radialInv W t y * cis (-w)))‖ ≤ δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      calc _ ≤ 1 * δ := mul_le_mul (Real.exp_le_one_iff.2 (by linarith [hr.1])) hv2.le (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ
    have h5 := norm_sub_norm_le ((Real.exp (-r) : ℂ) * kb (radialInv W t y * cis (-w)) - 4)
      (-((Real.exp (-r) : ℂ) * (kb (radialInv W t v * cis (-w)) - kb (radialInv W t y * cis (-w)))))
    rw [norm_neg, show (Real.exp (-r) : ℂ) * kb (radialInv W t y * cis (-w)) - 4 -
      -((Real.exp (-r) : ℂ) * (kb (radialInv W t v * cis (-w)) - kb (radialInv W t y * cis (-w)))) =
        (Real.exp (-r) : ℂ) * kb (radialInv W t v * cis (-w)) - 4 by ring] at h5
    linarith
  have hid : Tendsto (fun v : ℂ => v) (𝓝[D] y) (𝓝 y) := tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · exact ge_of_tendsto ((tendsto_const_nhds.sub (hid.mul_const (cis (-w)))).norm) (key.mono fun _ h => h.1)
  · exact le_of_tendsto (((tendsto_const_nhds.add (hid.mul_const (cis (-w)))).norm).pow 2) (key.mono fun _ h => h.2)

/-- For the constant driver a point off the radius never comes to the tip. -/
theorem kb_ne {v : ℂ} (hv : ‖v‖ ≤ 1) (h0 : v ≠ 0) (hr : ∀ s ∈ Icc (0 : ℝ) 1, v ≠ s) {r : ℝ} (hr0 : 0 ≤ r) :
    (Real.exp (-r) : ℂ) * kb v ≠ 4 := by
  intro h
  let a := 2 * Real.exp r - 1
  have ha : 1 ≤ a := by linarith [Real.one_le_exp hr0]
  have h1 : (Real.exp r : ℂ) * (Real.exp (-r) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have h2 : kb v = 4 * (Real.exp r : ℂ) := by linear_combination (Real.exp r : ℂ) * h - kb v * h1
  have h3 := kb_mul h0
  rw [h2] at h3
  let b := Real.sqrt (a ^ 2 - 1)
  have hb : b ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hbC : (b : ℂ) ^ 2 = (a : ℂ) ^ 2 - 1 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hb
  have haC : (a : ℂ) = 2 * (Real.exp r : ℂ) - 1 := by simp [a]
  have h4 : (v - ((a + b : ℝ) : ℂ)) * (v - ((a - b : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination h3 - hbC - 2 * v * haC
  have h5 : ∃ s : ℝ, 0 ≤ s ∧ v = s := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact ⟨a + b, by linarith [Real.sqrt_nonneg (a ^ 2 - 1)], sub_eq_zero.1 h⟩
    · refine ⟨a - b, ?_, sub_eq_zero.1 h⟩
      have : b ≤ a := abs_le_of_sq_le_sq' (by linarith) (by linarith) |>.2
      linarith
  obtain ⟨s, hs, rfl⟩ := h5
  refine hr s ⟨hs, ?_⟩ rfl
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] at hv

end IGBlueprint.Lib.N37_4Fin.Hld

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib Hld
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- **The hold.** -/
theorem holdFlow : HoldFlow := by
  intro w K hK hKD hr η hη
  have hK1 : ∀ z ∈ K, ‖z‖ ≤ 1 := fun z hz => by
    have h := hKD hz
    unfold D at h
    rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at h
  have h0 : (0 : ℂ) ∈ Kᶜ := fun h => hr 0 ⟨le_rfl, zero_le_one⟩ (by simpa using h)
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 h0
  let m := e / 2
  have hm : 0 < m := half_pos he
  have hKm : ∀ z ∈ K, 2 * m ≤ ‖z‖ := fun z hz => by
    by_contra h
    exact hball (mem_ball_zero_iff.2 (by dsimp [m] at h; linarith)) hz
  have hK0 : ∀ z ∈ K, z * cis (-w) ≠ 0 := fun z hz => by
    rw [Ne, ← norm_eq_zero, norm_mul, norm_cis, mul_one]
    linarith [hKm z hz]
  have hlim : Tendsto (fun s : ℝ => Real.exp (-s) * (4 / m)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const (4 / m)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds (show 0 < η ^ 2 / 4 by positivity)))
  refine ⟨N.toNNReal, fun L hL => ?_⟩
  have hLN : N ≤ L := (Real.le_coe_toNNReal N).trans (NNReal.coe_le_coe.2 hL)
  -- the distance from the tip
  obtain ⟨d, hd, hsep⟩ : ∃ d > 0, ∀ p ∈ K ×ˢ Icc (0 : ℝ) L, d ≤ ‖(Real.exp (-p.2) : ℂ) * kb (p.1 * cis (-w)) - 4‖ := by
    refine (hK.prod isCompact_Icc).exists_forall_le' ?_ fun p hp => ?_
    · have h1 : ContinuousOn (fun p : ℂ × ℝ => p.1 * cis (-w)) (K ×ˢ Icc (0 : ℝ) L) := by fun_prop
      have h2 : ContinuousOn (fun p : ℂ × ℝ => kb (p.1 * cis (-w))) (K ×ˢ Icc (0 : ℝ) L) :=
        ((continuousOn_const.add h1).pow 2).div h1 fun p hp => hK0 _ hp.1
      exact (((show Continuous fun p : ℂ × ℝ => (Real.exp (-p.2) : ℂ) by fun_prop).continuousOn.mul h2).sub
        continuousOn_const).norm
    · refine norm_pos_iff.2 (sub_ne_zero.2 (kb_ne ?_ (hK0 _ hp.1) (fun s hs h => hr s hs ?_) hp.2.1))
      · rw [norm_mul, norm_cis, mul_one]
        exact hK1 _ hp.1
      · rw [← h, mul_assoc, cis_mul_cis, neg_add_cancel, show cis 0 = 1 by simp [cis], mul_one]
        exact hp.1
  let δ := d / 2
  have hδ : 0 < δ := half_pos hd
  let κ := Real.sqrt (m * (δ / 2))
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκ2 : κ ^ 2 ≤ m * (δ / 2) := (Real.sq_sqrt (by positivity)).le
  let M := min (δ / 4) (η ^ 2 / 4)
  have hM0 : 0 < M := lt_min (by positivity) (by positivity)
  let A := (L : ℝ) * Real.exp L
  have hA : 0 ≤ A := by positivity
  let ε := min (κ / 2) (M * κ / (8 * (A + 1)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hM : L * (Real.exp L * (8 * ε / κ)) ≤ M := by
    have h1 : ε ≤ M * κ / (8 * (A + 1)) := min_le_right _ _
    calc L * (Real.exp L * (8 * ε / κ)) = A * (8 * ε / κ) := by simp only [A]; ring
      _ ≤ (A + 1) * (8 * (M * κ / (8 * (A + 1))) / κ) := by gcongr; linarith
      _ = M := by field_simp
  have hMδ : M < δ / 2 := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨ε, hε, fun W hA hc => ?_⟩
  have key : ∀ t ≤ L, ∀ y ∈ closure D, radialInv W t y ∈ K →
      κ ≤ ‖1 - y * cis (-w)‖ ∧ ‖1 + y * cis (-w)‖ ^ 2 ≤ Real.exp (-t) * (4 / m) + M := fun t ht y hy hyK =>
    hold_closure hA.cont ht (hA.gen0 t) hm hδ hκ hκ2 (min_le_left _ _) hM hMδ hc hy (hKm _ hyK) fun r hr => by
      rw [show 2 * δ = d by dsimp [δ]; ring]
      exact hsep (_, r) ⟨hyK, hr⟩
  refine ⟨fun t ht htK => ?_, fun y hy hyK => ?_⟩
  · have h1 := (key t ht _ (RadSew.mem_closure_D_cis _) htK).1
    rw [cis_mul_cis, ← sub_eq_add_neg, norm_sub_rev] at h1
    have h2 := N20_1T.norm_cis_sub_le (W t - w) 0
    rw [show cis 0 = 1 by simp [cis], sub_zero] at h2
    have h3 : ε ≤ κ / 2 := min_le_left _ _
    linarith [hc t ht]
  · have h1 := (key L le_rfl y hy hyK).2
    have h2 : Real.exp (-L) * (4 / m) < η ^ 2 / 4 := hN L hLN
    have h3 : M ≤ η ^ 2 / 4 := min_le_right _ _
    have h4 : ‖1 + y * cis (-w)‖ < η := lt_of_pow_lt_pow_left₀ 2 hη.le (by nlinarith)
    have h5 : y + cis w = (1 + y * cis (-w)) * cis w := by
      rw [add_mul, one_mul, mul_assoc, cis_mul_cis, neg_add_cancel, show cis 0 = 1 by simp [cis], mul_one, add_comm]
    rwa [h5, norm_mul, norm_cis, mul_one]

end IGBlueprint.Lib.N37_4Fin

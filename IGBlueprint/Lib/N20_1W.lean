import IGBlueprint.Lib.N20_1V
import IGBlueprint.Lib.LbFinB
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The one-force radial driver follows a linear segment with positive probability

`radial_seg`: under `OneRadial q ρ μ w x`, for a deterministic gap `y` driven by the driver
`w + c t` (`y = x + ∫ cot(y/2) - c t`) inside `[α + δ, β' - δ] ⊆ (0, 2π)`, the driver stays within
`ε` of `w + c t` and the gap within `δ` of `y` up to time `T` with positive probability, when
`ε e^{LT} < δ` for a Lipschitz constant `L` of `cot(·/2)` on `[α, β']`. With `c = 0` this is the
held driver of IG.tex 8741-8776, with `c ≠ 0` its linear moves.

The proof runs `N20_1V.seg_tube` on the gap process `Xg` of a Brownian motion (`LbFin.lbHyp`)
and transfers to the radial law, which is the law of `radProc` (`OneUnique.radial_eq_map`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N20_1W

open IGBlueprint IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw

/-- `cot(·/2)` is continuous on a compact interval inside `(0, 2π)`. -/
theorem continuousOn_cot_half {α β' : ℝ} (hα : 0 < α) (hβ : β' < 2 * Real.pi) :
    ContinuousOn (fun z : ℝ => Real.cot (z / 2)) (Icc α β') := by
  have hs : ∀ z ∈ Icc α β', Real.sin (z / 2) ≠ 0 := fun z hz =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hz.1]) (by linarith [hz.2])).ne'
  have e : (fun z : ℝ => Real.cot (z / 2)) = fun z => Real.cos (z / 2) / Real.sin (z / 2) := by
    funext z; exact Real.cot_eq_cos_div_sin _
  rw [e]
  exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn).div
    ((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn) hs

/-- **The one-force radial driver follows a linear segment and the gap its flow.** -/
theorem radial_seg {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * Real.pi))
    {α β' δ ε L c : ℝ} {T : ℝ≥0} (hα : 0 < α) (hβ : β' < 2 * Real.pi) (hε : 0 < ε) (hL : 0 < L)
    (hf : ∀ u ∈ Icc α β', ∀ v ∈ Icc α β',
      |Real.cot (u / 2) - Real.cot (v / 2)| ≤ L * |u - v|)
    {y : ℝ≥0 → ℝ} (hy : Continuous y) (hyS : ∀ t ≤ T, y t ∈ Icc (α + δ) (β' - δ))
    (hyeq : ∀ t ≤ T, y t = x + (∫ u in (0 : ℝ)..t, Real.cot (y u.toNNReal / 2)) - c * t)
    (hεδ : ε * Real.exp (L * T) < δ) :
    0 < OneRadial q ρ μ w x
      {r | ∀ t ≤ T, |r.W t - w - c * t| ≤ ε ∧ |r.oneGap t - y t| < δ} := by
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := IGBlueprint.Lib.OneUnique.exists_goodBM
  have hH := lbHyp (q := q) (μ := μ) hB hBm hBc hB0 hρ hx
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB hBm hBc hρ hx
  have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  set X := Xg q ρ μ x B P
  set W : ℝ≥0 → Ω → ℝ := fun t ω => (radProc q ρ μ w x B ω).W t
  have hcot := continuousOn_cot_half hα hβ
  have hseg := IGBlueprint.Lib.N20_1V.seg_tube (β := B) (X := X) (W := W) hH.hB hBc hB0 hH.hXm
    hH.hXc (a := fun z => q * μ - ρ / 2 * Real.cot (z / 2)) (f := fun z => Real.cot (z / 2))
    (x := x) (w₀ := w) (c := c) hsq hε hL (continuousOn_const.sub (continuousOn_const.mul hcot))
    hf hy hyS hyeq hεδ ?_
  · have hle := Measure.le_map_apply (μ := P)
      (measurable_radProc (q := q) (μ := μ) (w := w) (x := x) hBm hBc hρ).aemeasurable
      {r : Radial | ∀ t ≤ T, |r.W t - w - c * t| ≤ ε ∧ |r.oneGap t - y t| < δ}
    unfold OneRadial
    rw [IGBlueprint.Lib.OneUnique.radial_eq_map hρ hx hB hBm hBc hB0]
    refine lt_of_lt_of_le ?_ hle
    refine lt_of_lt_of_le hseg ?_
    calc P {ω | ∀ t ≤ T, |W t ω - w - c * t| ≤ ε ∧ |X t ω - y t| < δ}
        ≤ P (radProc q ρ μ w x B ⁻¹' {r : Radial | ∀ t ≤ T, |r.W t - w - c * t| ≤ ε ∧
            |r.oneGap t - y t| < δ} ∪ (Gd q ρ μ x B P)ᶜ) := measure_mono fun ω hω => by
          by_cases hG : ω ∈ Gd q ρ μ x B P
          · refine Or.inl fun t ht => ?_
            have h := hω t ht
            refine ⟨h.1, ?_⟩
            rw [radProc_of_mem hG, oneGap_build]
            have : X t ω = gapPath q ρ μ x B ω t := Xg_of_mem hG t
            rw [← this]; exact h.2
          · exact Or.inr hG
      _ ≤ _ := by
          refine (measure_union_le _ _).trans ?_
          rw [hnull, add_zero]
  · have hae : ∀ᵐ ω ∂P, ω ∈ Gd q ρ μ x B P := by rw [ae_iff]; exact hnull
    filter_upwards [hae] with ω hG t ht
    have hgg := goodGap_of_mem (P := P) (μ := μ) hBc hρ hG
    have hWt : W t ω = w + x + cotInt (gapPath q ρ μ x B ω) t - gapPath q ρ μ x B ω t := by
      show (radProc q ρ μ w x B ω).W t = _
      rw [radProc_of_mem hG]; rfl
    have hXt : X t ω = gapPath q ρ μ x B ω t := Xg_of_mem hG t
    have hci := GapContraction.intervalIntegrable_cot hgg.1 (hgg.2.2.1 t)
    have h1 : ∀ u : ℝ, X u.toNNReal ω = gapPath q ρ μ x B ω u.toNNReal := fun u =>
      Xg_of_mem hG _
    simp only [h1]
    refine ⟨?_, ?_⟩
    · rw [hWt, intervalIntegral.integral_sub intervalIntegrable_const (hci.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
        sub_zero]
      have hG := hgg.2.2.2 t
      unfold cotInt at hG ⊢
      linarith
    · rw [hXt, hWt]; unfold cotInt; ring

/-- `sin(·/2)` is bounded below on a compact interval inside `(0, 2π)`. -/
theorem sin_half_ge {α β' : ℝ} (hα : 0 < α) (hβ : β' < 2 * Real.pi) {z : ℝ} (hz : z ∈ Icc α β') :
    min (Real.sin (α / 2)) (Real.sin (β' / 2)) ≤ Real.sin (z / 2) := by
  have hαβ : α ≤ β' := hz.1.trans hz.2
  exact strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
    ⟨by linarith, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem sin_half_min_pos {α β' : ℝ} (hα : 0 < α) (hαβ : α ≤ β') (hβ : β' < 2 * Real.pi) :
    0 < min (Real.sin (α / 2)) (Real.sin (β' / 2)) :=
  lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- **`cot(·/2)` is Lipschitz on a compact interval inside `(0, 2π)`**, with constant
`1 / (2 m²)`, `m` the least value of `sin(·/2)` there. -/
theorem cot_half_lipschitz {α β' : ℝ} (hα : 0 < α) (hαβ : α ≤ β') (hβ : β' < 2 * Real.pi) :
    ∀ u ∈ Icc α β', ∀ v ∈ Icc α β', |Real.cot (u / 2) - Real.cot (v / 2)| ≤
      1 / (2 * min (Real.sin (α / 2)) (Real.sin (β' / 2)) ^ 2) * |u - v| := by
  intro u hu v hv
  set m := min (Real.sin (α / 2)) (Real.sin (β' / 2))
  have hm := sin_half_min_pos hα hαβ hβ
  have hsu := sin_half_ge hα hβ hu
  have hsv := sin_half_ge hα hβ hv
  have hsu0 : 0 < Real.sin (u / 2) := hm.trans_le hsu
  have hsv0 : 0 < Real.sin (v / 2) := hm.trans_le hsv
  have hid : Real.cot (u / 2) - Real.cot (v / 2) =
      Real.sin (v / 2 - u / 2) / (Real.sin (u / 2) * Real.sin (v / 2)) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
    field_simp
  rw [hid, abs_div, abs_of_pos (mul_pos hsu0 hsv0)]
  have hnum : |Real.sin (v / 2 - u / 2)| ≤ |u - v| / 2 := by
    refine (Real.abs_sin_le_abs).trans ?_
    rw [show v / 2 - u / 2 = -((u - v) / 2) by ring, abs_neg, abs_div, abs_two]
  have hden : m ^ 2 ≤ Real.sin (u / 2) * Real.sin (v / 2) := by
    rw [sq]; exact mul_le_mul hsu hsv hm.le hsu0.le
  rw [div_le_iff₀ (mul_pos hsu0 hsv0)]
  calc |Real.sin (v / 2 - u / 2)| ≤ |u - v| / 2 := hnum
    _ = 1 / (2 * m ^ 2) * |u - v| * m ^ 2 := by
        field_simp; rw [mul_div_assoc, div_self hm.ne', mul_one]
    _ ≤ 1 / (2 * m ^ 2) * |u - v| * (Real.sin (u / 2) * Real.sin (v / 2)) := by
        gcongr

/-- **`radial_seg` with the Lipschitz constant of `cot(·/2)` computed.** -/
theorem radial_seg' {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * Real.pi))
    {α β' δ ε c : ℝ} {T : ℝ≥0} (hα : 0 < α) (hαβ : α ≤ β') (hβ : β' < 2 * Real.pi) (hε : 0 < ε)
    {y : ℝ≥0 → ℝ} (hy : Continuous y) (hyS : ∀ t ≤ T, y t ∈ Icc (α + δ) (β' - δ))
    (hyeq : ∀ t ≤ T, y t = x + (∫ u in (0 : ℝ)..t, Real.cot (y u.toNNReal / 2)) - c * t)
    (hεδ : ε * Real.exp (1 / (2 * min (Real.sin (α / 2)) (Real.sin (β' / 2)) ^ 2) * T) < δ) :
    0 < OneRadial q ρ μ w x
      {r | ∀ t ≤ T, |r.W t - w - c * t| ≤ ε ∧ |r.oneGap t - y t| < δ} :=
  radial_seg hq hρ hx hα hβ hε (by have := sin_half_min_pos hα hαβ hβ; positivity)
    (cot_half_lipschitz hα hαβ hβ) hy hyS hyeq hεδ

/-! ### The held driver: `cos(y/2) = e^{-t/2} cos(x/2)` -/

/-- The cosine of the half gap under the held driver. -/
def hcos (x s : ℝ) : ℝ := Real.exp (-s / 2) * Real.cos (x / 2)

/-- The gap under the driver held at its start. -/
def holdGap (x s : ℝ) : ℝ := 2 * Real.arccos (hcos x s)

theorem abs_cos_half_lt {x : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) : |Real.cos (x / 2)| < 1 := by
  rw [abs_lt]
  constructor
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := x / 2) (y := Real.pi) (by linarith [hx.1])
      le_rfl (by linarith [hx.2])
    rw [Real.cos_pi] at h; exact h
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := x / 2) le_rfl
      (by linarith [hx.2]) (by linarith [hx.1])
    rw [Real.cos_zero] at h; exact h

theorem abs_hcos_lt {x s : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) (hs : 0 ≤ s) : |hcos x s| < 1 := by
  unfold hcos
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  calc Real.exp (-s / 2) * |Real.cos (x / 2)| ≤ 1 * |Real.cos (x / 2)| := by gcongr
    _ < 1 := by rw [one_mul]; exact abs_cos_half_lt hx

/-- The derivative of the held gap, `hcos / √(1 - hcos²)`. -/
def hder (x s : ℝ) : ℝ := hcos x s / Real.sqrt (1 - hcos x s ^ 2)

theorem hder_eq {x s : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) (hs : 0 ≤ s) :
    hder x s = Real.cot (holdGap x s / 2) := by
  have hlt := abs_hcos_lt hx hs
  rw [abs_lt] at hlt
  unfold holdGap hder
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.cot_eq_cos_div_sin,
    Real.cos_arccos (by linarith) (by linarith), Real.sin_arccos]

theorem hasDerivAt_holdGap {x s : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) (hs : 0 ≤ s) :
    HasDerivAt (holdGap x) (hder x s) s := by
  have hlt := abs_hcos_lt hx hs
  rw [abs_lt] at hlt
  have hga : HasDerivAt (hcos x) (Real.exp (-s / 2) * (-1 / 2) * Real.cos (x / 2)) s := by
    have h1 : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg.div_const 2)
    exact (h1.exp).mul_const _
  have hd : HasDerivAt (holdGap x) (2 * (-(1 / Real.sqrt (1 - hcos x s ^ 2)) *
      (Real.exp (-s / 2) * (-1 / 2) * Real.cos (x / 2)))) s :=
    ((Real.hasDerivAt_arccos (by linarith) (by linarith)).comp s hga).const_mul 2
  refine hd.congr_deriv ?_
  have hs1 : 0 < 1 - hcos x s ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (1 - hcos x s ^ 2) := Real.sqrt_pos.2 hs1
  unfold hder
  rw [show hcos x s = Real.exp (-s / 2) * Real.cos (x / 2) from rfl] at hsq ⊢
  field_simp

theorem holdGap_zero {x : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) : holdGap x 0 = x := by
  unfold holdGap hcos
  rw [neg_zero, zero_div, Real.exp_zero, one_mul,
    Real.arccos_cos (by linarith [hx.1]) (by linarith [hx.2])]
  ring

/-- **The held gap solves the gap equation with the held driver.** -/
theorem holdGap_eq {x : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) (t : ℝ≥0) :
    holdGap x t = x + (∫ u in (0 : ℝ)..t, Real.cot (holdGap x (u.toNNReal : ℝ) / 2)) -
      0 * (t : ℝ) := by
  have hc : ∀ s ∈ uIcc (0 : ℝ) t, 0 ≤ s := fun s hs => by
    rcases Set.mem_uIcc.1 hs with h | h
    · exact h.1
    · exact t.2.trans h.1
  have hcont : ContinuousOn (hder x) (uIcc 0 (t : ℝ)) := by
    refine ContinuousOn.div ?_ ?_ fun s hs => ?_
    · exact (((Real.continuous_exp.comp ((continuous_neg).div_const 2)).mul
        continuous_const)).continuousOn
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        (((Real.continuous_exp.comp ((continuous_neg).div_const 2)).mul
          continuous_const).pow 2))).continuousOn
    · have hlt := abs_hcos_lt hx (hc s hs)
      rw [abs_lt] at hlt
      exact (Real.sqrt_pos.2 (by unfold hcos at hlt ⊢; nlinarith)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_holdGap hx (hc s hs)) (hcont.intervalIntegrable)
  have hcongr : ∫ u in (0 : ℝ)..t, Real.cot (holdGap x (u.toNNReal : ℝ) / 2) =
      ∫ u in (0 : ℝ)..t, hder x u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    simp only [Real.coe_toNNReal u (hc u hu)]
    exact (hder_eq hx (hc u hu)).symm
  rw [hcongr, hftc, holdGap_zero hx]
  ring

/-- **The held gap stays between its start and `π`.** -/
theorem holdGap_mem {x : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) {s : ℝ} (hs : 0 ≤ s) :
    holdGap x s ∈ Icc (min x Real.pi) (max x Real.pi) := by
  have he0 : 0 < Real.exp (-s / 2) := Real.exp_pos _
  have he1 : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hxc : Real.arccos (Real.cos (x / 2)) = x / 2 :=
    Real.arccos_cos (by linarith [hx.1]) (by linarith [hx.2])
  unfold holdGap hcos
  rcases le_total 0 (Real.cos (x / 2)) with h0 | h0
  · -- `x ≤ π`
    have hxπ : x ≤ Real.pi := by
      by_contra hlt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 2) (y := x / 2)
        (by linarith [Real.pi_pos]) (by linarith [hx.2]) (by linarith [not_le.1 hlt])
      rw [Real.cos_pi_div_two] at this; linarith
    rw [min_eq_left hxπ, max_eq_right hxπ]
    have h1 : Real.arccos (Real.cos (x / 2)) ≤
        Real.arccos (Real.exp (-s / 2) * Real.cos (x / 2)) :=
      Real.arccos_le_arccos (by nlinarith)
    have h2 : Real.arccos (Real.exp (-s / 2) * Real.cos (x / 2)) ≤ Real.arccos 0 :=
      Real.arccos_le_arccos (mul_nonneg he0.le h0)
    rw [Real.arccos_zero] at h2
    rw [hxc] at h1
    exact ⟨by linarith, by linarith⟩
  · -- `π ≤ x`
    have hxπ : Real.pi ≤ x := by
      by_contra hlt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := x / 2) (y := Real.pi / 2)
        (by linarith [hx.1]) (by linarith [Real.pi_pos]) (by linarith [not_le.1 hlt])
      rw [Real.cos_pi_div_two] at this; linarith
    rw [min_eq_right hxπ, max_eq_left hxπ]
    have h1 : Real.arccos (Real.exp (-s / 2) * Real.cos (x / 2)) ≤
        Real.arccos (Real.cos (x / 2)) :=
      Real.arccos_le_arccos (by nlinarith)
    have h2 : Real.arccos 0 ≤ Real.arccos (Real.exp (-s / 2) * Real.cos (x / 2)) :=
      Real.arccos_le_arccos (by nlinarith)
    rw [Real.arccos_zero] at h2
    rw [hxc] at h1
    exact ⟨by linarith, by linarith⟩

theorem continuous_holdGap (x : ℝ) : Continuous (holdGap x) :=
  continuous_const.mul (Real.continuous_arccos.comp
    ((Real.continuous_exp.comp (continuous_neg.div_const 2)).mul continuous_const))

/-- **The held driver**: with positive probability the driver stays within `ε` of its start and
the gap within `δ` of the held gap `2 arccos(e^{-t/2} cos(x/2))` up to time `T`. -/
theorem hold_seg {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Ioo 0 (2 * Real.pi))
    {α β' δ ε : ℝ} {T : ℝ≥0} (hα : 0 < α) (hαβ : α ≤ β') (hβ : β' < 2 * Real.pi) (hε : 0 < ε)
    (hlo : α + δ ≤ min x Real.pi) (hhi : max x Real.pi ≤ β' - δ)
    (hεδ : ε * Real.exp (1 / (2 * min (Real.sin (α / 2)) (Real.sin (β' / 2)) ^ 2) * T) < δ) :
    0 < OneRadial q ρ μ w x
      {r | ∀ t ≤ T, |r.W t - w - 0 * t| ≤ ε ∧ |r.oneGap t - holdGap x t| < δ} :=
  radial_seg' hq hρ (Ioo_subset_Icc_self hx) hα hαβ hβ hε
    ((continuous_holdGap x).comp NNReal.continuous_coe)
    (fun t _ => by
      have h := holdGap_mem hx t.2
      exact ⟨hlo.trans h.1, h.2.trans hhi⟩)
    (fun t _ => holdGap_eq hx t) hεδ

end IGBlueprint.Lib.N20_1W

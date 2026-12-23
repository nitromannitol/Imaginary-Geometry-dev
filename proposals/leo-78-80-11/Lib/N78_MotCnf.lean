import IGBlueprint.Lib.N78_MotMsr
import IGBlueprint.Lib.N78_McoGen
import Mathlib.Analysis.Complex.Schwarz

/-!
# Node 78.1, `ContThinStep`: the image of a random curve in a slit half-plane

`pick`: a holomorphic map of a disc to the half-plane moves a point near the centre little compared with its height. `thin_image`: let `g` be a conformal map
of an open set `V` to the half-plane. If a random curve passes near each point of the half-plane with a probability which is small in the scale of the height of
the point, and a set `L` is thin, then the image of the curve under the inverse of `g` is almost surely thin, up to the set `L` which bounds `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mot

open IGBlueprint.Lib.N78_1Small (box isCompact_box box_subset_H exists_box cthickening_box)
open IGBlueprint.Lib.N78_Mco (nearSet ThinIn)

/-- **The lemma of Schwarz and Pick** at the centre of a disc. -/
theorem pick {g : ℂ → ℂ} {x w : ℂ} {r : ℝ} (hr : r ≤ 1 / 2) (hg : DifferentiableOn ℂ g (ball x r)) (hm : ∀ v ∈ ball x r, 0 < (g v).im)
    (hw : w ∈ ball x r) (hd : dist w x ≤ r ^ 2) : dist (g x) (g w) ≤ 4 * r * (g x).im := by
  have hr0 : 0 < r := dist_nonneg.trans_lt hw
  have hx : x ∈ ball x r := mem_ball_self hr0
  have hu := hm x hx
  set u := g x with hud
  have hden : ∀ v ∈ ball x r, g v - (starRingEnd ℂ) u ≠ 0 := fun v hv h => by
    have := congrArg Complex.im h
    rw [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith [hm v hv]
  have hlt : ∀ v ∈ ball x r, ‖g v - u‖ < ‖g v - (starRingEnd ℂ) u‖ := fun v hv => by
    have h1 := hm v hv
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_pos h1 hu]
  let f : ℂ → ℂ := fun v => (g v - u) / (g v - (starRingEnd ℂ) u)
  have hf : DifferentiableOn ℂ f (ball x r) := (hg.sub_const _).div (hg.sub_const _) hden
  have hfx : f x = 0 := by show (g x - u) / _ = 0; rw [← hud, sub_self, zero_div]
  have hmf : MapsTo f (ball x r) (ball (f x) 1) := fun v hv => by
    rw [hfx, mem_ball_zero_iff]
    show ‖(g v - u) / (g v - (starRingEnd ℂ) u)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hden v hv))]
    exact hlt v hv
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf (hmf.mono_right ball_subset_closedBall) hw
  rw [hfx, dist_zero_right] at h1
  have h2 : ‖f w‖ ≤ r := h1.trans (by
    calc 1 / r * dist w x ≤ 1 / r * r ^ 2 := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = r := by field_simp)
  have h3 : ‖g w - u‖ ≤ r * ‖g w - (starRingEnd ℂ) u‖ := by
    have h4 : ‖f w‖ = ‖g w - u‖ / ‖g w - (starRingEnd ℂ) u‖ := norm_div _ _
    rwa [h4, div_le_iff₀ (norm_pos_iff.2 (hden w hw))] at h2
  have h5 : ‖g w - (starRingEnd ℂ) u‖ ≤ ‖g w - u‖ + 2 * u.im := by
    have h6 : g w - (starRingEnd ℂ) u = (g w - u) + ((2 * u.im : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.sub_conj]; ring
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [dist_comm, dist_eq_norm]
  have h7 : ‖g w - u‖ ≤ r * (‖g w - u‖ + 2 * u.im) := h3.trans (mul_le_mul_of_nonneg_left h5 hr0.le)
  nlinarith [norm_nonneg (g w - u), mul_nonneg (sub_nonneg.2 hr) (norm_nonneg (g w - u))]

/-- It is enough to look at the boxes. -/
theorem thinIn_of_box {A : Set ℂ} (h : ∀ j, ∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearSet (box j) A ε) ≤ ENNReal.ofReal (C * ε ^ α)) : ThinIn A := by
  intro K hK hKH
  obtain ⟨j, hj⟩ := exists_box hK hKH
  obtain ⟨α, C, hα, hC⟩ := h j
  exact ⟨α, C, hα, fun ε hε => (measure_mono (show nearSet K A ε ⊆ nearSet (box j) A ε from fun z hz => ⟨hj hz.1, hz.2⟩)).trans (hC ε hε)⟩

/-- **The image of a random curve is thin.** -/
theorem thin_image {μ : Measure Curve} [IsProbabilityMeasure μ] {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hone : ∀ u : ℂ, 0 < u.im → ∀ δ : ℝ, 0 < δ → μ {c | Near c u (δ * u.im)} ≤ ENNReal.ofReal (C * δ ^ a))
    {V L : Set ℂ} {g : ℂ → ℂ} (hV : IsOpen V) (hg : DifferentiableOn ℂ g V) (hm : ∀ v ∈ V, 0 < (g v).im) (hL : ThinIn L) {T : Curve → Set ℂ}
    (hT : ∀ᵐ c ∂μ, ∀ (x : ℂ) (r : ℝ), ball x r ⊆ QuantumZipper.H \ L → ∀ w ∈ T c, w ∈ ball x r → ball x r ⊆ V ∧ pt (g w) ∈ c.trace) :
    ∀ᵐ c ∂μ, ThinIn (T c) := by
  classical
  -- a measurable version of the map
  obtain ⟨g', hg', hgg⟩ : ∃ g' : ℂ → ℂ, Measurable g' ∧ ∀ v ∈ V, g' v = g v :=
    ⟨V.piecewise g fun _ => 0, hg.continuousOn.measurable_piecewise continuousOn_const hV.measurableSet, fun v hv => piecewise_eq_of_mem _ _ _ hv⟩
  let δ : ℕ → ℝ := fun n => 4 * (1 / 2) ^ n
  let A : ℕ → ℕ → Set (Curve × ℂ) := fun j n => {p | p.2 ∈ box j ∩ V ∧ Near p.1 (g' p.2) (δ n * (g' p.2).im)}
  have hA : ∀ j n, MeasurableSet (A j n) := fun j n => by
    have h1 : Measurable fun p : Curve × ℂ => (p.1, g' p.2, δ n * (g' p.2).im) :=
      measurable_fst.prodMk ((hg'.comp measurable_snd).prodMk ((Complex.measurable_im.comp (hg'.comp measurable_snd)).const_mul _))
    exact (((isCompact_box j).measurableSet.inter hV.measurableSet).preimage measurable_snd).inter (h1 measurable_near)
  set ρ : ℝ := (1 / 2 : ℝ) ^ (a / 2) with hρd
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hρn : ∀ n : ℕ, ρ ^ n = ((1 / 2 : ℝ) ^ n) ^ (a / 2) := fun n => by
    rw [hρd, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  -- the expected areas
  have hE : ∀ j n, ∫⁻ c, volume (Prod.mk c ⁻¹' A j n) ∂μ ≤ ENNReal.ofReal ((volume (box j)).toReal * (C * 4 ^ a) * (ρ ^ n * ρ ^ n)) := fun j n => by
    rw [← Measure.prod_apply (hA j n), Measure.prod_apply_symm (hA j n)]
    have hδ : 0 < δ n := by positivity
    have h1 : ∀ x, μ ((fun c => (c, x)) ⁻¹' A j n) ≤ (box j).indicator (fun _ => ENNReal.ofReal (C * δ n ^ a)) x := fun x => by
      by_cases hx : x ∈ box j ∩ V
      · rw [indicator_of_mem hx.1]
        refine (measure_mono fun c hc => hc.2).trans (hone (g' x) ?_ (δ n) hδ)
        rw [hgg x hx.2]; exact hm x hx.2
      · have : (fun c => (c, x)) ⁻¹' A j n = ∅ := eq_empty_of_forall_notMem fun c hc => hx hc.1
        rw [this, measure_empty]; exact zero_le
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_indicator_const (isCompact_box j).measurableSet, ← ENNReal.ofReal_toReal (isCompact_box j).measure_lt_top.ne,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h2 : δ n ^ a = 4 ^ a * (ρ ^ n * ρ ^ n) := by
      show (4 * (1 / 2 : ℝ) ^ n) ^ a = _
      rw [hρn, ← Real.rpow_add (by positivity), add_halves, ← Real.mul_rpow (by norm_num) (by positivity)]
    rw [h2]; ring
  have hgeo : ∀ j, ∀ᵐ c ∂μ, ∃ S : ℝ, 0 ≤ S ∧ ∀ n, volume (Prod.mk c ⁻¹' A j n) ≤ ENNReal.ofReal (S * ρ ^ n) := fun j =>
    geo_bound (fun n => (measurable_measure_prodMk_left (hA j n)).aemeasurable) hρ hρ1 (hE j)
  filter_upwards [hT, ae_all_iff.2 hgeo] with c hc hgc
  refine thinIn_of_box fun j => ?_
  obtain ⟨S, hS, hSn⟩ := hgc j
  obtain ⟨α, D, hα, hD⟩ := hL (box j) (isCompact_box j) (box_subset_H j)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * (j : ℝ) + 2) by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hmono : Monotone fun ε => volume (nearSet (box j) (T c) ε) := fun ε ε' h => measure_mono fun z hz => ⟨hz.1, hz.2.imp fun y hy => ⟨hy.1, hy.2.trans h⟩⟩
  refine power_of_geo (D := S + max D 0) (β := min (a / 2) α) (n₀ := max n₀ 1) hmono
    (ne_top_of_le_ne_top (isCompact_box j).measure_lt_top.ne (measure_mono fun z hz => hz.1)) (add_nonneg hS (le_max_right _ _)) (lt_min (by positivity) hα)
    fun n hn => ?_
  set r : ℝ := (1 / 2) ^ n with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr2 : r ≤ 1 / 2 := by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ((le_max_right _ _).trans hn)
    rwa [pow_one] at this
  have hrj : r ≤ 1 / (2 * (j : ℝ) + 2) := (pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_left _ _).trans hn)).trans hn₀.le
  have h4 : ((1 : ℝ) / 4) ^ n = r ^ 2 := by rw [hr, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hsub : nearSet (box j) (T c) ((1 / 4) ^ n) ⊆ Prod.mk c ⁻¹' A j n ∪ nearSet (box j) L r := by
    rintro x ⟨hx, w, hw, hd⟩
    rw [h4] at hd
    by_cases hb : ball x r ⊆ QuantumZipper.H \ L
    · left
      have hwb : w ∈ ball x r := by rw [mem_ball, dist_comm]; exact hd.trans_lt (by nlinarith)
      obtain ⟨h5, h6⟩ := hc x r hb w hw hwb
      have hxV := h5 (mem_ball_self hr0)
      refine ⟨⟨hx, hxV⟩, g w, h6, ?_⟩
      show dist (g' x) (g w) ≤ 4 * r * (g' x).im
      rw [hgg x hxV]
      exact pick hr2 (hg.mono h5) (fun v hv => hm v (h5 hv)) hwb (by rw [dist_comm]; exact hd)
    · right
      obtain ⟨v, hv, hv'⟩ := not_subset.1 hb
      have hvH : v ∈ QuantumZipper.H := box_subset_H _ (cthickening_box hrj (mem_cthickening_of_dist_le v x r _ hx (mem_ball.1 hv).le))
      have hvL : v ∈ L := by by_contra h; exact hv' ⟨hvH, h⟩
      exact ⟨hx, v, hvL, by rw [dist_comm]; exact (mem_ball.1 hv).le⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (hSn n) (hD r ⟨hr0, hr1⟩)).trans ?_))
  have h7 : ρ ^ n ≤ r ^ min (a / 2) α := by rw [hρn]; exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (min_le_left _ _)
  have h8 : D * r ^ α ≤ max D 0 * r ^ min (a / 2) α :=
    mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (min_le_right _ _)) (Real.rpow_nonneg hr0.le _) (le_max_right _ _)
  have hrm : 0 ≤ r ^ min (a / 2) α := Real.rpow_nonneg hr0.le _
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg hS hrm) (mul_nonneg (le_max_right _ _) hrm)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h7 hS)) (ENNReal.ofReal_le_ofReal h8)

/-- **The curves with a thin trace are a measurable set.** -/
theorem measurable_thin : MeasurableSet {c : Curve | ThinIn c.finiteTrace} := by
  have e : {c : Curve | ThinIn c.finiteTrace} = ⋂ j, {c | ∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearSet (box j) c.finiteTrace ε) ≤
      ENNReal.ofReal (C * ε ^ α)} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h j => h _ (isCompact_box j) (box_subset_H j), thinIn_of_box⟩
  rw [e]
  refine MeasurableSet.iInter fun j => ?_
  have hmono : ∀ c : Curve, Monotone fun ε => volume (nearSet (box j) c.finiteTrace ε) := fun c ε ε' h =>
    measure_mono fun z hz => ⟨hz.1, hz.2.imp fun y hy => ⟨hy.1, hy.2.trans h⟩⟩
  have h1 : ∀ c : Curve, _ := fun c => N78_1Small.exists_bound_iff _ (hmono c)
  simp only [h1, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun α => MeasurableSet.iUnion fun C => MeasurableSet.iInter fun n =>
    measurableSet_le (N78_1Small.measurable_volume_near (box j) (isCompact_box j) _) measurable_const

end IGBlueprint.Lib.N78_Mot

import IGBlueprint.Lib.N27_1ChartRead
import IGBlueprint.Lib.N1_1LiftMeas

/-! Node 27.1 (board draft, igc-c2): the chart term read measurably from a chart read.

Let `Gc : Curve × ℂ → Sph` be a measurable chart read, for instance the one from
`exists_prefix_chart_read` (draft N27_1HullRead). From it:
- `capRead`: the capacity, as `lim log‖uₙ·chart(uₙ)‖` with `uₙ = 1/(n+2)`;
- `derivRead`: `chart′`, as a limit of difference quotients;
- `chartTermRead`: the chart term, as the limit of the grid formula of
  `eventually_chartTerm_grid`.
All three are measurable (`measurable_capRead`, `measurable_derivRead`,
`measurable_chartTermRead`). When `Gc (c, ·)` is the plane chart `e.inv s` on the closed disc,
they equal `s`, `chart′` and `e.chartTerm p s ∘ chart` (`capRead_eq`, `derivRead_eq`,
`chartTermRead_eq`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

section Read

variable (Gc : Curve × ℂ → Sph)

def chartRd (c : Curve) (u : ℂ) : ℂ := value (Gc (c, u))

/-- The sample points `1/(n+2)`. -/
def uSeq (n : ℕ) : ℂ := (((n : ℝ) + 2)⁻¹ : ℝ)

def capRead (c : Curve) : ℝ :=
  limUnder atTop fun n : ℕ => Real.log ‖uSeq n * chartRd Gc c (uSeq n)‖

def derivRead (c : Curve) (u : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => (uSeq n)⁻¹ * (chartRd Gc c (u + uSeq n) - chartRd Gc c u)

def gQr (c : Curve) (u : ℂ) : ℂ :=
  if u = 0 then 1 else chartRd Gc c u * u / Real.exp (capRead Gc c)

def gLr (c : Curve) (u : ℂ) : ℂ :=
  if u = 0 then 1 else
    -(chartRd Gc c u) ^ 2 * (derivRead Gc c u)⁻¹ / Real.exp (capRead Gc c)

def chartTermSeq (p : Seed) (c : Curve) (w : ℂ) (m : ℕ) : ℝ :=
  p.a * gridArg (gQr Gc c) w m - p.σ * gridArg (gLr Gc c) w m +
    p.b * (Real.log ‖chartRd Gc c w‖ + Real.log ‖w‖ - capRead Gc c) + p.b * capRead Gc c -
      π * p.σ

def chartTermRead (p : Seed) (c : Curve) (w : ℂ) : ℝ :=
  limUnder atTop (chartTermSeq Gc p c w)

variable {Gc}

theorem measurable_chartRd (hG : Measurable Gc) :
    Measurable (fun q : Curve × ℂ => chartRd Gc q.1 q.2) :=
  N1_1.measurable_value.comp hG

theorem measurable_capRead (hG : Measurable Gc) : Measurable (capRead Gc) := by
  have h (n : ℕ) : Measurable fun c : Curve => Real.log ‖uSeq n * chartRd Gc c (uSeq n)‖ :=
    Real.measurable_log.comp (measurable_norm.comp (measurable_const.mul
      ((measurable_chartRd hG).comp (measurable_id.prodMk measurable_const))))
  exact (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

theorem measurable_derivRead (hG : Measurable Gc) :
    Measurable (fun q : Curve × ℂ => derivRead Gc q.1 q.2) := by
  have h (n : ℕ) : Measurable fun q : Curve × ℂ =>
      (uSeq n)⁻¹ * (chartRd Gc q.1 (q.2 + uSeq n) - chartRd Gc q.1 q.2) :=
    measurable_const.mul (((measurable_chartRd hG).comp
      (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub (measurable_chartRd hG))
  exact (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

theorem measurable_gQr (hG : Measurable Gc) :
    Measurable (Function.uncurry (gQr Gc)) := by
  have hs : MeasurableSet {q : Curve × ℂ | q.2 = 0} := measurableSet_eq_fun measurable_snd
    measurable_const
  have hexp : Measurable fun q : Curve × ℂ => ((Real.exp (capRead Gc q.1) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_capRead hG).comp
      measurable_fst))
  show Measurable fun q : Curve × ℂ =>
    if q.2 = 0 then (1 : ℂ) else chartRd Gc q.1 q.2 * q.2 / Real.exp (capRead Gc q.1)
  exact Measurable.ite hs measurable_const (((measurable_chartRd hG).mul measurable_snd).div hexp)

theorem measurable_gLr (hG : Measurable Gc) :
    Measurable (Function.uncurry (gLr Gc)) := by
  have hs : MeasurableSet {q : Curve × ℂ | q.2 = 0} := measurableSet_eq_fun measurable_snd
    measurable_const
  have hexp : Measurable fun q : Curve × ℂ => ((Real.exp (capRead Gc q.1) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_capRead hG).comp
      measurable_fst))
  show Measurable fun q : Curve × ℂ =>
    if q.2 = 0 then (1 : ℂ) else
      -(chartRd Gc q.1 q.2) ^ 2 * (derivRead Gc q.1 q.2)⁻¹ / Real.exp (capRead Gc q.1)
  exact Measurable.ite hs measurable_const
    ((((measurable_chartRd hG).pow_const 2).neg.mul (measurable_derivRead hG).inv).div hexp)

theorem measurable_chartTermRead (hG : Measurable Gc) (p : Seed) :
    Measurable (fun q : Curve × ℂ => chartTermRead Gc p q.1 q.2) := by
  have hcap : Measurable fun q : Curve × ℂ => capRead Gc q.1 :=
    (measurable_capRead hG).comp measurable_fst
  have h (m : ℕ) : Measurable fun q : Curve × ℂ => chartTermSeq Gc p q.1 q.2 m := by
    unfold chartTermSeq
    have h1 := measurable_gridArg (measurable_gQr hG) m
    have h2 := measurable_gridArg (measurable_gLr hG) m
    have h3 : Measurable fun q : Curve × ℂ => Real.log ‖chartRd Gc q.1 q.2‖ :=
      Real.measurable_log.comp (measurable_norm.comp (measurable_chartRd hG))
    have h4 : Measurable fun q : Curve × ℂ => Real.log ‖q.2‖ :=
      Real.measurable_log.comp (measurable_norm.comp measurable_snd)
    exact ((((measurable_const.mul h1).sub (measurable_const.mul h2)).add
      (measurable_const.mul ((h3.add h4).sub hcap))).add (measurable_const.mul hcap)).sub
      measurable_const
  exact (StronglyMeasurable.limUnder fun m => (h m).stronglyMeasurable).measurable

end Read

section Ident

variable {Gc : Curve × ℂ → Sph} {e : PlaneRay} {s : ℝ} {c : Curve}

theorem tendsto_uSeq : Tendsto uSeq atTop (𝓝[≠] 0) := by
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hc : Tendsto uSeq atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hr
    rwa [Complex.ofReal_zero] at this
  refine tendsto_nhdsWithin_iff.2 ⟨hc, Eventually.of_forall fun n => ?_⟩
  show uSeq n ≠ 0
  unfold uSeq
  exact Complex.ofReal_ne_zero.2 (inv_ne_zero (by positivity))

theorem norm_uSeq_le (n : ℕ) : ‖uSeq n‖ ≤ 1 / 2 := by
  unfold uSeq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity))]
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

variable (hf : reciprocalDisk (e.trace s) s (e.inv s))
  (hGc : ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z))

include hGc in
theorem chartRd_eq {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    chartRd Gc c u = N21_3.chart (e.inv s) u := by
  show value (Gc (c, u)) = value (e.inv s (pt u))
  rw [hGc u (subset_closure hu)]

include hf in
/-- `u·chart(u) → eˢ` at the origin. -/
theorem tendsto_mul_chart :
    Tendsto (fun u => u * N21_3.chart (e.inv s) u) (𝓝[≠] 0) (𝓝 (Real.exp s : ℂ)) := by
  have hd : HasDerivAt (N21_3.recipChart (e.inv s)) (Real.exp (-s) : ℂ) 0 := by
    have h := (N21_3.differentiableAt_chartRecip_zero hf).hasDerivAt
    rwa [N21_3.deriv_chartRecip hf] at h
  have hsl := hd.tendsto_slope_zero
  simp only [zero_add, N21_3.recipChart_zero hf, sub_zero, smul_eq_mul] at hsl
  have hne : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hinv := hsl.inv₀ hne
  have hval : ((Real.exp (-s) : ℂ))⁻¹ = (Real.exp s : ℂ) := by
    rw [← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
  rw [hval] at hinv
  refine hinv.congr' ?_
  filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set ℂ) (ball_mem_nhds (0 : ℂ) one_pos)] with u hu
  have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu.2, hu.1⟩
  have hr : N21_3.recipChart (e.inv s) u = (N21_3.chart (e.inv s) u)⁻¹ :=
    N21_3.chartRecip_eq hf hp
  rw [hr, mul_inv, inv_inv, inv_inv]

include hf hGc in
theorem capRead_eq : capRead Gc c = s := by
  have hb (n : ℕ) : uSeq n ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_uSeq_le n) (by norm_num))
  have h1 := (tendsto_mul_chart hf).comp tendsto_uSeq
  have h2 : Tendsto (fun n : ℕ => Real.log ‖uSeq n * N21_3.chart (e.inv s) (uSeq n)‖) atTop
      (𝓝 s) := by
    have hn : ‖((Real.exp s : ℝ) : ℂ)‖ = Real.exp s := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
    have h1' := (continuous_norm.tendsto _).comp h1
    rw [hn] at h1'
    have hl := (Real.continuousAt_log (Real.exp_pos s).ne').tendsto.comp h1'
    rw [Real.log_exp] at hl
    exact hl
  unfold capRead
  refine (h2.congr fun n => ?_).limUnder_eq
  rw [chartRd_eq hGc (hb n)]

include hf hGc in
theorem derivRead_eq {u : ℂ} (hu : u ∈ (N21_3.puncDisc : Set ℂ)) :
    derivRead Gc c u = deriv (N21_3.chart (e.inv s)) u := by
  have hnhds : (N21_3.puncDisc : Set ℂ) ∈ 𝓝 u := N21_3.puncDisc.isOpen.mem_nhds hu
  have hd : HasDerivAt (N21_3.chart (e.inv s)) (deriv (N21_3.chart (e.inv s)) u) u :=
    ((N21_3.isConformalBijection_chart hf).1.differentiableAt hnhds).hasDerivAt
  have hsl := hd.tendsto_slope_zero.comp tendsto_uSeq
  have hball : ∀ᶠ n : ℕ in atTop, u + uSeq n ∈ ball (0 : ℂ) 1 := by
    have hadd : Tendsto (fun n => u + uSeq n) atTop (𝓝 u) := by
      have := (tendsto_const_nhds (x := u)).add (tendsto_nhdsWithin_iff.1 tendsto_uSeq).1
      rwa [add_zero] at this
    exact hadd (isOpen_ball.mem_nhds hu.1)
  unfold derivRead
  refine (hsl.congr' ?_).limUnder_eq
  filter_upwards [hball] with n hn
  simp only [Function.comp_apply, smul_eq_mul]
  rw [chartRd_eq hGc hn, chartRd_eq hGc hu.1]

/-- Grid sums only see the segment `[0, w]`. -/
theorem gridArg_congr {g₁ g₂ : ℂ → ℂ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (h : ∀ u ∈ ball (0 : ℂ) 1, g₁ u = g₂ u) (m : ℕ) : gridArg g₁ w m = gridArg g₂ w m := by
  unfold gridArg
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le i) (Finset.mem_range.1 hi)
  have hi' : i + 1 ≤ m := Finset.mem_range.1 hi
  have hmem : ∀ j ≤ m, N21_3.tgrid 0 1 m j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨N21_3.tgrid_ge 0 1 zero_le_one m j, N21_3.tgrid_le 0 1 zero_le_one hj hm0⟩
  rw [h _ (mapsTo_segment hw (hmem (i + 1) hi')), h _ (mapsTo_segment hw (hmem i (by omega)))]

include hf hGc in
/-- **The measurable chart-term read is the chart term.** -/
theorem chartTermRead_eq (p : Seed) {w : ℂ} (hw : w ∈ (N21_3.puncDisc : Set ℂ)) :
    chartTermRead Gc p c w = e.chartTerm p s (N21_3.chart (e.inv s) w) := by
  have hcap := capRead_eq hf hGc
  have hQ : ∀ u ∈ ball (0 : ℂ) 1, gQr Gc c u = gQ e s u := by
    intro u hu
    unfold gQr gQ
    by_cases h0 : u = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, chartRd_eq hGc hu, hcap]
  have hL : ∀ u ∈ ball (0 : ℂ) 1, gLr Gc c u = gL e s u := by
    intro u hu
    unfold gLr gL
    by_cases h0 : u = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, chartRd_eq hGc hu, derivRead_eq hf hGc ⟨hu, h0⟩, hcap]
  unfold chartTermRead
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [eventually_chartTerm_grid hf p hw] with m hm
  rw [hm]
  unfold chartTermSeq
  rw [gridArg_congr hw.1 hQ, gridArg_congr hw.1 hL, chartRd_eq hGc hw.1, hcap]

end Ident

end IGBlueprint.Lib.N27_1

import IGBlueprint.Lib.N27_1ArgGrid
import IGBlueprint.Lib.N27_1ChartIdent
import IGBlueprint.Lib.N21_3Cmp

/-! Node 27.1 (board draft, igc-c2): the `Q` part of the chart term as a grid limit.

On the unit ball set `logQ u = Q(chart u)` for `u ≠ 0` and `logQ 0 = 0`, and set
`gQ u = chart(u)·u/eˢ` for `u ≠ 0` and `gQ 0 = 1`. Then `exp ∘ logQ = gQ` and `logQ` is
continuous on the ball. At `0` this uses `chart = recipChart⁻¹ → ∞` (`tendsto_chart_zero`) and
`Q → 0` at infinity. Hence `Im Q(chart w)` is eventually the grid sum `gridArg gQ w m`
(`eventually_gridArg_Q`). That sum is measurable in `(prefix, w)` once `chart` is read
measurably (`exists_prefix_chart_read`, draft N27_1HullRead). The `L` part is the same with
`gL u = −chart(u)²/(chart′(u)·eˢ)`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

variable {e : PlaneRay} {s : ℝ}

/-- **The plane chart tends to infinity at the origin.** -/
theorem tendsto_chart_zero (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    Tendsto (N21_3.chart (e.inv s)) (𝓝[≠] 0) (cocompact ℂ) := by
  have h0 := N21_3.zero_mem_trace e s
  have hg := N21_3.differentiableOn_recipChart hf h0
  have hi := N21_3.injOn_recipChart hf h0
  have hz := N21_3.recipChart_zero hf
  have hc : ContinuousAt (N21_3.recipChart (e.inv s)) 0 :=
    (hg.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  have h1 : Tendsto (N21_3.recipChart (e.inv s)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hc.tendsto
      rw [hz] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set ℂ) (ball_mem_nhds (0 : ℂ) one_pos)]
        with u hu
      intro hr
      exact (mem_compl_singleton_iff.1 hu.1)
        (hi hu.2 (mem_ball_self one_pos) ((mem_singleton_iff.1 hr).trans hz.symm))
  have h2 : Tendsto (fun u => (N21_3.recipChart (e.inv s) u)⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero.comp h1
  refine h2.congr' ?_
  filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set ℂ) (ball_mem_nhds (0 : ℂ) one_pos)] with u hu
  have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu.2, hu.1⟩
  have hr : N21_3.recipChart (e.inv s) u = (N21_3.chart (e.inv s) u)⁻¹ :=
    N21_3.chartRecip_eq hf hp
  rw [hr, inv_inv]

/-- The normalised logarithm `Q ∘ chart`, extended by `0` at the origin. -/
def logQ (e : PlaneRay) (s : ℝ) (u : ℂ) : ℂ :=
  if u = 0 then 0 else
    e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (N21_3.chart (e.inv s) u)

/-- Its exponential `chart·id/eˢ`, extended by `1` at the origin. -/
def gQ (e : PlaneRay) (s : ℝ) (u : ℂ) : ℂ :=
  if u = 0 then 1 else N21_3.chart (e.inv s) u * u / Real.exp s

theorem continuousAt_logQ_zero (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ContinuousAt (logQ e s) 0 := by
  rw [← continuousWithinAt_compl_self]
  show Tendsto (logQ e s) (𝓝[≠] 0) (𝓝 (logQ e s 0))
  have hl0 : logQ e s 0 = 0 := if_pos rfl
  rw [hl0]
  have hQ := (N21_3.extLog_Q_spec hf).2.1
  refine (hQ.comp (tendsto_chart_zero hf)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  show _ = logQ e s u
  rw [logQ, if_neg hu0]
  try rfl

theorem continuousOn_logQ (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ContinuousOn (logQ e s) (ball 0 1) := by
  intro u hu
  by_cases h0 : u = 0
  · subst h0; exact (continuousAt_logQ_zero hf).continuousWithinAt
  · have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu, h0⟩
    have hnhds : (N21_3.puncDisc : Set ℂ) ∈ 𝓝 u := N21_3.puncDisc.isOpen.mem_nhds hp
    have hch := (N21_3.isConformalBijection_chart hf).1.continuousOn
    have hQc := (N21_3.extLog_Q_spec hf).1.continuousOn
    have hmaps : MapsTo (N21_3.chart (e.inv s)) (N21_3.puncDisc : Set ℂ) (e.exterior s) :=
      fun v hv => chart_mem_exterior hf hv
    have hcw : ContinuousWithinAt
        (fun v => e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (N21_3.chart (e.inv s) v))
        (N21_3.puncDisc : Set ℂ) u :=
      (hQc _ (hmaps hp)).comp (hch u hp) hmaps
    have hca := hcw.continuousAt hnhds
    refine (hca.congr ?_).continuousWithinAt
    filter_upwards [hnhds] with v hv
    have hv0 : v ≠ 0 := hv.2
    rw [logQ, if_neg hv0]

theorem exp_logQ (hf : reciprocalDisk (e.trace s) s (e.inv s)) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    Complex.exp (logQ e s u) = gQ e s u := by
  by_cases h0 : u = 0
  · simp [logQ, gQ, h0]
  · have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu, h0⟩
    rw [logQ, gQ, if_neg h0, if_neg h0, (N21_3.extLog_Q_spec hf).2.2 _ (chart_mem_exterior hf hp),
      N21_3.jCoord_chart hf hp]

theorem mapsTo_segment {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MapsTo (fun τ : ℝ => (τ : ℂ) * w) (Icc 0 1) (ball 0 1) := by
  intro τ hτ
  have hw' := mem_ball_zero_iff.1 hw
  show (τ : ℂ) * w ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  nlinarith [mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg w)]

/-- **`Im Q(chart w)` is eventually a grid sum.** -/
theorem eventually_gridArg_Q (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ}
    (hw : w ∈ (N21_3.puncDisc : Set ℂ)) :
    ∀ᶠ m in atTop, gridArg (gQ e s) w m =
      (e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (N21_3.chart (e.inv s) w)).im := by
  have hb : w ∈ ball (0 : ℂ) 1 := hw.1
  have hseg := mapsTo_segment hb
  have hℓ : ContinuousOn (fun τ : ℝ => logQ e s ((τ : ℂ) * w)) (Icc 0 1) :=
    (continuousOn_logQ hf).comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
      hseg
  have h := eventually_gridArg_eq hℓ (fun τ hτ => exp_logQ hf (hseg hτ)) (if_pos rfl)
  have hw0 : w ≠ 0 := hw.2
  filter_upwards [h] with m hm
  rw [hm, logQ, if_neg hw0]

/-! ### The `L` part -/

/-- The normalised logarithm `L ∘ chart`, extended by `0` at the origin. -/
def logL (e : PlaneRay) (s : ℝ) (u : ℂ) : ℂ :=
  if u = 0 then 0 else
    e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) (N21_3.chart (e.inv s) u)

/-- Its exponential `−chart²/(chart′·eˢ)`, extended by `1` at the origin. -/
def gL (e : PlaneRay) (s : ℝ) (u : ℂ) : ℂ :=
  if u = 0 then 1 else
    -(N21_3.chart (e.inv s) u) ^ 2 * (deriv (N21_3.chart (e.inv s)) u)⁻¹ / Real.exp s

theorem continuousAt_logL_zero (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ContinuousAt (logL e s) 0 := by
  rw [← continuousWithinAt_compl_self]
  show Tendsto (logL e s) (𝓝[≠] 0) (𝓝 (logL e s 0))
  have hl0 : logL e s 0 = 0 := if_pos rfl
  rw [hl0]
  have hL := (N21_3.extLog_L_spec hf).2.1
  refine (hL.comp (tendsto_chart_zero hf)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  show _ = logL e s u
  rw [logL, if_neg hu0]
  try rfl

theorem continuousOn_logL (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ContinuousOn (logL e s) (ball 0 1) := by
  intro u hu
  by_cases h0 : u = 0
  · subst h0; exact (continuousAt_logL_zero hf).continuousWithinAt
  · have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu, h0⟩
    have hnhds : (N21_3.puncDisc : Set ℂ) ∈ 𝓝 u := N21_3.puncDisc.isOpen.mem_nhds hp
    have hch := (N21_3.isConformalBijection_chart hf).1.continuousOn
    have hLc := (N21_3.extLog_L_spec hf).1.continuousOn
    have hmaps : MapsTo (N21_3.chart (e.inv s)) (N21_3.puncDisc : Set ℂ) (e.exterior s) :=
      fun v hv => chart_mem_exterior hf hv
    have hcw : ContinuousWithinAt
        (fun v => e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s)
          (N21_3.chart (e.inv s) v))
        (N21_3.puncDisc : Set ℂ) u :=
      (hLc _ (hmaps hp)).comp (hch u hp) hmaps
    have hca := hcw.continuousAt hnhds
    refine (hca.congr ?_).continuousWithinAt
    filter_upwards [hnhds] with v hv
    have hv0 : v ≠ 0 := hv.2
    rw [logL, if_neg hv0]

theorem exp_logL (hf : reciprocalDisk (e.trace s) s (e.inv s)) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    Complex.exp (logL e s u) = gL e s u := by
  by_cases h0 : u = 0
  · simp [logL, gL, h0]
  · have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu, h0⟩
    have hx := chart_mem_exterior hf hp
    have hd : deriv (e.jCoord s) (N21_3.chart (e.inv s) u) =
        (deriv (N21_3.chart (e.inv s)) u)⁻¹ := by
      rw [(N21_3.hasDerivAt_jCoord hf hx).deriv, N21_3.jCoord_chart hf hp]
    rw [logL, gL, if_neg h0, if_neg h0, (N21_3.extLog_L_spec hf).2.2 _ hx, hd]

/-- **`Im L(chart w)` is eventually a grid sum.** -/
theorem eventually_gridArg_L (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ}
    (hw : w ∈ (N21_3.puncDisc : Set ℂ)) :
    ∀ᶠ m in atTop, gridArg (gL e s) w m =
      (e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s)
        (N21_3.chart (e.inv s) w)).im := by
  have hb : w ∈ ball (0 : ℂ) 1 := hw.1
  have hseg := mapsTo_segment hb
  have hℓ : ContinuousOn (fun τ : ℝ => logL e s ((τ : ℂ) * w)) (Icc 0 1) :=
    (continuousOn_logL hf).comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
      hseg
  have h := eventually_gridArg_eq hℓ (fun τ hτ => exp_logL hf (hseg hτ)) (if_pos rfl)
  have hw0 : w ≠ 0 := hw.2
  filter_upwards [h] with m hm
  rw [hm, logL, if_neg hw0]

/-- **The chart term at a chart point, as a limit of grid sums.** With `x = chart w`, the
chart term is `a·lim gridArg gQ − σ·lim gridArg gL + b·(log‖x‖ + log‖w‖ − s) + b·s − π·σ`. -/
theorem eventually_chartTerm_grid (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) {w : ℂ}
    (hw : w ∈ (N21_3.puncDisc : Set ℂ)) :
    ∀ᶠ m in atTop, e.chartTerm p s (N21_3.chart (e.inv s) w) =
      p.a * gridArg (gQ e s) w m - p.σ * gridArg (gL e s) w m +
        p.b * (Real.log ‖N21_3.chart (e.inv s) w‖ + Real.log ‖w‖ - s) + p.b * s - π * p.σ := by
  filter_upwards [eventually_gridArg_Q hf hw, eventually_gridArg_L hf hw] with m hQ hL
  have hre := (chartTerm_phase hf hw).2.1
  rw [hQ, hL, ← hre]
  try rfl

end IGBlueprint.Lib.N27_1

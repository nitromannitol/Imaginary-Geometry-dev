import IGBlueprint.Lib.N21_3Cmp
import IGBlueprint.Lib.N23_1ObserverChart
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.KoebeReciprocal

/-! # 27.1 board draft (igc-c2): the stop chart read from a decoded prefix curve

In the cap chain of the corridor route (`positive_of_corridor`), each step decoder
`Φ n : Fld C.obs × Curve → Curve` sees only the field and the previously decoded prefix *curve*.
A curve is time-less (a reparametrisation class). To pull the field back through the stop's
exterior chart `e.inv s`, the chart must be a Borel function of that prefix curve alone.

* `capacity_eq_of_reciprocalDisk`: the radial capacity of a hull is unique. This is the Schwarz
  lemma applied to the comparison map of `N21_3Cmp` in both directions. Lib proves uniqueness of
  the chart only at a fixed time (`N21_3Uniq`).
* `hullChart_eq`: hence the hull-normalised chart `N23_1.hullChart K` is the exterior inverse at
  the true capacity.
* `exists_hull_chart`: the stop chart `e.inv s` of a generated ray is a Borel function of its hull
  as a compact set (from `N23_1.exists_compact_chart`). The stop time is not needed as an input.
* `curveHull`: the hull of a curve that starts at `0` and avoids `∞`, read by the
  `traceHullRead` grid limit of the driver `t ↦ c(min eᵗ 1)`. It is Borel (`measurable_rep`),
  and `coe_curveHull` shows it is the curve's finite trace.
* `exists_prefix_chart_read`: one measurable `G : Curve × ℂ → Sph` with
  `G (c, z) = e.inv s (pt z)` whenever the curve `c` traces `e.trace s` from `0`.

Statements use only S27-free Lib modules. Board only, not compiled before b65. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- **The radial capacity of a hull is unique.** Two normalised exterior maps of the same hull
`K ∋ 0`, at capacities `s` and `t`, have `s = t`. The comparison map `g_t⁻¹ ∘ g_s` is a holomorphic
self-map of the unit disc fixing `0` with `log ‖(g_t⁻¹ ∘ g_s)'(0)‖ = t - s`
(`N21_3.log_norm_deriv_cmpMap`). By the Schwarz lemma `t - s ≤ 0`, and symmetrically. -/
theorem capacity_eq_of_reciprocalDisk {K : Set ℂ} {s t : ℝ} {fs ft : SphereMap}
    (hs : reciprocalDisk K s fs) (ht : reciprocalDisk K t ft) (h0 : (0 : ℂ) ∈ K) : s = t := by
  have key : ∀ {a b : ℝ} {fa fb : SphereMap}, reciprocalDisk K a fa → reciprocalDisk K b fb →
      b ≤ a := by
    intro a b fa fb ha hb
    have hB : N21_3.cmpDom fa fb = ball 0 1 := by
      refine Subset.antisymm (fun w hw => hw.1) fun w hw => ?_
      by_cases hw0 : w = 0
      · rw [hw0]
        exact N21_3.zero_mem_cmpDom ha hb subset_rfl h0
      have hwP := N21_3.mem_puncDisc hw hw0
      obtain ⟨v, hvP, hv⟩ := N21_3.exists_chart_eq hb ha subset_rfl h0 hwP
      refine ⟨hw, v, hvP.1, ?_⟩
      rw [N21_3.recipChart_eq hb hvP, N21_3.recipChart_eq ha hwP, hv]
    have hΦ := N21_3.isConformalBijection_cmpMap ha hb subset_rfl h0
    rw [hB] at hΦ
    have hmaps : MapsTo (N21_3.cmpMap fa fb) (ball 0 1)
        (closedBall (N21_3.cmpMap fa fb 0) 1) := by
      rw [N21_3.cmpMap_zero ha hb subset_rfl h0]
      exact fun w hw => ball_subset_closedBall (hΦ.2.mapsTo hw)
    have hle : ‖deriv (N21_3.cmpMap fa fb) 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hΦ.1 hmaps one_pos
    have hlog := N21_3.log_norm_deriv_cmpMap ha hb subset_rfl h0
    have hnp : Real.log ‖deriv (N21_3.cmpMap fa fb) 0‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hle
    linarith
  exact le_antisymm (key ht hs) (key hs ht)

/-- The capacity chosen by `N23_1.hullCapacity` is the true capacity. -/
theorem hullCapacity_eq {K : NonemptyCompacts ℂ} {s : ℝ}
    (hK : reciprocalDisk (K : Set ℂ) s (exteriorInverse (K : Set ℂ) s))
    (h0 : (0 : ℂ) ∈ (K : Set ℂ)) : N23_1.hullCapacity K = s :=
  capacity_eq_of_reciprocalDisk (N23_1.reciprocal_hullChart ⟨h0, s, hK⟩) hK h0

/-- The hull-normalised chart is the exterior inverse at the true capacity. -/
theorem hullChart_eq {K : NonemptyCompacts ℂ} {s : ℝ}
    (hK : reciprocalDisk (K : Set ℂ) s (exteriorInverse (K : Set ℂ) s))
    (h0 : (0 : ℂ) ∈ (K : Set ℂ)) : N23_1.hullChart K = exteriorInverse (K : Set ℂ) s := by
  show exteriorInverse (K : Set ℂ) (N23_1.hullCapacity K) = _
  rw [hullCapacity_eq hK h0]

/-- **The stop chart is a Borel function of the hull.** One measurable `G` reads the exterior
chart `e.inv s` of every generated ray at every time from the hull `e.trace s` as a compact set.
The capacity time is recovered from the hull. -/
theorem exists_hull_chart :
    ∃ G : NonemptyCompacts ℂ × ℂ → Sph, Measurable G ∧
      ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (K : NonemptyCompacts ℂ),
        (K : Set ℂ) = e.trace s → ∀ z ∈ closure D, G (K, z) = e.inv s (pt z) := by
  obtain ⟨F, hF, hFread⟩ := N23_1.exists_compact_chart
  refine ⟨F, hF, fun e hg s K hK z hz => ?_⟩
  have hrec : reciprocalDisk (K : Set ℂ) s (exteriorInverse (K : Set ℂ) s) := by
    rw [hK]
    exact (N74_1Ray.atTip_of_generated hg s).1
  have h0 : (0 : ℂ) ∈ (K : Set ℂ) := by
    rw [hK]
    exact N74_1Ray.zero_mem_trace e s
  rw [hFread K ⟨h0, s, hrec⟩ z hz, hullChart_eq hrec h0]
  show exteriorInverse (K : Set ℂ) s (pt z) = exteriorInverse (e.trace s) s (pt z)
  rw [hK]

/-- The driver read off a curve: `t ↦ c(min eᵗ 1)` in plane coordinates. -/
def curveDriver (c : Curve) (t : ℝ) : ℂ := value (c.run (min (Real.exp t) 1))

/-- The hull of a curve, read by the finite-grid limit of `N23_1.traceHullRead` at time `0`. -/
def curveHull (c : Curve) : NonemptyCompacts ℂ := N23_1.traceHullRead 0 (curveDriver c)

theorem measurable_curveDriver : Measurable curveDriver :=
  measurable_pi_iff.2 fun t => by
    show Measurable fun c : Curve => value (c.run (min (Real.exp t) 1))
    exact N1_1.measurable_value.comp (N1_1.measurable_run _)

theorem measurable_curveHull : Measurable curveHull :=
  (N23_1.measurable_traceHullRead 0).comp measurable_curveDriver

/-- **The curve hull is the finite trace.** For a curve starting at `0` whose trace is `pt '' T`
(so it avoids `∞`), the grid read `curveHull c` is `T` as a set. The driver is continuous and tends
to `0` at `-∞`, so the auxiliary ray `⟨0, 0, curveDriver c⟩` is good (`N21_3.GoodRay`), and
`N23_1.traceHullRead_eq` identifies the read with its trace `{0} ∪ c((0, 1])`. -/
theorem coe_curveHull {c : Curve} {T : Set ℂ} (hT : c.trace = pt '' T) (h0 : c.run 0 = pt 0) :
    (curveHull c : Set ℂ) = T := by
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, ∃ z ∈ T, c.run x = pt z := by
    intro x hx
    have h : c.run x ∈ c.trace := mem_image_of_mem c.run hx
    rw [hT] at h
    obtain ⟨z, hz, he⟩ := h
    exact ⟨z, hz, he.symm⟩
  have hcl : ∀ t : ℝ, min (Real.exp t) 1 ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_min (Real.exp_pos t).le zero_le_one, min_le_right _ _⟩
  let b : PlaneRay := ⟨fun _ => 0, fun _ => 0, curveDriver c⟩
  have hb : N21_3.GoodRay b := by
    show Continuous (curveDriver c) ∧ Tendsto (curveDriver c) atBot (𝓝 0)
    refine ⟨continuous_iff_continuousAt.2 fun t => ?_, ?_⟩
    · obtain ⟨z, -, hz⟩ := hmem _ (hcl t)
      have hv := N1_1.continuousAt_value z
      rw [← hz] at hv
      exact hv.comp_of_eq (((N17_2Window.continuous_run c).comp
        (Real.continuous_exp.min continuous_const)).continuousAt (x := t)) rfl
    · have h1 : Tendsto (fun t => min (Real.exp t) 1) atBot (𝓝 0) := by
        have h := Real.tendsto_exp_atBot.min
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (𝓝 1))
        rwa [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] at h
      have h2 : Tendsto c.run (𝓝 0) (𝓝 (pt 0)) := by
        have h := (N17_2Window.continuous_run c).tendsto 0
        rwa [h0] at h
      have h3 : Tendsto value (𝓝 (pt 0)) (𝓝 0) := N1_1.continuousAt_value 0
      exact h3.comp (h2.comp h1)
  have htr : (curveHull c : Set ℂ) = b.trace 0 := N23_1.traceHullRead_eq hb 0
  rw [htr]
  ext w
  show w ∈ insert (0 : ℂ) (curveDriver c '' Iic 0) ↔ w ∈ T
  rw [Set.mem_insert_iff]
  constructor
  · rintro (rfl | ⟨t, -, rfl⟩)
    · obtain ⟨z, hz, he⟩ := hmem 0 ⟨le_rfl, zero_le_one⟩
      rw [h0] at he
      have hz0 : (0 : ℂ) = z := OnePoint.coe_injective he
      rw [hz0]
      exact hz
    · obtain ⟨z, hz, he⟩ := hmem _ (hcl t)
      show value (c.run (min (Real.exp t) 1)) ∈ T
      rw [he, N21_3.value_pt]
      exact hz
  · intro hw
    have h : pt w ∈ c.run '' unitInterval :=
      (show pt w ∈ c.trace by rw [hT]; exact mem_image_of_mem pt hw)
    obtain ⟨x, hx, hxw⟩ := h
    rcases hx.1.eq_or_lt with hx0 | hx0
    · refine Or.inl ?_
      rw [← hx0, h0] at hxw
      exact (OnePoint.coe_injective hxw).symm
    · refine Or.inr ⟨Real.log x, (Real.log_nonpos hx.1 hx.2 : Real.log x ≤ 0), ?_⟩
      show value (c.run (min (Real.exp (Real.log x)) 1)) = w
      rw [Real.exp_log hx0, min_eq_left hx.2, hxw, N21_3.value_pt]

/-- **The stop chart read from the decoded prefix curve.** One measurable `G` with
`G (c, z) = e.inv s (pt z)` on the closed disc whenever `c` is a curve from `0` tracing
`e.trace s` for a generated ray `e`. The step decoders of the cap chain may read the stop chart
from the previously decoded prefix alone, on both sides. -/
theorem exists_prefix_chart_read :
    ∃ G : Curve × ℂ → Sph, Measurable G ∧
      ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ z ∈ closure D, G (c, z) = e.inv s (pt z) := by
  obtain ⟨F, hF, hFe⟩ := exists_hull_chart
  exact ⟨fun p => F (curveHull p.1, p.2),
    hF.comp ((measurable_curveHull.comp measurable_fst).prodMk measurable_snd),
    fun e hg s c hc h0 z hz => hFe e hg s _ (coe_curveHull hc h0) z hz⟩

/-- The prefix curve of a generated ray traces its hull (`N23_1.prefix_trace_eq`). -/
theorem curveHull_prefixTo {e : PlaneRay} (hg : e.generated) (s : ℝ)
    (h0 : (e.prefixTo s).run 0 = pt 0) : (curveHull (e.prefixTo s) : Set ℂ) = e.trace s :=
  coe_curveHull (N23_1.prefix_trace_eq hg s) h0

end IGBlueprint.Lib.N27_1

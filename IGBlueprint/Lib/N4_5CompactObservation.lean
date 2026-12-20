import IGBlueprint.Lib.N4_5I
import Mathlib.Topology.Sequences

/-! A compact search along a curve remains measurable when the point to be found is itself an
observable function of the curve. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N4_5CompactObservation

/-- A varying continuous function on a fixed compact set attains a given measurable threshold
on a measurable event. -/
theorem measurableSet_exists_le_compact {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {f : Ω → X → ℝ} (hc : ∀ ω, ContinuousOn (f ω) K)
    (hm : ∀ x ∈ K, Measurable fun ω => f ω x) {r : Ω → ℝ} (hr : Measurable r) :
    MeasurableSet {ω | ∃ x ∈ K, f ω x ≤ r ω} := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  obtain ⟨D, hDK, hDc, hKD⟩ := hK.isSeparable.exists_countable_dense_subset
  have e : {ω | ∃ x ∈ K, f ω x ≤ r ω} =
      ⋂ n : ℕ, ⋃ x ∈ D, {ω | f ω x < r ω + 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hxr⟩ n
      obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.1 (hKD hx)
      have hlimK : Tendsto a atTop (𝓝[K] x) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun i => hDK (ha i)⟩
      have hf := (hc ω x hx).tendsto.comp hlimK
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨j, hj⟩ := (hf.eventually_lt_const (show f ω x < r ω + 1 / ((n : ℝ) + 1)
        by linarith)).exists
      exact ⟨a j, ha j, hj⟩
    · intro h
      obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKne (hc ω)
      refine ⟨x, hx, ?_⟩
      by_contra hxr
      have hgap := sub_pos.2 (lt_of_not_ge hxr)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap
      obtain ⟨y, hy, hyl⟩ := h n
      have hxy : f ω x ≤ f ω y := hmin (hDK hy)
      linarith
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hDc fun x hx =>
    measurableSet_lt (hm x (hDK hx)) (hr.add_const _)

open IGBlueprint IGBlueprint.Lib.CurveBorel
attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

/-- The curve hits a measurable marked point during a fixed compact interval on a measurable
event. The marked point may be chosen as a measurable function of the same curve. -/
theorem measurableSet_hits_compact {K : Set ℝ} (hK : IsCompact K) {y : Curve → Sph}
    (hy : Measurable y) : MeasurableSet {c : Curve | ∃ t ∈ K, c.run t = y c} := by
  have h := measurableSet_exists_le_compact hK
    (f := fun (c : Curve) (t : ℝ) => dist (c.run t) (y c))
    (fun c => ((N17_2Window.continuous_run c).dist continuous_const).continuousOn)
    (fun t _ => (N1_1.measurable_run t).dist hy) (r := fun _ => 0) measurable_const
  simpa only [dist_le_zero] using h

end IGBlueprint.Lib.N4_5CompactObservation

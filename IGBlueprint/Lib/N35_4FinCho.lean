import IGBlueprint.Lib.N35_4FinEvo
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N27_4FinEarly

/-!
# Node 35.4, first half: the chordal paths of an ordered word

`ae_notMem_chordal`: a fixed point off the real line is missed.  `ae_volume_chordal`: the trace has
area zero (Fubini).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N35_4FinCho

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable

attribute [local instance] sphMetric sph_secondCountable

/-- The curves which miss a fixed point form a measurable set. -/
theorem measurableSet_miss (z : ℂ) : MeasurableSet {c : Curve | pt z ∉ c.trace} :=
  ((measurable_const.prodMk measurable_id) N27_4Fin.measurableSet_mem_trace :
    MeasurableSet {c : Curve | pt z ∈ c.trace}).compl

theorem measurableSet_finite : MeasurableSet {p : ℂ × Curve | p.1 ∈ p.2.finiteTrace} :=
  ((measurable_pt.comp measurable_fst).prodMk measurable_snd) N27_4Fin.measurableSet_mem_trace

/-- **Fubini.** If almost every point is missed almost surely, the trace has area zero. -/
theorem ae_volume_of_miss {μ : Measure Curve} [SFinite μ]
    (h : ∀ᵐ z : ℂ, ∀ᵐ c ∂μ, pt z ∉ c.trace) : ∀ᵐ c ∂μ, volume c.finiteTrace = 0 := by
  have h0 : ((volume : Measure ℂ).prod μ) {p : ℂ × Curve | p.1 ∈ p.2.finiteTrace} = 0 := by
    rw [Measure.measure_prod_null measurableSet_finite]
    filter_upwards [h] with z hz
    have : {c : Curve | ¬ pt z ∉ c.trace} = Prod.mk z ⁻¹' {p : ℂ × Curve | p.1 ∈ p.2.finiteTrace} := by
      ext c; exact not_not
    rw [← this]
    exact hz
  exact Measure.measure_ae_null_of_prod_null (μ := μ) (ν := (volume : Measure ℂ))
    (s := {p : Curve × ℂ | p.2 ∈ p.1.finiteTrace}) (by
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap (by
        exact measurable_swap measurableSet_finite)]
      exact h0)

/-- The finite points of the path of a generated stage are trace points. -/
theorem finiteTrace_subset {a : Stage} (h : a.generated) :
    a.path.finiteTrace ⊆ a.η '' {s : ℝ≥0 | (s : ℝ≥0∞) ≤ a.life} := by
  intro z hz
  have hg := good_of_generated h
  change pt z ∈ a.path.trace at hz
  rw [path_eq_raw hg, N4_7Dim.trace_ofRaw] at hz
  obtain ⟨u, hu⟩ := hz
  rw [raw_apply, ite_eq_left hg] at hu
  unfold Stage.fromTime at hu
  split_ifs at hu with h1
  · have e : a.η ((u : ℝ) / (1 - u)).toNNReal = z := OnePoint.coe_injective hu
    rw [← e]
    exact N4_7Dim.mem_image_of_generated h _
  · unfold Stage.endPoint at hu
    split_ifs at hu with h2
    · exact absurd hu (OnePoint.infty_ne_coe z)
    · have e : a.η a.life.toNNReal = z := OnePoint.coe_injective hu
      rw [← e]
      exact N4_7Dim.mem_image_of_generated h _

/-- The path of a run of a stage law misses a fixed point off the real line. -/
theorem ae_notMem_runs {k : ℝ} (hk : 0 < k) (hk8 : k < 8) {w : Word} {e : Experiment}
    {X : e.space → Stage} (hR : Runs k w e.law X) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂e.law, pt z ∉ (X ω).path.trace := by
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  have := hEv.1
  rcases lt_or_gt_of_ne hz with h0 | h0
  · filter_upwards [hae] with ω hfg hmem
    obtain ⟨s, hs1, hs⟩ := finiteTrace_subset hfg.2 hmem
    have := hfg.2.2.1 s hs1
    rw [hs] at this
    exact absurd this (not_le.2 h0)
  · have hD := N35_4FinEvo.ae_notMem hk hk8 hEv.2 (z := z) h0 (γ := fun ω => (X ω).η)
      (by filter_upwards [hae] with ω hfg using hfg.2.1)
    filter_upwards [hD, hae] with ω hd hfg hmem
    obtain ⟨s, hs1, hs⟩ := finiteTrace_subset hfg.2 hmem
    exact hd s hs1 hs

/-- **The path of an ordered word misses a fixed point off the real line.** -/
theorem ae_notMem_chordal {k : ℝ} (hk : 0 < k) (hk8 : k < 8) {w : Word} (hw : w.ordered) {z : ℂ}
    (hz : z.im ≠ 0) : ∀ᵐ c ∂chordal k w, pt z ∉ c.trace := by
  have hSL : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hk hw)
  obtain ⟨e, X, hR, hXa, hlaw⟩ := hSL
  show ∀ᵐ c ∂(stageLaw k w).map Stage.path, _
  rw [ae_map_iff (aemeasurable_path hk hw) (measurableSet_miss z)]
  have h1 : ∀ᵐ a ∂stageLaw k w, a ∈ good ∧ pt z ∉ (Curve.ofRaw (raw a)).trace := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ good ∧ pt z ∉ (Curve.ofRaw (raw a)).trace) hXa
      (measurableSet_good.inter (measurable_path' (measurableSet_miss z)))]
    filter_upwards [ae_notMem_runs hk hk8 hR hz, hR.2.2] with ω hd hfg
    have hg := good_of_generated hfg.2
    exact ⟨hg, by rw [← path_eq_raw hg]; exact hd⟩
  filter_upwards [h1] with a ha
  rw [path_eq_raw ha.1]
  exact ha.2

theorem ae_im_ne_zero : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  have h : volume (Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {(0 : ℝ)})) = 0 := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) h
  exact ⟨mem_univ _, not_not.1 hz⟩

/-- **The path of an ordered word has area zero.** -/
theorem ae_volume_chordal {k : ℝ} (hk : 0 < k) (hk8 : k < 8) {w : Word} (hw : w.ordered) :
    ∀ᵐ c ∂chordal k w, volume c.finiteTrace = 0 := by
  have := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_stageLaw hk hw
  have : SFinite (chordal k w) := by unfold chordal; infer_instance
  refine ae_volume_of_miss ?_
  filter_upwards [ae_im_ne_zero] with z hz using ae_notMem_chordal hk hk8 hw hz

end IGBlueprint.Lib.N35_4FinCho

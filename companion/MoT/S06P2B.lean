import MoT.S06O3A
import MoT.S03A1AH

/-!
# P2, part B: the area of a translated field, as seen from a moved cut
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 QuantumZipper

/-! ## Translation -/

theorem ball_shift (z : ℂ) (x r : ℝ) :
    Metric.closedBall (z + x) r ⊆ points quantumStrip ↔ Metric.closedBall z r ⊆ points quantumStrip := by
  constructor <;> intro h w hw
  · have h1 : w + x ∈ points quantumStrip := h (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
    have := (S06O3.mem_shift (z := w + x) x).2 h1
    simpa using this
  · exact (S06O3.mem_shift x).1 (h (by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
      rwa [sub_sub, add_comm (x : ℂ) z]))

theorem areaDens_slide (γ : ℝ) (h : Fld quantumStrip) (x s : ℝ) (z : ℂ) : areaDens γ (slide x h) s z = areaDens γ h s (z + x) := by
  unfold areaDens
  by_cases hz : Metric.closedBall z (Real.exp (-s)) ⊆ points quantumStrip
  · have hz' := (ball_shift z x _).2 hz
    rw [ite_eq_left hz, ite_eq_left hz', S06O3.slide_apply]
    congr 4
    refine S06O2.test_ext fun w => ?_
    rw [S06O3.shiftTest_apply]
    have h1 := S03A1A.mt_coe S03A1A.isMoll_bulkBump (U := quantumStrip) (s := s) (x := z) hz (w - x)
    have h2 := S03A1A.mt_coe S03A1A.isMoll_bulkBump (U := quantumStrip) (s := s) (x := z + x) hz' w
    refine h1.trans (Eq.trans ?_ h2.symm)
    unfold atScale; rw [sub_sub, add_comm (x : ℂ) z]
  · rw [ite_eq_right hz, ite_eq_right fun h' => hz ((ball_shift z x _).1 h')]

theorem areaApp_slide (γ : ℝ) (h : Fld quantumStrip) (x : ℝ) (n : ℕ) :
    areaApp γ (slide x h) n = (areaApp γ h n).map fun z : ℂ => z - (x : ℂ) := by
  have hm : Measurable fun z : ℂ => z - x := measurable_id.sub_const _
  have hU : MeasurableSet (points quantumStrip) := quantumStrip.isOpen.measurableSet
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hm hB]
  unfold areaApp
  rw [withDensity_apply _ hB, withDensity_apply _ (hm hB), Measure.restrict_restrict hB, Measure.restrict_restrict (hm hB),
    ← lintegral_indicator (hB.inter hU), ← lintegral_indicator ((hm hB).inter hU)]
  refine Eq.trans ?_ (lintegral_add_right_eq_self _ (x : ℂ))
  refine lintegral_congr fun z => ?_
  have e : (z + x ∈ (fun z : ℂ => z - x) ⁻¹' B ∩ points quantumStrip) ↔ z ∈ B ∩ points quantumStrip := by
    have := S06O3.mem_shift (z := z + x) x
    rw [add_sub_cancel_right] at this
    simp [this]
  simp only [indicator_apply, e, areaDens_slide]

theorem isVague_slide {γ : ℝ} {h : Fld quantumStrip} {μ : Measure ℂ} (x : ℝ)
    (H : IsVagueLimitOn (points quantumStrip) (areaSeq γ h) μ) :
    IsVagueLimitOn (points quantumStrip) (areaSeq γ (slide x h)) (μ.map fun z : ℂ => z - (x : ℂ)) := by
  have hm : Measurable fun z : ℂ => z - x := measurable_id.sub_const _
  have hc : Continuous fun z : ℂ => z - x := continuous_id.sub continuous_const
  have hU : MeasurableSet (points quantumStrip) := quantumStrip.isOpen.measurableSet
  let e : ℂ ≃ₜ ℂ := Homeomorph.subRight (x : ℂ)
  refine ⟨?_, fun K hK hKU => ?_, fun f hf hfc hfs => ?_⟩
  · rw [Measure.map_apply hm hU.compl]
    exact measure_mono_null (fun z hz h' => hz ((S06O3.mem_shift x).2 h')) H.1
  · rw [Measure.map_apply hm hK.measurableSet]
    exact H.2.1 _ (e.isCompact_preimage.2 hK) fun z hz => (S06O3.mem_shift x).1 (hKU hz)
  · have h1 : ∀ ν : Measure ℂ, ∫ z, f z ∂(ν.map fun z : ℂ => z - (x : ℂ)) = ∫ z, f (z - x) ∂ν := fun ν =>
      integral_map hm.aemeasurable hf.aestronglyMeasurable
    simp only [areaSeq, areaApp_slide, h1]
    refine H.2.2 (fun z => f (z - x)) (hf.comp hc) (hfc.comp_homeomorph e) fun z hz => ?_
    exact (S06O3.mem_shift x).1 (hfs (closure_minimal (t := (fun z : ℂ => z - x) ⁻¹' tsupport f)
      (fun w hw => subset_tsupport _ hw) ((isClosed_tsupport _).preimage hc) hz))

theorem qArea_slide {γ : ℝ} {h : Fld quantumStrip} (x : ℝ) (H : IsVagueLimitOn (points quantumStrip) (areaSeq γ h) (qArea γ h)) :
    qArea γ (slide x h) = (qArea γ h).map fun z : ℂ => z - (x : ℂ) :=
  isVagueLimitOn_unique quantumStrip.isOpen (qArea_eq (isVague_slide x H)) (isVague_slide x H)

theorem qArea_slide_left {γ : ℝ} {h : Fld quantumStrip} (x : ℝ) (H : IsVagueLimitOn (points quantumStrip) (areaSeq γ h) (qArea γ h)) :
    qArea γ (slide x h) {z | z.re < 0} = qArea γ h {z | z.re < x} := by
  have hm : Measurable fun z : ℂ => z - (x : ℂ) := measurable_id.sub_const _
  rw [qArea_slide x H, Measure.map_apply hm (measurableSet_lt Complex.measurable_re measurable_const)]
  congr 1; ext z; simp

end MoT.S06P2

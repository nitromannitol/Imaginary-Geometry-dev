import IGBlueprint.Lib.N5_2FlowCompletion
import InteractingSLE.Spec.Restart.FCK2TermSource

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData N5_2

/-- The actual finite endpoint test for a ready flow line. If every real
point of its trace has admissible incident height relative to its own
root, the probe has infinite lifetime. -/
theorem ae_top_of_safe_real_trace {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k v : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    (hw : (b.word k v 0).ready) {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes v 0 P h η ζ) :
    ∀ᵐ ω ∂P,
      (∀ y : ℝ, realPt y ∈ (completedTrace (η ω) (ζ ω)).trace →
        (y ≤ v → leftLim b.value y < lam k) ∧ (v ≤ y → -lam k < rightLim b.value y)) →
      ζ ω = ⊤ := by
  filter_upwards [ae_flow_completion hk hw hF,ae_continuousOn hF,ae_transient hk.1 hw.1 hF,
    Restart.FCPlumb.ae_original_terminal_bad_incident hk.1 hb hF] with ω hC hco htr hend hsafe
  by_contra hn
  let T := (ζ ω).toNNReal
  have he : (T : ℝ≥0∞)=ζ ω := ENNReal.coe_toNNReal hn
  have hT : 0<T := ENNReal.toNNReal_pos hC.2.2.1.ne' hn
  obtain ⟨him,hbad⟩ := hend T hT he
  let y := (η ω T).re
  have hy : η ω T = (y:ℂ) := Complex.ext rfl (by simp [him])
  have hr : Regular (η ω) (ζ ω) := ⟨hco,htr⟩
  have hfinish : (completedTrace (η ω) (ζ ω)).finish=realPt y := by
    rw [completedTrace_eq]
    change (Curve.ofRaw (rawOf (ctFun (η ω) (ζ ω)))).finish=realPt y
    have hp (u : unitInterval) : rawOf (ctFun (η ω) (ζ ω)) u=ctFun (η ω) (ζ ω) u :=
      N1_2.ofFun_spec (continuousOn_ctFun hr) u
    rw [N4_3Rep.finish_ofRaw,hp]
    change ctFun (η ω) (ζ ω) 1=realPt y
    simp [ctFun,hn,←hy,T,realPt]
  have ht : realPt y ∈ (completedTrace (η ω) (ζ ω)).trace :=
    hfinish ▸ ⟨1,unitInterval.one_mem,rfl⟩
  have hs := hsafe y ht
  rcases hbad with hL|hR
  · exact not_le_of_gt (hs.1 hL.1) (by simpa using hL.2)
  · exact not_le_of_gt (hs.2 hR.1) (by simpa using hR.2)

end IGBlueprint.Lib.N62_4

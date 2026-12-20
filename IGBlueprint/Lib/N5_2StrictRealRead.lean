import IGBlueprint.Lib.N5_2WeightRead
import InteractingSLE.Spec.Restart.FCK2BdryVisit
import InteractingSLE.Spec.Supplement.SB2VrBad
import InteractingSLE.Spec.Supplement.SB2VrRad
import InteractingSLE.Spec.Supplement.RLCGJump

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData
open InteractingSLE.Theorem14.SB

/-- Every strictly available real visit away from the seed has an
admissible outward reading and avoids the original boundary jumps.
The finite positive terminal value has a bad outward reading. -/
theorem ae_real_reading {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {H₀ : Ω → HField}
    (hh : IsGFFWithBoundaryData P H₀ b.value b.changes) {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hη : IsFlowLine k b.value b.changes x θ P H₀ η ζ) :
    ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0,(t:ℝ≥0∞)<ζ ω → 0<t → ∀ y : ℝ, y≠x → η ω t=(y:ℂ) →
        y∉b.changes ∧ (y<x → -2<Sec4.cumWeightLeft k (leftLim b.value y+θ*QuantumZipper.chiC k)) ∧
        (x<y → -2<Sec4.cumWeightRight k (rightLim b.value y+θ*QuantumZipper.chiC k))) ∧
      (0<ζ ω → ζ ω≠⊤ → ∀ y : ℝ, η ω (ζ ω).toNNReal=(y:ℂ) →
        (y<x → Sec4.cumWeightLeft k (leftLim b.value y+θ*QuantumZipper.chiC k)≤ -2) ∧
        (x<y → Sec4.cumWeightRight k (rightLim b.value y+θ*QuantumZipper.chiC k)≤ -2)) := by
  have hL (y : ℝ) (hy : y<x) : Sec4.cumWeightLeft k (leftLim b.value y+θ*QuantumZipper.chiC k)=
      Vq.wL (flowLineXL b.value b.changes x) (flowLineRhoL k b.value b.changes x θ) (y-x) := by
    have h := Vr.cumWeightLeft_leftLim_flowLine hk.1 hb x θ (sub_neg.mpr hy)
    rwa [show y-x+x=y by ring] at h
  have hR (y : ℝ) (hy : x<y) : Sec4.cumWeightRight k (rightLim b.value y+θ*QuantumZipper.chiC k)=
      Vq.wR (flowLineXR b.value b.changes x) (flowLineRhoR k b.value b.changes x θ) (y-x) := by
    have h := Vr.cumWeightRight_rightLim_flowLine hk.1 hb x θ (sub_pos.mpr hy)
    rwa [show y-x+x=y by ring] at h
  filter_upwards [Restart.FCPlumb.ae_live_real_incident_bounds hk.1 hk.2 hb hh hη,Vr.ae_tip_bad_of_isFlowLine hη,
    RLC.jumpVisitStatement k hk.1 hk.2 b.value b.changes hb x θ P H₀ hh η ζ hη] with ω hbad htip hjump
  constructor
  · intro t ht htpos y hy he
    have h := hbad t ht y he
    exact ⟨fun hj=>hjump t htpos ht y hj hy he,
      fun hy=>(Restart.FCPlumb.cumWeightLeft_gt_iff hk.1).2 (h.1 hy.le),
      fun hy=>(Restart.FCPlumb.cumWeightRight_gt_iff hk.1).2 (h.2 hy.le)⟩
  · intro hz hz' y he
    have h := htip hz hz'
    rw [he,←Complex.ofReal_sub] at h
    have hh := h.2
    simp only [Complex.ofReal_re] at hh
    constructor
    · intro hy
      rcases hh with h|h
      · linarith [h.1]
      · rw [hL y hy]; exact h.2
    · intro hy
      rcases hh with h|h
      · rw [hR y hy]; exact h.2
      · linarith [h.1]

end IGBlueprint.Lib.N5_2

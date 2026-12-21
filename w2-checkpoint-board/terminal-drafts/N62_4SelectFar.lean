import IGBlueprint.Lib.N62_4FarStage
import IGBlueprint.Lib.N62_4ExteriorCollar
import IGBlueprint.Lib.N9_8D

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4

/-- Simultaneous late selection from two actual countable far-test
families. Both probes have the required exterior containment and share
the reference coordinate of their physical roots. -/
theorem select_common_far {k : ℝ} {E : Set (Word × (Curve × HField))}
    {w₁ w₂ : Word} {a₁ a₂ : Stage} {h₁ h₂ : HField} {xs ys : ℕ→ℝ}
    (hA : FarProbeFamily k E w₁ xs a₁ h₁) (hB : FarProbeFamily k E w₂ ys a₂ h₂)
    (hTop₁ : a₁.life=⊤) (hTop₂ : a₂.life=⊤) {s : Side}
    (hw₁ : w₁.total s∈Ioo (-2) (avoid k)) (hm₁ : -2<w₁.total s.opp)
    (hw₂ : w₂.total s∈Ioo (-2) (avoid k)) (hm₂ : -2<w₂.total s.opp)
    {r : ℝ} (hr : 0<r) {F G : SphereMap}
    (hF : ContinuousOn F (pt '' closure (halfDisk r)))
    (hG : ContinuousOn G (pt '' closure (halfDisk r)))
    (hF0 : F (pt 0)=pole) (hG0 : G (pt 0)=pole)
    (hFs : ∀ t∈Ioo 0 r,F (realPt (s.opp.sign*t))∈s.physicalRay)
    (hGs : ∀ t∈Ioo 0 r,G (realPt (s.opp.sign*t))∈s.physicalRay)
    (hd : Ioo 0 r⊆closure {t : ℝ | t∈Ioo 0 r ∧
      F (realPt (s.opp.sign*t))∈realPt '' range xs ∧
      G (realPt (s.opp.sign*t))∈realPt '' range ys})
    (j : ℕ) (M : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∃ t∈Ioo 0 (min r δ),∃ i l : ℕ,
      F (realPt (s.opp.sign*t))=realPt (xs i) ∧
      G (realPt (s.opp.sign*t))=realPt (ys l) ∧
      xs i∈s.ray ∧ ys l∈s.ray ∧ M < |xs i| ∧ M < |ys l| ∧
      FarProbeTest k E j w₁ (xs i) (Curve.ofRaw (PathMeasurable.raw a₁)) h₁ ∧
      FarProbeTest k E j w₂ (ys l) (Curve.ofRaw (PathMeasurable.raw a₂)) h₂ := by
  obtain ⟨L,hL⟩ := hA s j
  obtain ⟨R,hR⟩ := hB s j
  let C := max M (max (L:ℝ) R)
  obtain ⟨t,ht,i,l,hFi,hGl,hxi,hyl⟩ := common_late_probe hr hF hG hF0 hG0 s.opp xs ys hd C hδ
  have htr : t∈Ioo 0 r := ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  have hi := hFs t htr
  have hl := hGs t htr
  rw [hFi] at hi
  rw [hGl] at hl
  have hi' : xs i∈s.ray := N9_8.mem_physicalRay.mp hi
  have hl' : ys l∈s.ray := N9_8.mem_physicalRay.mp hl
  have hCM : M≤C := le_max_left _ _
  have hCL : (L:ℝ)≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hCR : (R:ℝ)≤C := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨t,ht,i,l,hFi,hGl,hi',hl',hCM.trans_lt hxi,hCM.trans_lt hyl,
    hL i ⟨hTop₁,hw₁,hm₁,hi',hCL.trans_lt hxi⟩,
    hR l ⟨hTop₂,hw₂,hm₂,hl',hCR.trans_lt hyl⟩⟩

end IGBlueprint.Lib.N62_4

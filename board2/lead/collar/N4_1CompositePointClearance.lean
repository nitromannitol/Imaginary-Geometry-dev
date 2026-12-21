import IGBlueprint.Lib.N4_1PassiveChart
import IGBlueprint.Lib.N4_1CanonicalReflection
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! A protected original-coordinate open neighborhood gives an actual
ball of clearance at every mapped real point. In particular all
protected force reads are real, even if forces have collided. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem mobC_clear_ball {a t : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ} {O E : Set ℂ}
    (hO : IsOpen O) (hd : ∀ z ∈ O, mobC a w vk t z ∉ E)
    {z : ℂ} (hz : z ∈ O) (hn : z ≠ (vk t.toNNReal : ℂ)) :
    ∃ δ > 0, Disjoint (ball (mobC a w vk t z) δ) E := by
  let U := O ∩ {(vk t.toNNReal : ℂ)}ᶜ
  have hu : IsOpen U := hO.inter isOpen_compl_singleton
  have hdiff : DifferentiableOn ℂ (mobC a w vk t) U := fun q hq =>
    (mobC_hasDerivAt (show q ≠ (vk t.toNNReal : ℂ) from hq.2)).differentiableAt.differentiableWithinAt
  have hU := QuantumZipper.CA.isOpen_image_of_injOn' hu hdiff ((mobC_injOn ha w vk t).mono inter_subset_right)
  have hz' : mobC a w vk t z ∈ mobC a w vk t '' U := ⟨z,⟨hz,hn⟩,rfl⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.1 hU _ hz'
  refine ⟨δ,hδ,Set.disjoint_left.2 ?_⟩
  intro q hq hE
  obtain ⟨v,hv,rfl⟩ := hb hq
  exact hd v hv.1 hE

theorem composite_real_point {a t : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ} {O E : Set ℂ}
    (hE : IsHPHull E) (hO : IsOpen O) (hd : ∀ z ∈ O, mobC a w vk t z ∉ E)
    {x : ℝ} (hx : (x : ℂ) ∈ O) (hn : x ≠ vk t.toNNReal) :
    (reflectMapOut (mapOut E) (mobC a w vk t (x : ℂ))).im = 0 := by
  obtain ⟨δ,hδ,hd'⟩ := mobC_clear_ball ha hO hd hx (show (x : ℂ) ≠ (vk t.toNNReal : ℂ) from fun he => hn (ofReal_injective he))
  rw [mobC_ofReal] at hd' ⊢
  exact (reflectMapOut_protected hE (ConformalImage.isMapOut_mapOut hE) hδ hd').2.2.2.2 _
    (mem_ball_self (by positivity)) (ofReal_im _)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.mobC_clear_ball
#print axioms IGBlueprint.Lib.N4_1.composite_real_point

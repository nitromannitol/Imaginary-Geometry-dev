import IGBlueprint.Lib.N4_1CompositePointClearance
import IGBlueprint.Lib.N4_1CompositeDerivatives
import IGBlueprint.Lib.N4_1ReflectionOrientation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The full passive composite is positively oriented along every
protected real interval, so the image force groups preserve their
bank, order and coincidences. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem composite_real_deriv_pos {a t : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ} {O E : Set ℂ}
    (hE : IsHPHull E) (hO : IsOpen O) (hd : ∀ z ∈ O, mobC a w vk t z ∉ E)
    {x : ℝ} (hx : (x : ℂ) ∈ O) (hn : x ≠ vk t.toNNReal) :
    let F := reflectMapOut (mapOut E) ∘ mobC a w vk t
    0 < (deriv F (x : ℂ)).re ∧ deriv F (x : ℂ) = ((deriv F (x : ℂ)).re : ℂ) := by
  intro F
  have hne : (x : ℂ) ≠ (vk t.toNNReal : ℂ) := fun e => hn (ofReal_injective e)
  obtain ⟨δ,hδ,hdisj⟩ := mobC_clear_ball ha hO hd hx hne
  rw [mobC_ofReal] at hdisj
  let y := mob a w vk t x
  let R := reflectMapOut (mapOut E)
  have hR := reflectMapOut_protected hE (ConformalImage.isMapOut_mapOut hE) hδ hdisj
  have hpos := reflectMapOut_deriv_pos hE (ConformalImage.isMapOut_mapOut hE) hδ hdisj
  have hm : mobC a w vk t (x : ℂ) ∈ ball (y : ℂ) (δ/2) := by rw [mobC_ofReal]; exact mem_ball_self (by positivity)
  have hder := (composite_spatial_derivatives hne isOpen_ball hR.1 hm).1
  change deriv F (x : ℂ) = deriv R (mobC a w vk t (x : ℂ)) *
    ((alpha a w vk t : ℂ)/((vk t.toNNReal : ℂ)-(x : ℂ))^2) at hder
  rw [mobC_ofReal,show deriv R (y : ℂ) = ((deriv R (y : ℂ)).re : ℂ) from hpos.2,
    ← ofReal_sub,← ofReal_pow,← ofReal_div,← ofReal_mul] at hder
  rw [hder,ofReal_re]
  exact ⟨mul_pos hpos.1 (div_pos (alpha_pos ha _ _ _) (sq_pos_of_ne_zero (sub_ne_zero.2 hn.symm))),rfl⟩

theorem composite_real_strictMonoOn {a t : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ} {O E : Set ℂ}
    (hE : IsHPHull E) (hO : IsOpen O) (hd : ∀ z ∈ O, mobC a w vk t z ∉ E)
    {l r : ℝ} (hI : ∀ x ∈ Icc l r, (x : ℂ) ∈ O) (hpole : ∀ x ∈ Icc l r, x ≠ vk t.toNNReal)
    (hF : DifferentiableOn ℂ (reflectMapOut (mapOut E) ∘ mobC a w vk t) O) :
    StrictMonoOn (fun x : ℝ => ((reflectMapOut (mapOut E) ∘ mobC a w vk t) (x : ℂ)).re) (Icc l r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc l r)
  · exact continuous_re.comp_continuousOn (hF.continuousOn.comp continuous_ofReal.continuousOn hI)
  · intro x hx
    rw [interior_Icc] at hx
    have hdom := hI x (Ioo_subset_Icc_self hx)
    have hder := (hF.differentiableAt (hO.mem_nhds hdom)).hasDerivAt.real_of_complex
    rw [hder.deriv]
    exact (composite_real_deriv_pos ha hE hO hd hdom (hpole x (Ioo_subset_Icc_self hx))).1

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.composite_real_deriv_pos
#print axioms IGBlueprint.Lib.N4_1.composite_real_strictMonoOn

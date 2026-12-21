import IGBlueprint.Lib.N4_1ReflectionOrientation
import IGBlueprint.Lib.N4_1CompositeClock

/-! At a surviving driver the complete actual chart maps the driver
exactly, has a positive real derivative, and its derivative-squared
is the original-to-common capacity rate. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem reflected_driver_value {R : ℂ → ℂ} {x y : ℝ}
    (hlim : Tendsto R (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ))) : reflectMapOut R (x : ℂ) = (y : ℂ) := by
  have : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (closure_mono inter_subset_right (subset_closure_ball_inter_H (x : ℂ) 1 ⟨mem_ball_self one_pos,by simp [Hbar]⟩))
  rw [reflectMapOut_of_eq _ (ofReal_im x)]
  exact hlim.limUnder_eq

theorem composite_driver_derivative {a t T : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ}
    (hsep : IsSep w vk T) (ht : t ∈ Icc 0 T) {E : Set ℂ} (hE : IsHPHull E) {R : ℂ → ℂ} (hR : IsMapOut E R)
    {x y ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) E)
    (hx : mobC a w vk t (w t.toNNReal : ℂ) = (x : ℂ))
    (hlim : Tendsto R (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ))) :
    let F := reflectMapOut R ∘ mobC a w vk t
    F (w t.toNNReal : ℂ) = (y : ℂ) ∧
      0 < (deriv F (w t.toNNReal)).re ∧
      deriv F (w t.toNNReal) = ((deriv F (w t.toNNReal)).re : ℂ) := by
  intro F
  have hgap := hsep.pos t ht
  have hM := mobC_hasDerivAt_driver (a := a) hgap
  have hR' := (reflectMapOut_protected hE hR hρ hd).1.differentiableAt (ball_mem_nhds _ (by positivity : 0 < ρ/2))
  have hpos := reflectMapOut_deriv_pos hE hR hρ hd
  have hRd : HasDerivAt (reflectMapOut R) (deriv (reflectMapOut R) (x : ℂ)) (mobC a w vk t (w t.toNNReal : ℂ)) := by
    rw [hx]
    exact hR'.hasDerivAt
  have h := hRd.comp _ hM
  have he : deriv F (w t.toNNReal) = (((deriv (reflectMapOut R) (x : ℂ)).re * (alpha a w vk t / gap w vk t ^ 2) : ℝ) : ℂ) := by
    change deriv (reflectMapOut R ∘ mobC a w vk t) (w t.toNNReal) = _
    rw [h.deriv,hpos.2,ofReal_mul,ofReal_re]
  refine ⟨?_,?_,?_⟩
  · change reflectMapOut R (mobC a w vk t (w t.toNNReal : ℂ)) = _
    rw [hx]
    exact reflected_driver_value hlim
  · rw [he,ofReal_re]
    exact mul_pos hpos.1 (div_pos (alpha_pos ha _ _ _) (pow_pos hgap 2))
  · rw [he,ofReal_re]

theorem composite_driver_clock {a t T : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ}
    (hsep : IsSep w vk T) (ht : t ∈ Ioo 0 T) {E : Set ℂ} (hE : IsHPHull E) {R : ℂ → ℂ} (hR : IsMapOut E R)
    {x ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) E)
    (hx : mobC a w vk t (w t.toNNReal : ℂ) = (x : ℂ))
    {s : ℝ → ℝ} (hclock : HasDerivAt s ((deriv (reflectMapOut R) (x : ℂ)).re ^ 2) (clk (rate a w vk) t)) :
    HasDerivAt (s ∘ clk (rate a w vk)) ((deriv (reflectMapOut R ∘ mobC a w vk t) (w t.toNNReal)).re ^ 2) t := by
  have hpos := reflectMapOut_deriv_pos hE hR hρ hd
  have hRd := (reflectMapOut_protected hE hR hρ hd).1.differentiableAt (ball_mem_nhds _ (by positivity : 0 < ρ/2))
  have h : HasDerivAt (reflectMapOut R) ((deriv (reflectMapOut R) (x : ℂ)).re : ℂ) (mobC a w vk t (w t.toNNReal : ℂ)) := by
    rw [hx]
    exact hRd.hasDerivAt.congr_deriv hpos.2
  exact (composite_target_clock_rate ha hsep ht hpos.1 h hclock).2.2

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reflected_driver_value
#print axioms IGBlueprint.Lib.N4_1.composite_driver_derivative
#print axioms IGBlueprint.Lib.N4_1.composite_driver_clock

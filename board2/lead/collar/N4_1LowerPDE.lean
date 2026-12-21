import IGBlueprint.Lib.N4_1ActualChartPDE
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Reflection transports the upper Loewner time identity to the
lower half of the actual analytic chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N4_1

theorem lower_pde_of_reflection {J : Set ℝ} (hJ : IsOpen J) {O : Set ℂ} (hO : IsOpen O)
    (hconjO : ∀ z ∈ O, conj z ∈ O) {f : ℝ → ℂ → ℂ} {w : ℝ → ℝ}
    (hhol : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hsym : ∀ t ∈ J, ∀ z ∈ O, z.im ≠ 0 → f t (conj z) = conj (f t z))
    {t : ℝ} (ht : t ∈ J) {y : ℝ} (hm : f t (w t) = (y : ℂ))
    (hreal : (deriv (f t) (w t)).im = 0)
    (hupper : ∀ z ∈ O, 0 < z.im → HasDerivAt (fun r => f r z)
      (2 * deriv (f t) (w t) ^ 2 / (f t z - f t (w t)) - 2 * deriv (f t) z / (z-w t)) t)
    {z : ℂ} (hz : z ∈ O) (hneg : z.im < 0) :
    HasDerivAt (fun r => f r z)
      (2 * deriv (f t) (w t) ^ 2 / (f t z - f t (w t)) - 2 * deriv (f t) z / (z-w t)) t := by
  have hzup : 0 < (conj z).im := by simp; linarith
  have hcz := hconjO z hz
  have hdu := ((hhol t ht).differentiableAt (hO.mem_nhds hcz)).hasDerivAt.conj_conj
  rw [conj_conj] at hdu
  have he : (conj ∘ f t ∘ conj) =ᶠ[𝓝 z] f t := by
    filter_upwards [hO.mem_nhds hz,(continuous_im.tendsto z).eventually (gt_mem_nhds hneg)] with q hq hqn
    change conj (f t (conj q)) = f t q
    rw [hsym t ht q hq hqn.ne,conj_conj]
  have hder := (hdu.congr_of_eventuallyEq he.symm).deriv
  have h := (hupper (conj z) hcz hzup).star
  have htEq : (fun r => conj (f r (conj z))) =ᶠ[𝓝 t] (fun r => f r z) := by
    filter_upwards [hJ.mem_nhds ht] with r hr
    rw [hsym r hr z hz hneg.ne,conj_conj]
  have h' := h.congr_of_eventuallyEq htEq.symm
  refine h'.congr_deriv ?_
  change conj (2 * deriv (f t) (w t) ^ 2 / (f t (conj z) - f t (w t)) - 2 * deriv (f t) (conj z) / (conj z-w t)) = _
  have hreal' : conj (deriv (f t) (w t)) = deriv (f t) (w t) := conj_eq_iff_im.2 hreal
  simp only [map_sub,map_div₀,map_mul,map_pow,map_ofNat,hsym t ht z hz hneg.ne,conj_conj,conj_ofReal,hreal',hm,hder]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.lower_pde_of_reflection

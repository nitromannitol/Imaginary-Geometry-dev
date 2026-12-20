import IGBlueprint.Lib.N21_3CircleInnovation

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 N21_2 N20_0

theorem futureNoiseRead_continuous {r : ℝ} [Fact (0<r)] {s t : ℝ} (hst : s≤t)
    (B : ℝ→ℝ) (hB : Continuous B) (u : ℝ) :
    futureNoiseRead hst (fun v : Icc s t=>((B v-B s:ℝ):AddCircle r)) u=
      B (max s (min t u))-B s := by
  let V (v : ℝ) := (2*π/r)*(B (max s (min t v))-B s)
  have hV : Continuous V := continuous_const.mul ((hB.comp
    (continuous_const.max (continuous_const.min continuous_id))).sub continuous_const)
  have hF : (fun v=>fourier (T:=r) 1 ((B (clippedTime hst v)-B s:ℝ):AddCircle r))=fun v=>cis (V v) := by
    funext v
    rw [fourier_coe_apply]
    unfold cis V clippedTime
    congr 1
    push_cast
    ring
  unfold futureNoiseRead
  rw [hF,liftInc_eq hV s (sub_nonneg.2 (le_max_left _ _)),
    show s+(max s (min t u)-s)=max s (min t u) by ring]
  have hU : max s (min t u) ≤ t := max_le hst (min_le_left _ _)
  have hS : s ≤ max s (min t u) := le_max_left _ _
  simp only [V,min_eq_right hst,max_self,min_eq_right hU,max_eq_right hS,sub_self,mul_zero,sub_zero]
  field_simp [Real.pi_ne_zero,(Fact.out : 0<r).ne']

end IGBlueprint.Lib.N22_1

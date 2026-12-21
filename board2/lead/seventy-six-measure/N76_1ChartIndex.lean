import IGBlueprint.Lib.N76_1CircleIndex
import IGBlueprint.Lib.N76_1ChartGeometry

/-! Restrict an actual holomorphic chart to a source circle, retaining
the uniform source angle. Compact geometric estimates ensure inclusion
in the analytic metric classes and continuity under center/radius changes. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N76_1ChartIndex

open N76_1CircleIndex

instance compact_unitCircle : CompactSpace UnitCircle := isCompact_iff_compactSpace.1 (isCompact_sphere (0:ℂ) 1)

/-- The chart's actual image-circle index, with source-angle parameter. -/
def chartCurve {V : Window} {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V))
    {z : ℂ} {r : ℝ} (hr : 0≤r) (hB : closedBall z r⊆points V) : BoundedContinuousFunction UnitCircle ℂ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun u=>F (z+r • u.val),by
    apply continuousOn_univ.mp
    apply hF.continuousOn.comp (by fun_prop : ContinuousOn (fun u : UnitCircle=>z+r • u.val) univ)
    intro u _
    apply hB
    have hu : ‖u.val‖=1 := by simpa [mem_sphere,dist_zero_right] using u.property
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu,mul_one]⟩

theorem chartCurve_apply {V : Window} {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V))
    {z : ℂ} {r : ℝ} (hr : 0≤r) (hB : closedBall z r⊆points V) (u : UnitCircle) :
    chartCurve hF hr hB u=F (z+r • u.val) := rfl

/-- A common compact source buffer gives a common modulus for the
supremum distance of actual image circles. -/
theorem chartCurve_modulus {V : Window} {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V))
    {K : Set ℂ} (hK : IsCompact K) (hKV : K⊆points V) :
    ∀ ε : ℝ,0<ε→∃ δ : ℝ,0<δ ∧
      ∀ (z z' : ℂ) (r r' : ℝ) (hr : 0≤r) (hr' : 0≤r')
        (hB : closedBall z r⊆K) (hB' : closedBall z' r'⊆K),
      ‖z-z'‖+|r-r'|<δ→dist (chartCurve hF hr (hB.trans hKV)) (chartCurve hF hr' (hB'.trans hKV))<ε := by
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hF.continuousOn.mono hKV)) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun z z' r r' hr hr' hB hB' hclose=>?_⟩
  apply lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun u=>?_) (half_lt_self hε)
  have hu1 : ‖u.val‖=1 := by simpa [mem_sphere,dist_zero_right] using u.property
  have hz : z+r • u.val∈K := hB (by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu1,mul_one])
  have hz' : z'+r' • u.val∈K := hB' (by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr',hu1,mul_one])
  change dist (F (z+r • u.val)) (F (z'+r' • u.val))≤ε/2
  apply (hu _ hz _ hz' ?_).le
  rw [dist_eq_norm,show z+r • u.val-(z'+r' • u.val)=(z-z')+(r-r') • u.val by rw [sub_smul];abel]
  exact (norm_add_le _ _).trans_lt (by rw [norm_smul,Real.norm_eq_abs,hu1,mul_one];exact hclose)

/-- The holomorphic extension, buffer and lower secant estimate on a
source disk yield membership in the corresponding actual analytic
class. Every width in the admitted interval uses this same curve. -/
theorem chartCurve_good {U V : Window} {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V))
    {z : ℂ} {r R B a m s : ℝ} {n : ℕ} (hr : 0<r) (hR : 1≤R)
    (hB : closedBall z (r*R)⊆points V)
    (hb : ∀ w∈closedBall z (r*R),‖F w‖≤B)
    (hbuffer : ∀ w∈closedBall z r,F w∈buffer U B a)
    (hLow : ∀ w∈closedBall z r,∀ w'∈closedBall z r,m*(1/2:ℝ)^n/r*‖w-w'‖≤‖F w-F w'‖)
    (hs : 0 < s) (hsa : s≤a) :
    (chartCurve hF hr.le ((closedBall_subset_closedBall (le_mul_of_one_le_right hr.le hR)).trans hB),s)∈good U R B a m n := by
  have hu (u : UnitCircle) : z+r • u.val∈closedBall z r := by
    have h : ‖u.val‖=1 := by simpa [mem_sphere,dist_zero_right] using u.property
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,h,mul_one]
  refine ⟨⟨hs,hsa⟩,fun u=>hbuffer _ (hu u),fun u v=>?_,fun w=>F (z+r • w),?_,?_,fun _=>rfl⟩
  · have h := hLow _ (hu u) _ (hu v)
    change m*(1/2:ℝ)^n*‖u.val-v.val‖≤‖F (z+r • u.val)-F (z+r • v.val)‖
    rw [show z+r • u.val-(z+r • v.val)=r • (u.val-v.val) by rw [smul_sub];abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos hr] at h
    convert h using 1
    field_simp [hr.ne']
  · apply hF.comp (by fun_prop : DifferentiableOn ℂ (fun w : ℂ=>z+r • w) (closedBall 0 R))
    intro w hw
    apply hB
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_zero_right] using hw) hr.le
  · intro w hw
    apply hb
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_zero_right] using hw) hr.le

end IGBlueprint.Lib.N76_1ChartIndex

#print axioms IGBlueprint.Lib.N76_1ChartIndex.compact_unitCircle
#print axioms IGBlueprint.Lib.N76_1ChartIndex.chartCurve
#print axioms IGBlueprint.Lib.N76_1ChartIndex.chartCurve_apply
#print axioms IGBlueprint.Lib.N76_1ChartIndex.chartCurve_modulus
#print axioms IGBlueprint.Lib.N76_1ChartIndex.chartCurve_good

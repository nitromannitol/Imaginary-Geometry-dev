import IGBlueprint.Lib.N4_1PassiveChart
import InteractingSLE.Foundations.Loewner.ConformalImageSmallHull
import Mathlib.Topology.MetricSpace.Thickening

/-! The full moving chart commutes with reflection off the real axis,
and the thickened real collar is reflection invariant. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate NNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem mobC_conj (a : ℝ) (w vk : ℝ≥0 → ℝ) (t : ℝ) (z : ℂ) :
    mobC a w vk t (conj z) = conj (mobC a w vk t z) := by
  simp [mobC,map_add,map_div₀,map_sub]

theorem reflectMapOut_conj_off {R : ℂ → ℂ} {z : ℂ} (hz : z.im ≠ 0) :
    reflectMapOut R (conj z) = conj (reflectMapOut R z) := by
  rcases lt_or_gt_of_ne hz with hn|hp
  · have hc : 0 < (conj z).im := by simp; linarith
    rw [reflectMapOut_of_pos R hc,reflectMapOut_of_neg R hn,conj_conj]
  · have hc : (conj z).im < 0 := by simp; linarith
    rw [reflectMapOut_of_neg R hc,reflectMapOut_of_pos R hp,conj_conj]

theorem composite_chart_conj_off {a : ℝ} (ha : 0 < a) (w vk : ℝ≥0 → ℝ) (t : ℝ) (R : ℂ → ℂ)
    {z : ℂ} (hz : z.im ≠ 0) :
    (reflectMapOut R ∘ mobC a w vk t) (conj z) = conj ((reflectMapOut R ∘ mobC a w vk t) z) := by
  change reflectMapOut R (mobC a w vk t (conj z)) = conj (reflectMapOut R (mobC a w vk t z))
  rw [mobC_conj]
  apply reflectMapOut_conj_off
  rcases lt_or_gt_of_ne hz with hn|hp
  · have hc : conj z ∈ H := by change 0 < (conj z).im; simp; linarith
    have h : 0 < (mobC a w vk t (conj z)).im := mobC_mem_H ha t hc
    rw [mobC_conj,conj_im] at h
    exact (neg_pos.1 h).ne
  · exact (show 0 < (mobC a w vk t z).im from mobC_mem_H ha t hp).ne'

theorem conj_mem_real_thickening {l r η : ℝ} {z : ℂ} (hz : z ∈ thickening η (Complex.ofReal '' Icc l r)) :
    conj z ∈ thickening η (Complex.ofReal '' Icc l r) := by
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := Metric.mem_thickening_iff.1 hz
  refine Metric.mem_thickening_iff.2 ⟨(x : ℂ),⟨x,hx,rfl⟩,?_⟩
  rw [← conj_ofReal x,dist_conj_conj]
  exact hd

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.mobC_conj
#print axioms IGBlueprint.Lib.N4_1.reflectMapOut_conj_off
#print axioms IGBlueprint.Lib.N4_1.composite_chart_conj_off
#print axioms IGBlueprint.Lib.N4_1.conj_mem_real_thickening

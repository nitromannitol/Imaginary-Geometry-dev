import IGBlueprint.Lib.N4_1ChartFlowIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The flow identity on a compact local time window follows by
translation of the original-capacity clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem chart_increment_of_pde {a b : ℝ} (hab : a ≤ b) {O : Set ℂ}
    {f : ℝ → ℂ → ℂ} {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b))
    (hm : ∀ t ∈ Icc a b, (w t : ℂ) ∈ O) (hi : ∀ t ∈ Icc a b, InjOn (f t) O)
    (hc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Icc a b ×ˢ O))
    (hdf : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc a b ×ˢ O))
    (hpde : ∀ t ∈ Ioo a b, ∀ z ∈ O, z.im ≠ 0 →
      HasDerivAt (fun s => f s z)
        (2 * deriv (f t) (w t) ^ 2 / (f t z - f t (w t)) - 2 * deriv (f t) z / (z-w t)) t) :
    ∀ t ∈ Icc a b, ∀ z ∈ O, z.im ≠ 0 → f t z = f a z + ∫ u in a..t,
      2 * deriv (f u) (w u) ^ 2 / (f u z - f u (w u)) - 2 * deriv (f u) z / (z-w u) := by
  let F := fun t => f (t+a)
  let W := fun t => w (t+a)
  have hm' : MapsTo (fun t : ℝ => t+a) (Icc 0 (b-a)) (Icc a b) := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ho' : MapsTo (fun t : ℝ => t+a) (Ioo 0 (b-a)) (Ioo a b) := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hpc : Continuous (fun p : ℝ × ℂ => (p.1+a,p.2)) := (continuous_fst.add continuous_const).prodMk continuous_snd
  have hpm : MapsTo (fun p : ℝ × ℂ => (p.1+a,p.2)) (Icc 0 (b-a) ×ˢ O) (Icc a b ×ˢ O) := fun p hp => ⟨hm' hp.1,hp.2⟩
  have h := chart_flow_of_pde (f := F) (w := W) (hw.comp (continuous_id.add continuous_const).continuousOn hm')
    (fun t ht => hm _ (hm' ht)) (fun t ht => hi _ (hm' ht))
    (hc.comp hpc.continuousOn hpm) (hdf.comp hpc.continuousOn hpm)
    (fun t ht z hz hzi => (hpde _ (ho' ht) z hz hzi).comp_add_const t a)
  intro t ht z hz hzi
  have hu : t-a ∈ Icc 0 (b-a) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have he := h (t-a) hu z hz hzi
  change f (t-a+a) z = f (0+a) z + ∫ u in (0 : ℝ)..t-a,
    2 * deriv (f (u+a)) (w (u+a)) ^ 2 / (f (u+a) z-f (u+a) (w (u+a))) -
      2 * deriv (f (u+a)) z/(z-w (u+a)) at he
  let g := fun u => 2 * deriv (f u) (w u) ^ 2 / (f u z - f u (w u)) - 2 * deriv (f u) z / (z-w u)
  change f (t-a+a) z = f (0+a) z + ∫ u in (0 : ℝ)..t-a, g (u+a) at he
  rw [sub_add_cancel,zero_add,intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel] at he
  exact he

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chart_increment_of_pde

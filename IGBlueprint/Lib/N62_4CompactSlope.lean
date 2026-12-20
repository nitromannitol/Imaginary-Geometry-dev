import IGBlueprint.Lib.N5_3LiftDivide
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
noncomputable section
open Set Topology Metric
namespace IGBlueprint.Lib.N62_4
open N4_2

/-- The divided difference of a univalent holomorphic disk map is
uniformly separated from zero on every smaller closed disk. In
particular such a map preserves quantitative univalence of images in a
compact subdisk. -/
theorem exists_closed_disk_lower_slope {L : ℂ → ℂ}
    (hd : DifferentiableOn ℂ L (ball 0 1)) (hi : InjOn L (ball 0 1))
    {ρ : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ<1) :
    ∃ C>0,∀ z∈closedBall (0:ℂ) ρ,∀ w∈closedBall (0:ℂ) ρ,
      ‖w-z‖≤C*‖L w-L z‖ := by
  let K := closedBall (0:ℂ) ρ
  have hKB : K⊆ball (0:ℂ) 1 := closedBall_subset_ball hρ1
  let f (p : ℂ × ℂ) := ‖dd L p.2 p.1‖
  have hfd : ContinuousOn f (K×ˢK) :=
    (continuous_norm.comp_continuousOn
      ((continuousOn_dd isOpen_ball hd).comp continuous_swap.continuousOn (fun p hp=>⟨hKB hp.2,hKB hp.1⟩)))
  have hK : IsCompact (K×ˢK) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK0 : (0:ℂ)∈K := mem_closedBall_self hρ0
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn ⟨(0,0),hK0,hK0⟩ hfd
  have hn (q : ℂ × ℂ) (hq : q∈K×ˢK) : 0<f q := by
    apply norm_pos_iff.mpr
    unfold dd
    by_cases h : q.2=q.1
    · rw [if_pos h]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi (hKB hq.1)
    · rw [if_neg h]
      exact div_ne_zero (sub_ne_zero.mpr (fun he=>h (hi (hKB hq.2) (hKB hq.1) he))) (sub_ne_zero.mpr h)
  have hfp := hn p hp
  refine ⟨(f p)⁻¹,inv_pos.mpr hfp,?_⟩
  intro z hz w hw
  by_cases h : w=z
  · simp [h]
  have hle := hmin (show (z,w)∈K×ˢK from ⟨hz,hw⟩)
  change f p≤‖dd L w z‖ at hle
  rw [dd,if_neg h,norm_div] at hle
  have hnw : 0<‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hh := (le_div_iff₀ hnw).mp hle
  exact (le_inv_mul_iff₀ hfp).mpr (by simpa [mul_comm] using hh)

end IGBlueprint.Lib.N62_4

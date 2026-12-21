import IGBlueprint.PlaneGrowth
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The injective logarithmic lift gives a uniform positive separation
of repeated physical times on each compact time interval. -/

set_option autoImplicit false
noncomputable section
open Set Metric

namespace IGBlueprint.Lib.N28_1CollisionGap

theorem norm_sub_ge_of_exp_eq {z w : ℂ} (he : Complex.exp z=Complex.exp w)
    (hne : z≠w) : 2*Real.pi≤‖z-w‖ := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hn0 : n≠0 := by
    intro h
    apply hne
    simpa [h] using hn
  have hsub : z-w=(n:ℂ)*(2*Real.pi*Complex.I) := by rw [hn]; ring
  have habs : 1≤|(n:ℝ)| := by
    rcases lt_or_gt_of_ne hn0 with h|h
    · have h' : (n:ℝ)≤-1 := by exact_mod_cast (show n≤-1 by omega)
      rw [abs_of_nonpos (by linarith : (n:ℝ)≤0)]
      linarith
    · have h' : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
      rw [abs_of_nonneg (by linarith : 0≤(n:ℝ))]
      exact h'
  rw [hsub,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  norm_num
  exact le_mul_of_one_le_left Real.two_pi_pos.le habs

theorem exists_collision_gap {η l : ℝ→ℂ} {s T : ℝ}
    (hl : ContinuousOn l (Icc s T)) (hi : InjOn l (Icc s T))
    (he : ∀ t∈Icc s T,Complex.exp (l t)=η t) :
    ∃ δ>0,∀ u∈Icc s T,∀ t∈Icc s T,u<t→η u=η t→u+δ≤t := by
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hl) (2*Real.pi) Real.two_pi_pos
  refine ⟨δ,hδ,fun u hu t ht hut hEq=>?_⟩
  by_contra hbad
  have hd : dist u t<δ := by rw [Real.dist_eq,abs_of_neg (sub_neg.2 hut)]; linarith
  have hlt := hU u hu t ht hd
  have hne : l u≠l t := fun h=>hut.ne (hi hu ht h)
  have hge := norm_sub_ge_of_exp_eq ((he u hu).trans (hEq.trans (he t ht).symm)) hne
  exact (not_lt_of_ge hge) (by simpa [dist_eq_norm] using hlt)

end IGBlueprint.Lib.N28_1CollisionGap

#print axioms IGBlueprint.Lib.N28_1CollisionGap.norm_sub_ge_of_exp_eq
#print axioms IGBlueprint.Lib.N28_1CollisionGap.exists_collision_gap

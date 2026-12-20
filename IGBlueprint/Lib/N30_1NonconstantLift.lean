import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N30_1RayPrefix

/-! A simple logarithmic traversal has no stationary positive-length
interval after projection, even though it can return to the same point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N30_1NonconstantLift

open N30_1PrefixParts

/-- Projection of a continuous injective logarithmic lift cannot be
constant on a nondegenerate compact interval. -/
theorem not_constant_exp_of_lift {w : ℝ → ℂ} {s t : ℝ} (hst : s < t)
    (hwc : ContinuousOn w (Icc s t)) (hwi : InjOn w (Icc s t)) :
    ∃ u ∈ Icc s t, Complex.exp (w u) ≠ Complex.exp (w s) := by
  let f (u : unitInterval) := w (s+(t-s)*(u : ℝ))
  have hfmem (u : unitInterval) : s+(t-s)*(u : ℝ) ∈ Icc s t := by
    constructor <;> nlinarith [u.2.1,u.2.2]
  have hfc : Continuous f := continuousOn_univ.1
    (hwc.comp (by fun_prop : ContinuousOn (fun u : unitInterval => s+(t-s)*(u : ℝ)) univ)
      (fun u _ => hfmem u))
  have hfi : Function.Injective f := by
    intro u v he
    have h := hwi (hfmem u) (hfmem v) he
    exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel h))
  obtain ⟨m,q,hq0,hqmono,hqm,hqinj,-⟩ := N30_1ProjectionSplit.exists_finite_exp_cover hfc hfi
  have hq01 : q 0 < q m := by rw [hq0,hqm]; norm_num
  obtain ⟨j,hjm,hj,-⟩ := N30_1RecordedBlocks.exists_nontrivial_block_between hq01 hqmono
    (show q 0 ∈ Icc (q 0) (q m) from ⟨le_rfl,hq01.le⟩)
  have hne : Complex.exp (f (q j)) ≠ Complex.exp (f (q (j+1))) := fun he =>
    hj.ne (hqinj j hjm ⟨le_rfl,hj.le⟩ ⟨hj.le,le_rfl⟩ he)
  by_contra! h
  exact hne ((h _ (hfmem (q j))).trans (h _ (hfmem (q (j+1)))).symm)

/-- The actual raw compact prefix has no constant interval, including
at its initial seed, when the positive-time lift is simple. -/
theorem prefixRaw_no_constant {η w : ℝ → ℂ} {z : ℂ} {T : ℝ}
    (hη : ContinuousOn η (Iic T)) (hlim : Tendsto η atBot (𝓝 z))
    (hwc : ContinuousOn w (Iic T)) (hwi : InjOn w (Iic T))
    (hlog : ∀ t ≤ T, η t = Complex.exp (w t)+z) :
    let p := prefixRaw η z T hη hlim
    ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, p x ≠ p a := by
  dsimp
  intro a b hab
  have hb : 0 < (b : ℝ) := lt_of_le_of_lt a.2.1 hab
  by_cases ha : (a : ℝ) ≤ 0
  · refine ⟨b,⟨hab.le,le_rfl⟩,?_⟩
    intro he
    have h := OnePoint.coe_injective he
    change prefixParam η z T b = prefixParam η z T a at h
    rw [prefixParam,if_neg hb.not_ge,prefixParam,if_pos ha,hlog _ (by linarith [Real.log_nonpos hb.le b.2.2])] at h
    exact Complex.exp_ne_zero _ (add_right_cancel (h.trans (zero_add z).symm))
  · let s := T+Real.log a
    let t := T+Real.log b
    have hst : s < t := by dsimp [s,t]; linarith [Real.strictMonoOn_log (not_le.1 ha) hb (show (a : ℝ) < (b : ℝ) from hab)]
    have htT : t ≤ T := by dsimp [t]; linarith [Real.log_nonpos hb.le b.2.2]
    obtain ⟨u,hu,hne⟩ := not_constant_exp_of_lift hst
      (hwc.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.2 htT)))
      (hwi.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.2 htT)))
    let x : unitInterval := ⟨Real.exp (u-T),(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (sub_nonpos.2 (hu.2.trans htT))⟩
    have hx : x ∈ Icc a b := by
      change (a : ℝ) ≤ Real.exp (u-T) ∧ Real.exp (u-T) ≤ (b : ℝ)
      rw [← Real.exp_log (not_le.1 ha),← Real.exp_log hb,Real.exp_le_exp,Real.exp_le_exp]
      dsimp [s,t] at hu
      constructor <;> linarith [hu.1,hu.2]
    refine ⟨x,hx,?_⟩
    intro he
    have he' := OnePoint.coe_injective he
    change prefixParam η z T (Real.exp (u-T)) = prefixParam η z T a at he'
    rw [prefixParam,if_neg (Real.exp_pos _).not_ge,Real.log_exp,prefixParam,if_neg ha] at he'
    have htime : T+(u-T) = u := by ring
    rw [htime,hlog u (hu.2.trans htT),hlog s (hst.le.trans htT)] at he'
    exact hne (add_right_cancel he')

end IGBlueprint.Lib.N30_1NonconstantLift

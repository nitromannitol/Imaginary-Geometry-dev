import IGBlueprint.Lib.N28_2ClockGerm
import IGBlueprint.Lib.N22_1CurveParts

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

namespace LocalClockMatch

/-- An entire closed segment in the local time neighborhood gives
exact equality of the two directed pieces in the curve quotient. -/
theorem piece_eq {k : ℝ} {a A : Passage} {s u r t : ℝ}
    (M : LocalClockMatch k a A s u) (hrt : r < t) (hsub : Icc r t ⊆ M.J)
    (hc : ContinuousOn A.pos A.I) (hI : OrdConnected A.I) :
    a.piece r t = A.piece (M.R r) (M.R t) := by
  have hr := hsub ⟨le_rfl,hrt.le⟩
  have ht := hsub ⟨hrt.le,le_rfl⟩
  have hRt : M.R r < M.R t := M.mono hr ht hrt
  let T := fun x : ℝ => r+(t-r)*x
  let U := fun x : ℝ => M.R r+(M.R t-M.R r)*x
  let φ := fun x : ℝ => (M.R (T x)-M.R r)/(M.R t-M.R r)
  have hT (x : ℝ) (hx : x ∈ unitInterval) : T x ∈ Icc r t := intervalTime_mem hrt.le ⟨x,hx⟩
  have hU (x : ℝ) (hx : x ∈ unitInterval) : U x ∈ Icc (M.R r) (M.R t) :=
    intervalTime_mem hRt.le ⟨x,hx⟩
  have hTc : Continuous T := continuous_const.add (continuous_const.mul continuous_id)
  have hTm : StrictMono T := fun x y hxy => add_lt_add_left (mul_lt_mul_of_pos_left hxy (sub_pos.2 hrt)) _
  have hUc : Continuous U := continuous_const.add (continuous_const.mul continuous_id)
  have hφmap (x : ℝ) (hx : x ∈ unitInterval) : φ x ∈ unitInterval := by
    have hlo := M.mono.monotoneOn hr (hsub (hT x hx)) (hT x hx).1
    have hhi := M.mono.monotoneOn (hsub (hT x hx)) ht (hT x hx).2
    exact ⟨div_nonneg (sub_nonneg.2 hlo) (sub_pos.2 hRt).le,
      (div_le_one (sub_pos.2 hRt)).2 (sub_le_sub_right hhi _)⟩
  have hφc : ContinuousOn φ unitInterval :=
    ((M.cont.comp hTc.continuousOn (fun x hx => hsub (hT x hx))).sub continuousOn_const).div_const _
  have hφm : MonotoneOn φ unitInterval := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (M.mono.monotoneOn (hsub (hT x hx)) (hsub (hT y hy)) (hTm.monotone hxy)) _) (sub_pos.2 hRt).le
  have hφ0 : φ 0 = 0 := by simp [φ,T]
  have hφ1 : φ 1 = 1 := by
    have hT1 : T 1 = t := by dsimp [T]; ring
    simp [φ,hT1,sub_ne_zero.2 hRt.ne']
  have hUA : MapsTo U unitInterval A.I := fun x hx =>
    hI.out (M.target hr) (M.target ht) (hU x hx)
  have hF : ContinuousOn (fun x => pt (A.pos (U x))) unitInterval :=
    OnePoint.continuous_coe.continuousOn.comp (hc.comp hUc.continuousOn hUA) (fun _ _ => mem_univ _)
  refine (N1_2.ofFun_congr fun x hx => ?_).trans
    (StrongMarkov.ofFun_comp' hF hφmap hφc hφm hφ0 hφ1)
  change pt (a.pos (T x)) = pt (A.pos (U (φ x)))
  have htime : U (φ x) = M.R (T x) := by
    dsimp [U,φ]
    field_simp [sub_ne_zero.2 hRt.ne']
    ring
  rw [htime,M.pos (T x) (hsub (hT x hx))]

end LocalClockMatch

end IGBlueprint.Lib.N28_2

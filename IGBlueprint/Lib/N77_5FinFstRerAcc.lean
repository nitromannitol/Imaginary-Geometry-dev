import IGBlueprint.Lib.N77_5FinFstRerCor
import IGBlueprint.Lib.N27_1_ReachSpread
import IGBlueprint.Lib.N27_1_BallReach
import IGBlueprint.Lib.N59_2ParametricArc
import IGBlueprint.Lib.N59_2FinTip
import IGBlueprint.Lib.N77_3FinFirstStp

/-!
# Node 77.5, `RerouteStep`: short simple paths near the end of a stub

`Acc S q`: two points of the closed half-plane off `S` which are close to `q` are joined by a simple path off `S`, close to `q`.
This holds for `S = {0}`, `q = 0` and for `S = {∞}`, `q = ∞` (segments in the logarithmic coordinate), and at an interior tip of a simple arc (the
complement of an arc has one local component at its tip).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N77_3Fin.Sup (disk far disk_small far_small pt_disk pt_far)

/-- Near `q` the closed half-plane off `S` is joined by short simple paths. -/
def Acc (S : Set Sph) (q : Sph) : Prop :=
  ∀ O : Set Sph, IsOpen O → q ∈ O → ∃ O' : Set Sph, IsOpen O' ∧ q ∈ O' ∧ ∀ x ∈ (O' ∩ closure half) \ S, ∀ y ∈ (O' ∩ closure half) \ S, x ≠ y →
    ∃ P : Curve, P.Simple ∧ P.start = x ∧ P.finish = y ∧ P.trace ⊆ (O ∩ closure half) \ S

/-- **A segment in the logarithmic coordinate.** -/
theorem log_path {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hzi : 0 ≤ z.im) (hwi : 0 ≤ w.im) (hzw : z ≠ w) :
    ∃ P : Curve, P.Simple ∧ P.start = pt z ∧ P.finish = pt w ∧
      ∀ p ∈ P.trace, ∃ v : ℂ, p = pt v ∧ 0 ≤ v.im ∧ min ‖z‖ ‖w‖ ≤ ‖v‖ ∧ ‖v‖ ≤ max ‖z‖ ‖w‖ := by
  let g : ℝ → ℂ := fun t => Complex.exp (Complex.log z+t*(Complex.log w-Complex.log z))
  have hg : Continuous g := by fun_prop
  have him (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (Complex.log z+t*(Complex.log w-Complex.log z)).im ∈ Icc 0 π := by
    have e : (Complex.log z+t*(Complex.log w-Complex.log z)).im = (1-t)*z.arg+t*w.arg := by
      simp [Complex.log_im]; ring
    have a1 := Complex.arg_nonneg_iff.2 hzi
    have a2 := Complex.arg_nonneg_iff.2 hwi
    have b1 := Complex.arg_le_pi z
    have b2 := Complex.arg_le_pi w
    have t1 : 0 ≤ 1-t := by linarith [ht.2]
    rw [e]
    constructor
    · have := mul_nonneg t1 a1; have := mul_nonneg ht.1 a2; linarith
    · have := mul_le_mul_of_nonneg_left b1 t1; have := mul_le_mul_of_nonneg_left b2 ht.1; linarith
  have hd : Complex.log w-Complex.log z ≠ 0 := fun e => hzw (by
    rw [←Complex.exp_log hz,←Complex.exp_log hw,sub_eq_zero.1 e])
  have hinj : InjOn g (Icc 0 1) := by
    intro s hs t ht e
    have hs' := him s hs
    have ht' := him t ht
    have h1 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hs'.1,Real.pi_pos]) hs'.2 (by linarith [ht'.1,Real.pi_pos]) ht'.2 e
    exact_mod_cast mul_right_cancel₀ hd (add_left_cancel h1)
  obtain ⟨P,p1,p2,p3,p4⟩ := N59_2.exists_curve_of_parametric_arc (w := fun t => pt (g t)) zero_lt_one
    (OnePoint.continuous_coe.comp hg).continuousOn (fun s hs t ht e => hinj hs ht (OnePoint.coe_injective e))
  refine ⟨P,p1,p2.trans (by simp [g,Complex.exp_log hz]),p3.trans (by simp [g,Complex.exp_log hw]),fun p hp => ?_⟩
  rw [p4] at hp
  obtain ⟨t,ht,rfl⟩ := hp
  have nz := norm_pos_iff.2 hz
  have nw := norm_pos_iff.2 hw
  have en : ‖g t‖ = Real.exp ((1-t)*Real.log ‖z‖+t*Real.log ‖w‖) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.log_re]; ring
  have t1 : 0 ≤ 1-t := by linarith [ht.2]
  refine ⟨g t,rfl,?_,?_,?_⟩
  · rw [Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (him t ht).1 (him t ht).2)
  · rw [en,←Real.exp_log (lt_min nz nw)]
    refine Real.exp_le_exp.2 ?_
    have a1 := Real.log_le_log (lt_min nz nw) (min_le_left _ _)
    have a2 := Real.log_le_log (lt_min nz nw) (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left a1 t1
    have := mul_le_mul_of_nonneg_left a2 ht.1
    linarith
  · rw [en,←Real.exp_log (nz.trans_le (le_max_left ‖z‖ ‖w‖))]
    refine Real.exp_le_exp.2 ?_
    have a1 := Real.log_le_log nz (le_max_left ‖z‖ ‖w‖)
    have a2 := Real.log_le_log nw (le_max_right ‖z‖ ‖w‖)
    have := mul_le_mul_of_nonneg_left a1 t1
    have := mul_le_mul_of_nonneg_left a2 ht.1
    linarith

theorem im_of_mem {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := N77_3Fin.Sup.im_nonneg h

theorem mem_of_im {z : ℂ} (h : 0 ≤ z.im) : pt z ∈ closure half := N4_5.pt_mem_closure_half h

theorem acc_zero : Acc {pt 0} (pt 0) := by
  intro O hO h0
  obtain ⟨ρ,hρ,hs⟩ := disk_small hO h0
  refine ⟨pt '' ball (0 : ℂ) ρ,OnePoint.isOpenMap_coe _ isOpen_ball,⟨0,mem_ball_self hρ,rfl⟩,?_⟩
  rintro _ ⟨⟨⟨z,hz,rfl⟩,hz'⟩,hz0⟩ _ ⟨⟨⟨w,hw,rfl⟩,hw'⟩,hw0⟩ hne
  have z0 : z ≠ 0 := fun e => hz0 (by rw [e]; rfl)
  have w0 : w ≠ 0 := fun e => hw0 (by rw [e]; rfl)
  obtain ⟨P,p1,p2,p3,p4⟩ := log_path z0 w0 (im_of_mem hz') (im_of_mem hw') fun e => hne (by rw [e])
  refine ⟨P,p1,p2,p3,fun p hp => ?_⟩
  obtain ⟨v,rfl,h1,h2,h3⟩ := p4 p hp
  refine ⟨⟨hs (pt_disk.2 (h3.trans (max_le (mem_ball_zero_iff.1 hz).le (mem_ball_zero_iff.1 hw).le))),mem_of_im h1⟩,fun e => ?_⟩
  have : v = 0 := OnePoint.coe_injective e
  rw [this,norm_zero] at h2
  exact absurd (lt_min (norm_pos_iff.2 z0) (norm_pos_iff.2 w0)) (not_lt.2 h2)

theorem acc_pole : Acc {pole} pole := by
  intro O hO h0
  obtain ⟨ρ,hρ,hs⟩ := far_small hO h0
  refine ⟨far ρ,N77_3Fin.Sup.far_open ρ,N77_3Fin.Sup.pole_far ρ,?_⟩
  rintro x ⟨⟨hx,hx'⟩,hx0⟩ y ⟨⟨hy,hy'⟩,hy0⟩ hne
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx0
  obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy0
  have hz : ρ < ‖z‖ := pt_far.1 hx
  have hw : ρ < ‖w‖ := pt_far.1 hy
  obtain ⟨P,p1,p2,p3,p4⟩ := log_path (norm_pos_iff.1 (hρ.trans hz)) (norm_pos_iff.1 (hρ.trans hw)) (im_of_mem hx') (im_of_mem hy')
    fun e => hne (by rw [e])
  refine ⟨P,p1,p2,p3,fun p hp => ?_⟩
  obtain ⟨v,rfl,h1,h2,h3⟩ := p4 p hp
  exact ⟨⟨hs (pt_far.2 ((lt_min hz hw).trans_le h2)),mem_of_im h1⟩,OnePoint.coe_ne_infty v⟩

/-- Simple paths in a connected open set of the plane. -/
theorem open_path {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    ∃ P : Curve, P.Simple ∧ P.start = pt x ∧ P.finish = pt y ∧ P.trace ⊆ pt '' D := by
  set A : Set ℂ := {w | w ∈ D ∧ (w = x ∨ N27_1.simpleReach D x w)} with hA
  have oA : IsOpen A := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.1 hD z hz.1
    by_cases hzx : z = x
    · refine ⟨r,hr,fun w hw => ⟨hb hw,?_⟩⟩
      by_cases h : w = x
      · exact .inl h
      · subst hzx
        exact .inr (N27_1.BallReach hw h hb).2
    · have hd : 0 < dist x z := dist_pos.2 (Ne.symm hzx)
      refine ⟨min r (dist x z),lt_min hr hd,fun w hw => ⟨hb (ball_subset_ball (min_le_left _ _) hw),.inr ?_⟩⟩
      refine N27_1.ReachSpread (S := ball z (min r (dist x z))) ((convex_ball _ _).isConnected ⟨z,mem_ball_self (lt_min hr hd)⟩)
        (fun v hv => hD.mem_nhds (hb (ball_subset_ball (min_le_left _ _) hv))) (fun h => ?_) ⟨z,mem_ball_self (lt_min hr hd),hz.2.resolve_left hzx⟩ w hw
      exact absurd (mem_ball.1 h) (not_lt.2 (min_le_right _ _))
  have oB : IsOpen (D \ A) := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.1 hD z hz.1
    have hzx : z ≠ x := fun h => hz.2 ⟨hz.1,.inl h⟩
    have hd : 0 < dist x z := dist_pos.2 (Ne.symm hzx)
    refine ⟨min r (dist x z),lt_min hr hd,fun w hw => ⟨hb (ball_subset_ball (min_le_left _ _) hw),fun h => hz.2 ⟨hz.1,.inr ?_⟩⟩⟩
    have hx' : x ∉ ball z (min r (dist x z)) := fun h => absurd (mem_ball.1 h) (not_lt.2 (min_le_right _ _))
    refine N27_1.ReachSpread (S := ball z (min r (dist x z))) ((convex_ball _ _).isConnected ⟨z,mem_ball_self (lt_min hr hd)⟩)
      (fun v hv => hD.mem_nhds (hb (ball_subset_ball (min_le_left _ _) hv))) hx' ⟨w,hw,h.2.resolve_left fun e => hx' (e ▸ hw)⟩ z
      (mem_ball_self (lt_min hr hd))
  have h := hc.subset_left_of_subset_union oA oB disjoint_sdiff_right (fun z hz => by
    by_cases h : z ∈ A
    · exact .inl h
    · exact .inr ⟨hz,h⟩) ⟨x,hx,hx,.inl rfl⟩
  exact (h hy).2.resolve_left hxy.symm

/-- **At an interior tip of an arc.** `K` is the rest of the stub. -/
theorem acc_tip {S K : Set Sph} {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (hK : IsClosed K)
    (hS : S = K ∪ pt '' (γ '' Icc 0 1)) (h1 : pt (γ 1) ∉ K) (hh : pt (γ 1) ∈ half) : Acc S (pt (γ 1)) := by
  intro O hO hq
  set a := γ 1 with ha
  have hs : IsOpen (pt ⁻¹' (O ∩ Kᶜ) ∩ QuantumZipper.H) := ((hO.inter hK.isOpen_compl).preimage OnePoint.continuous_coe).inter QuantumZipper.isOpen_H
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.1 hs a ⟨⟨hq,h1⟩,N17_2Chart.mem_half.1 hh⟩
  have arc : N59_2Fin.TipArc (γ '' Icc 0 1) a γ ∅ := ⟨isCompact_empty,hγ,hi,rfl,(empty_union _).symm,fun _ _ => id⟩
  obtain ⟨δ',hδ',hle,hloc⟩ := arc.local_conn hδ
  have hA : IsClosed (γ '' Icc 0 1) := arc.isCompact.isClosed
  refine ⟨pt '' ball a δ',OnePoint.isOpenMap_coe _ isOpen_ball,⟨a,mem_ball_self hδ',rfl⟩,?_⟩
  have offS {z : ℂ} (hz : pt z ∉ S) : z ∉ γ '' Icc 0 1 := fun h => hz (hS ▸ .inr ⟨z,h,rfl⟩)
  rintro _ ⟨⟨⟨z,hz,rfl⟩,-⟩,hzS⟩ _ ⟨⟨⟨w,hw,rfl⟩,-⟩,hwS⟩ hne
  have hD : IsOpen (connectedComponentIn (ball a δ \ γ '' Icc 0 1) z) := (isOpen_ball.sdiff hA).connectedComponentIn
  obtain ⟨P,p1,p2,p3,p4⟩ := open_path hD isPreconnected_connectedComponentIn (mem_connectedComponentIn ⟨ball_subset_ball hle hz,offS hzS⟩)
    (hloc z ⟨hz,offS hzS⟩ w ⟨hw,offS hwS⟩) fun e => hne (by rw [e])
  refine ⟨P,p1,p2,p3,fun p hp => ?_⟩
  obtain ⟨v,hv,rfl⟩ := p4 hp
  have hv' := connectedComponentIn_subset _ _ hv
  have h2 := hb hv'.1
  refine ⟨⟨h2.1.1,subset_closure (N17_2Chart.mem_half.2 h2.2)⟩,?_⟩
  rw [hS]
  rintro (h | ⟨v',h,e⟩)
  · exact h2.1.2 h
  · exact hv'.2 (OnePoint.coe_injective e ▸ h)

end IGBlueprint.Lib.N77_5FinFst

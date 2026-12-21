import IGBlueprint.Lib.N28_2RetainedOrder
import IGBlueprint.Lib.SectorSeparation

set_option autoImplicit false
noncomputable section

open Set Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The cut circle has a continuous angular coordinate in one real
interval. In particular it has a direction-sensitive strict order
throughout the whole retained arc. -/
theorem cut_circle_coordinate (w : ℝ) (e : Side) :
    ∃ x : ℂ→ℝ,ContinuousOn x (circle\{cis w}) ∧
      (∀ z∈circle\{cis w},x z∈Ioo 0 fullTurn ∧ z=cis (w+e.sign*x z)) ∧
      ∀ t∈Ioo (0:ℝ) fullTurn,x (cis (w+e.sign*t))=t := by
  let f := fun z : ℂ => -(z/cis w)
  let x := fun z : ℂ => π+e.sign*(f z).arg
  have hw : ‖cis w‖=1 := Complex.norm_exp_ofReal_mul_I w
  have hw0 : cis w≠0 := norm_ne_zero_iff.1 (by rw [hw]; norm_num)
  have hf (z : ℂ) (hz : z∈circle\{cis w}) : ‖f z‖=1 := by
    rw [show f z=-(z/cis w) from rfl,norm_neg,norm_div,hw,div_one]
    exact mem_sphere_zero_iff_norm.1 hz.1
  have hne (z : ℂ) (hz : z∈circle\{cis w}) : f z≠-1 := by
    intro h
    have h' : z/cis w=1 := by dsimp [f] at h; exact neg_injective h
    exact hz.2 (mem_singleton_iff.2 ((div_eq_iff hw0).1 h' |>.trans (one_mul _)))
  have harg (z : ℂ) (hz : z∈circle\{cis w}) : (f z).arg∈Ioo (-π) π := by
    refine ⟨neg_pi_lt_arg _,lt_of_le_of_ne (arg_le_pi _) ?_⟩
    intro he
    have hh := Complex.norm_mul_exp_arg_mul_I (f z)
    rw [hf z hz,he,ofReal_one,one_mul,Complex.exp_pi_mul_I] at hh
    exact hne z hz hh.symm
  have hfc : Continuous f := (continuous_id.div_const _).neg
  have hxC : ContinuousOn x (circle\{cis w}) := by
    apply continuousOn_const.add
    apply continuousOn_const.mul
    exact Complex.continuousOn_arg.comp hfc.continuousOn fun z hz =>
      Complex.mem_slitPlane_iff_arg.2 ⟨(harg z hz).2.ne,norm_ne_zero_iff.1 (by rw [hf z hz]; norm_num)⟩
  have hx (z : ℂ) (hz : z∈circle\{cis w}) : x z∈Ioo 0 fullTurn ∧ z=cis (w+e.sign*x z) := by
    have hα := harg z hz
    have hExp : cis (f z).arg=f z := by
      have he := Complex.norm_mul_exp_arg_mul_I (f z)
      rwa [hf z hz,ofReal_one,one_mul] at he
    have hs : e.sign=1 ∨ e.sign=(-1) := by cases e <;> norm_num [Side.sign]
    rcases hs with hs|hs
    · refine ⟨by dsimp [x,fullTurn]; rw [hs]; constructor <;> linarith [hα.1,hα.2],?_⟩
      rw [hs,one_mul,show w+x z=w+(f z).arg+π by dsimp [x]; rw [hs]; ring]
      rw [show cis (w+(f z).arg+π)=cis w*cis (f z).arg*(-1) by unfold cis; push_cast; ring_nf; rw [exp_add,exp_add,Complex.exp_pi_mul_I],hExp]
      dsimp [f]
      field_simp
    · refine ⟨by dsimp [x,fullTurn]; rw [hs]; constructor <;> linarith [hα.1,hα.2],?_⟩
      rw [hs,show w+(-1:ℝ)*x z=w+(f z).arg-π by dsimp [x]; rw [hs]; ring]
      rw [show cis (w+(f z).arg-π)=cis w*cis (f z).arg*(-1) by unfold cis; push_cast; rw [sub_mul,add_mul,exp_sub,exp_add,Complex.exp_pi_mul_I]; ring,hExp]
      dsimp [f]
      field_simp
  refine ⟨x,hxC,hx,?_⟩
  intro t ht
  let z := cis (w+e.sign*t)
  have hs : e.sign=1 ∨ e.sign=(-1) := by cases e <;> norm_num [Side.sign]
  have hzc : z∈circle := mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)
  have hz : z≠cis w := by
    intro he
    obtain h|h := hs <;> have he' := SectorSeparation.eq_of_cis_eq he (by rw [h]; unfold fullTurn at ht; linarith [ht.1,ht.2]) (by rw [h]; unfold fullTurn at ht; linarith [ht.1,ht.2]) <;> rw [h] at he' <;> linarith [ht.1]
  obtain ⟨hxB,he⟩ := hx z ⟨hzc,fun hh=>hz (mem_singleton_iff.1 hh)⟩
  change cis (w+e.sign*t)=cis (w+e.sign*x z) at he
  have hEq := SectorSeparation.eq_of_cis_eq he
    (by rcases hs with h|h <;> rw [h] <;> unfold fullTurn at ht hxB <;> linarith [ht.1,ht.2,hxB.1,hxB.2])
    (by rcases hs with h|h <;> rw [h] <;> unfold fullTurn at ht hxB <;> linarith [ht.1,ht.2,hxB.1,hxB.2])
  rcases hs with h|h <;> rw [h] at hEq <;> linarith

end IGBlueprint.Lib.N28_2

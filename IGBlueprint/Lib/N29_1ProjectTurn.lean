import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_1LineArg

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- A positive projected flattening has a continuous divided-difference argument
also in a sufficiently small logarithm chart. -/
theorem projected_flattening_turn {F : Flattening} {p c : ℂ} (hF : PairLift univ F.F F.L) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ ∃ K : ℂ → ℂ → ℝ,
      ContinuousOn (Function.uncurry K) {z | z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ≠ z.2} ∧
      ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
        ArgOf (K u v) ((F.F (Complex.exp v+c)-F.F (Complex.exp u+c))/(v-u)) := by
  obtain ⟨ε,hε,hpos⟩ := exp_slope_pos
  let δ := min 1 (ε/3)
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  let V := Metric.ball p δ
  let E := fun z : ℂ => Complex.exp z+c
  let Q := fun z : ℂ × ℂ => (Complex.exp (z.2-z.1)-1)/(z.2-z.1)
  let K := fun u v => F.L (E u) (E v) + (u.im + (Q (u,v)).arg)
  let A : Set (ℂ × ℂ) := {z | z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ≠ z.2}
  have hE : Continuous E := Complex.continuous_exp.add continuous_const
  have hEinj : InjOn E V := by
    intro u hu v hv he
    apply exp_injOn_ball p ((Metric.mem_ball.1 hu).trans_le (min_le_left _ _))
      ((Metric.mem_ball.1 hv).trans_le (min_le_left _ _))
    exact add_right_cancel he
  have hK : ContinuousOn (fun z : ℂ × ℂ => F.L (E z.1) (E z.2)) A :=
    hF.1.comp ((hE.comp continuous_fst).prodMk (hE.comp continuous_snd)).continuousOn
      (fun z hz => ⟨mem_univ _,mem_univ _,fun h => hz.2.2 (hEinj hz.1 hz.2.1 h)⟩)
  have hdc : Continuous (fun z : ℂ × ℂ => z.2-z.1) := continuous_snd.sub continuous_fst
  have hQ : ContinuousOn Q A := (((Complex.continuous_exp.comp hdc).sub continuous_const).continuousOn).div
    hdc.continuousOn (fun z hz => sub_ne_zero.2 hz.2.2.symm)
  have hQr (z : ℂ × ℂ) (hz : z ∈ A) : 0 < (Q z).re := by
    apply hpos _ ?_ (sub_ne_zero.2 hz.2.2.symm)
    have hu := Metric.mem_ball.1 hz.1
    have hv := Metric.mem_ball.1 hz.2.1
    have hd := min_le_right 1 (ε/3)
    rw [← dist_eq_norm]
    have he := dist_triangle z.2 p z.1
    rw [dist_comm p z.1] at he
    linarith
  refine ⟨V,Metric.isOpen_ball,Metric.mem_ball_self hδ,K,?_,?_⟩
  · exact hK.add ((Complex.continuous_im.comp continuous_fst).continuousOn.add
      (Complex.continuousOn_arg.comp hQ fun z hz => Complex.mem_slitPlane_iff.2 (Or.inl (hQr z hz))))
  · intro u hu v hv hne
    have hEne := fun h => hne (hEinj hu hv h)
    have hQne : Q (u,v) ≠ 0 := fun h => by simpa [h] using hQr (u,v) ⟨hu,hv,hne⟩
    have hdiv : (E v-E u)/(v-u) = Complex.exp u*Q (u,v) := by
      dsimp [E,Q]
      rw [Complex.exp_sub]
      field_simp [sub_ne_zero.2 hne.symm,Complex.exp_ne_zero]
      ring
    have he : (F.F (E v)-F.F (E u))/(v-u) =
        ((F.F (E v)-F.F (E u))/(E v-E u))*(Complex.exp u*Q (u,v)) := by
      rw [← hdiv]
      field_simp [sub_ne_zero.2 hne.symm,sub_ne_zero.2 (Ne.symm hEne)]
    change ArgOf (K u v) ((F.F (E v)-F.F (E u))/(v-u))
    rw [he]
    exact argOf_product (hF.2 _ (mem_univ _) _ (mem_univ _) hEne).1
      (argOf_product (argOf_exp_im u) ⟨hQne,(Complex.norm_mul_exp_arg_mul_I _).symm⟩)

end IGBlueprint.Lib.N29_1

import IGBlueprint.Lib.N59_2CoverActual
import IGBlueprint.Lib.N59_2DeckSphere
import IGBlueprint.Lib.N59_2CompactInjection
import IGBlueprint.Lib.N7_1Curve
import Mathlib.Analysis.SpecialFunctions.Complex.Log

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function Complex Metric
namespace IGBlueprint.Lib.N59_2

theorem diskToHalf_injective {u : ℂ} (hu : u∈H) : Injective (diskToHalf u) := by
  have hne : u-star u≠0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    have hpos : 0<u.im := hu
    linarith
  have hcoord (z : ℂ) (hz : z≠1) : (u-z*star u)/(1-z)≠star u := by
    intro he
    apply hne
    rw [div_eq_iff (sub_ne_zero.2 hz.symm)] at he
    linear_combination he
  intro x y he
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y =>
      by_cases hy : y=1
      · subst y
        simp [diskToHalf,pt,pole] at he
      · change pt (star u)=diskToHalf u (pt y) at he
        have h := OnePoint.coe_injective (show pt (star u)=pt ((u-y*star u)/(1-y)) from by simpa [diskToHalf,pt,hy] using he)
        exact (hcoord y hy h.symm).elim
  | coe x =>
    induction y using OnePoint.rec with
    | infty =>
      by_cases hx : x=1
      · subst x
        simp [diskToHalf,pt,pole] at he
      · have h := OnePoint.coe_injective (show pt ((u-x*star u)/(1-x))=pt (star u) from by simpa [diskToHalf,pt,hx] using he)
        exact (hcoord x hx h).elim
    | coe y =>
      by_cases hx : x=1
      · subst x
        by_cases hy : y=1
        · simp [hy]
        · simp [diskToHalf,pt,pole,hy] at he
      · by_cases hy : y=1
        · subst y
          simp [diskToHalf,pt,pole,hx] at he
        · have h := OnePoint.coe_injective (show pt ((u-x*star u)/(1-x))=pt ((u-y*star u)/(1-y)) from by
            simpa [diskToHalf,pt,hx,hy] using he)
          rw [div_eq_div_iff (sub_ne_zero.2 (Ne.symm hx)) (sub_ne_zero.2 (Ne.symm hy))] at h
          have hd : (x-y)*(u-star u)=0 := by linear_combination h
          exact congrArg pt (sub_eq_zero.1 ((mul_eq_zero.1 hd).resolve_right hne))

theorem coverDisk_reciprocal {u : ℂ} {p : Sph} (hp : p≠pt 0) :
    coverDisk u p=pt (cis (2*u.arg)*exp (I*value (exchange p))) := by
  induction p using OnePoint.rec with
  | infty =>
    change coverDisk u pole=pt (cis (2*u.arg)*exp (I*value (exchange pole)))
    rw [N17_2Ends.exchange_pole]
    simp [coverDisk,coverTurn,pt,value,pole]
  | coe z =>
    have hz : z≠0 := fun h => hp (by simp [h,pt])
    rw [show (z:Sph)=pt z from rfl,N6_3.exchange_pt hz]
    simp [coverDisk,coverTurn,pt,value,hz,div_eq_mul_inv,mul_neg,neg_mul]

/-- The outward physical cover is locally injective at every point
away from its seed end, including the opening at infinity. -/
theorem coverOut_locally_injective {u : ℂ} (hu : u∈H) {p : Sph} (hp : p≠pt 0) :
    ∃ U∈𝓝 p,InjOn (coverOut u) U := by
  have hefin : exchange p≠pole := by
    intro h
    exact hp (N7_1C.exchange_injective (h.trans N17_2Ends.exchange_pt_zero.symm))
  let v := fun q : Sph => I*value (exchange q)
  have hv : ContinuousAt v p := continuousAt_const.mul
    ((N4_5.continuousAt_value hefin).comp N17_2Rev.continuous_exchange.continuousAt)
  let U := {q | q≠pt 0 ∧ v q∈ball (v p) (Real.pi/2)}
  have hU : U∈𝓝 p := inter_mem (isClosed_singleton.isOpen_compl.mem_nhds hp)
    (hv.eventually_mem (ball_mem_nhds _ (by positivity)))
  refine ⟨U,hU,?_⟩
  intro q hq r hr he
  have hinj := N7_1C.exchange_injective.comp (diskToHalf_injective hu)
  have he' : coverDisk u q=coverDisk u r := hinj he
  rw [coverDisk_reciprocal hq.1,coverDisk_reciprocal hr.1] at he'
  have hExp := mul_left_cancel₀ (by simp [cis] : cis (2*u.arg)≠0) (OnePoint.coe_injective he')
  change exp (v q)=exp (v r) at hExp
  have hqnorm : ‖v q-v p‖<Real.pi/2 := by
    have h := mem_ball.1 hq.2
    rwa [dist_eq_norm] at h
  have hrnorm : ‖v r-v p‖<Real.pi/2 := by
    have h := mem_ball.1 hr.2
    rwa [dist_eq_norm] at h
  have hqim := (abs_im_le_norm (v q-v p)).trans_lt hqnorm
  have hrim := (abs_im_le_norm (v r-v p)).trans_lt hrnorm
  rw [abs_lt] at hqim hrim
  have hE : exp (v q-v p)=exp (v r-v p) := by rw [exp_sub,exp_sub,hExp]
  have hdiff := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by linarith [hqim.1,Real.pi_pos]) (by linarith [hqim.2,Real.pi_pos])
    (by linarith [hrim.1,Real.pi_pos]) (by linarith [hrim.2,Real.pi_pos]) hE
  have hEq : v q=v r := by linear_combination hdiff
  apply N7_1C.exchange_injective
  have hvEq : value (exchange q)=value (exchange r) := mul_left_cancel₀ I_ne_zero hEq
  have hqfin : exchange q≠pole := fun h => hq.1 (N7_1C.exchange_injective (h.trans N17_2Ends.exchange_pt_zero.symm))
  have hrfin : exchange r≠pole := fun h => hr.1 (N7_1C.exchange_injective (h.trans N17_2Ends.exchange_pt_zero.symm))
  rw [←N4_5.pt_value' hqfin,←N4_5.pt_value' hrfin,hvEq]

end IGBlueprint.Lib.N59_2

import IGBlueprint.Lib.N28_2HalfArgumentBoundary
import IGBlueprint.Lib.N29_1LineArg
import IGBlueprint.Lib.N29_1Secants

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1

/-- The continuous chosen half-plane argument is a real argument
also at either nonzero real boundary point. -/
theorem argOf_halfArg_closed (e : Side) {z : ℂ} (hz : z≠0) :
    ArgOf (Flattening.halfArg e z) z := by
  by_cases hi : z.im=0
  · have he : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hi])
    have hre : z.re≠0 := fun h=>hz (by rw [he,h,Complex.ofReal_zero])
    rw [he]
    rcases lt_or_gt_of_ne hre with h|h
    · rw [halfArg_negative_real e h]
      cases e
      · have hArg := N4_2.argOf_arg (Complex.ofReal_ne_zero.2 hre)
        rw [Complex.arg_ofReal_of_neg h] at hArg
        have hLift := (argOf_add_int_mul (-1)).2 hArg
        convert hLift using 1 <;> simp [Side.select,fullTurn] <;> ring
      · simpa [Side.select,Complex.arg_ofReal_of_neg h] using N4_2.argOf_arg (Complex.ofReal_ne_zero.2 hre)
    · rw [halfArg_positive_real e h]
      exact N4_5X.argOf_pos h
  · rw [N27_2.halfArg_eq e hi]
    exact N4_2.argOf_arg hz

/-- On an oriented semicircular access, a real symmetric
divided-difference lift determines the image side from the
direction of the real diameter. The common phase on the two
real diameter chords is the normalization fixing the sign. -/
theorem sector_orientation_from_arc {K : Set ℂ} {G : ℂ→ℂ} {L : ℂ→ℂ→ℝ}
    (hGc : ContinuousOn G K) (hGi : InjOn G K) (hL : PairLift K G L)
    {q : ℂ} (hq : q∈K) {p : ℝ→ℂ}
    (hp : ContinuousOn p (Icc 0 1))
    (hpK : MapsTo p (Icc 0 1) K) (hpNe : ∀ t∈Icc 0 1,p t≠q)
    (hArea : ∀ t∈Icc 0 1,0≤(p t-q).im)
    {a b : ℝ} (ha : a<0) (hb : 0<b)
    (hp0 : p 0-q=(a:ℂ)) (hp1 : p 1-q=(b:ℂ))
    (hLend : L q (p 0)=L q (p 1))
    (e : Side) (hSide : ∀ t∈Icc 0 1,0≤e.sign*(G (p t)-G q).im)
    {c d : ℝ} (hG0 : G (p 0)-G q=(c:ℂ)) (hG1 : G (p 1)-G q=(d:ℂ))
    (hOpp : c*d<0) :
    (0<d ↔ e=Side.right) ∧ (d<0 ↔ e=Side.left) := by
  let I := Icc (0:ℝ) 1
  let A := fun t=>Flattening.halfArg Side.right (p t-q)+L q (p t)
  let B := fun t=>Flattening.halfArg e (G (p t)-G q)
  have hPne (t : ℝ) (ht : t∈I) : p t-q≠0 := sub_ne_zero.2 (hpNe t ht)
  have hQne (t : ℝ) (ht : t∈I) : G (p t)-G q≠0 :=
    sub_ne_zero.2 (hGi.ne (hpK ht) hq (hpNe t ht))
  have hAc : ContinuousOn A I := ((continuousOn_halfArg Side.right).comp
    (hp.sub continuousOn_const) (fun t ht=>⟨by simpa [Side.sign] using hArea t ht,hPne t ht⟩)).add
      (hL.1.comp (continuousOn_const.prodMk hp) (fun t ht=>⟨hq,hpK ht,(hpNe t ht).symm⟩))
  have hBc : ContinuousOn B I := (continuousOn_halfArg e).comp
    ((hGc.comp hp hpK).sub continuousOn_const) (fun t ht=>⟨hSide t ht,hQne t ht⟩)
  have hArgs (t : ℝ) (ht : t∈I) : ArgOf (A t) (G (p t)-G q) ∧ ArgOf (B t) (G (p t)-G q) := by
    have h := argOf_product (argOf_halfArg_closed Side.right (hPne t ht))
      (hL.2 q hq (p t) (hpK ht) (hpNe t ht).symm).1
    have he : (p t-q)*((G (p t)-G q)/(p t-q))=G (p t)-G q := by field_simp [hPne t ht]
    rw [he] at h
    exact ⟨h,argOf_halfArg_closed e (hQne t ht)⟩
  have hEq := arg_lifts_sub_const isPreconnected_Icc hAc hBc hArgs
    (show (0:ℝ)∈I from ⟨le_rfl,zero_le_one⟩) (show (1:ℝ)∈I from ⟨zero_le_one,le_rfl⟩)
  change A 0-B 0=A 1-B 1 at hEq
  dsimp [A,B] at hEq
  rw [hp0,hp1,hG0,hG1,halfArg_negative_real Side.right ha,halfArg_positive_real Side.right hb,hLend] at hEq
  rcases mul_neg_iff.1 hOpp with ⟨hc,hd⟩|⟨hc,hd⟩
  · rw [halfArg_positive_real e hc,halfArg_negative_real e hd] at hEq
    cases e <;> simp [Side.select] at hEq ⊢ <;> linarith [Real.pi_pos]
  · rw [halfArg_negative_real e hc,halfArg_positive_real e hd] at hEq
    cases e <;> simp [Side.select] at hEq ⊢ <;> linarith [Real.pi_pos]

end IGBlueprint.Lib.N28_2

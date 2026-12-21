import IGBlueprint.Lib.N28_2ClosureExteriorPeriod
import IGBlueprint.Lib.N28_2ClosureSecantAnchor

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior

/-- The old loop's ordered log secants are the continuous exterior
pair phase plus the common directed imaginary-axis angle and a
single real integer correction. The same integer works at both
ends of the closed Jordan traversal. -/
theorem closure_angular_secants {a : PlaneRay} {s u : ℝ} (hus : u<s)
    (hf : reciprocalDisk (a.trace s) s (a.inv s))
    {L : ℂ→ℂ→ℝ} (hL : PairLift RightHalf (Psi a s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢRightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase a s z)
    {X : ℝ→ℂ} (hXc : ContinuousOn X (Icc u s))
    (hX : ∀ v∈Icc u s,(X v).re=0)
    {β : ℝ} (hDir : ∀ v∈Icc u s,∀ w∈Icc u s,v<w→ArgOf β (X w-X v))
    {ell : ℝ→ℂ} {A : ℝ→ℝ→ℝ}
    (hA : liftedSecants (Icc u s) ell A)
    {g : ℂ→ℂ} {c : ℂ}
    (hRead : ∀ v∈Icc u s,ell v=g (X v)+c)
    (hLimit : ∀ x,x.re=0→Tendsto (Psi a s) (𝓝[RightHalf] x) (𝓝 (g x))) :
    let B := extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L)
    ∃ j : ℤ,∀ v∈Icc u s,∀ w∈Icc u s,v<w→
      A v w=β+B (X v,X w)+j*fullTurn := by
  let D := secantDomain (Icc u s)
  let R := fun p : ℝ×ℝ=>(X p.1,X p.2)
  let T := R '' D
  have hT (p : ℂ×ℂ) (hp : p∈T) :
      p.1.re=0 ∧ p.2.re=0 ∧ p.1≠p.2 ∧ g p.1≠g p.2 := by
    obtain ⟨q,hq,rfl⟩ := hp
    refine ⟨hX _ hq.1,hX _ hq.2.1,?_,?_⟩
    · exact fun h=>(hDir _ hq.1 _ hq.2.1 hq.2.2).1 (sub_eq_zero.2 h.symm)
    · intro he
      apply (hA.2 _ hq).1
      rw [hRead _ hq.1,hRead _ hq.2.1]
      change g (X q.2)+c-(g (X q.1)+c)=0
      rw [show g (X q.1)=g (X q.2) from he,sub_self]
  obtain ⟨hBc,hBA⟩ := closure_exterior_pair_read hf hL hLc hDiag hT hLimit
  let B := extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L)
  let C := fun v w=>β+B (X v,X w)
  have hRc : ContinuousOn R D :=
    (hXc.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (hXc.comp continuous_snd.continuousOn (fun p hp=>hp.2.1))
  have hCc : ContinuousOn (Function.uncurry C) D :=
    continuousOn_const.add (hBc.comp hRc (fun p hp=>mem_image_of_mem _ hp))
  have hCA (p : ℝ×ℝ) (hp : p∈D) : ArgOf (C p.1 p.2) (ell p.2-ell p.1) := by
    have h := argOf_product (hDir _ hp.1 _ hp.2.1 hp.2.2)
      (hBA (R p) (mem_image_of_mem _ hp))
    change ArgOf (C p.1 p.2) ((X p.2-X p.1)*((g (X p.2)-g (X p.1))/(X p.2-X p.1))) at h
    have he : (X p.2-X p.1)*((g (X p.2)-g (X p.1))/(X p.2-X p.1))=
        g (X p.2)-g (X p.1) := by
      field_simp [(hDir _ hp.1 _ hp.2.1 hp.2.2).1]
    rw [he] at h
    rw [hRead _ hp.1,hRead _ hp.2.1,add_sub_add_right_eq_sub]
    exact h
  exact closure_secant_anchor hus hA hCc hCA

end IGBlueprint.Lib.N28_2

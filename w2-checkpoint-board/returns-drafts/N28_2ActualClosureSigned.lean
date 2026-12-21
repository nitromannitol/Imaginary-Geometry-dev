import IGBlueprint.Lib.N28_2ActualClosureMatchedSector
import IGBlueprint.Lib.N28_2ClosureDeckOffsets

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior

/-- For the actual Jordan return and its actual charged old-circle
clock, the marked incident pair has the signed return jump
exactly Seed.r with the correct incoming-side orientation.
The projected marks come from the two original absolute decks;
all their real secant lifts are retained. -/
theorem actual_closure_signed {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s)
    (hEarly : let e := if a.X s=0 then Side.left else Side.right
      ∀ ε>0,∃ v∈Ioo u (min s (u+ε)),∃ x∈Ioo 0 ε,
        pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x))))
    {ell : ℝ→ℂ} (hell : ContinuousOn ell (Icc u s))
    (hExp : ∀ v∈Icc u s,Complex.exp (ell v)=a.η v)
    {A : ℝ→ℝ→ℝ} (hA : liftedSecants (Icc u s) ell A)
    {a₀ b₀ : Passage} {i m : ℤ} {p : Seed} {θ : ℝ}
    (hMark : deck i (ell u)=deck m (ell s))
    (hPosA : ∀ v∈Icc u s,a₀.pos v=Complex.exp (deck i (ell v)))
    (hPosB : ∀ v∈Icc u s,b₀.pos v=Complex.exp (deck m (ell v)))
    (hArgA : ∀ v∈Icc u s,∀ w∈Icc u s,v<w→
      a₀.arg v w=A v w+expTurn (deck i (ell v)) (deck i (ell w)))
    (hArgB : ∀ v∈Icc u s,∀ w∈Icc u s,v<w→
      b₀.arg v w=A v w+expTurn (deck m (ell v)) (deck m (ell w)))
    (hOffA : a₀.offset= -θ*p.σ-(i:ℝ)*p.r)
    (hOffB : b₀.offset= -θ*p.σ-(m:ℝ)*p.r)
    (hPair : a₀.pairedAt b₀ u s) {F : Flattening} (hF : F.straight a₀ u)
    (hIn : let e := if a.X s=0 then Side.left else Side.right
      ∀ᶠ w in 𝓝[<] s,0<F.height e.opp b₀ w) :
    let e := if a.X s=0 then Side.left else Side.right
    a₀.signed b₀ p.q u s e.opp (e.opp.sign*p.r) := by
  let e := if a.X s=0 then Side.left else Side.right
  obtain ⟨x,hxc,hX,hM,hRead⟩ := increasing_old_circle_clock hg hc hEarly
  have hf := ((hg.2.2.2 s le_rfl).2.1).1
  obtain ⟨L,hL,_,hLc,hDiag⟩ := exists_normalized_pairLift_full hf
  obtain ⟨X,n,j,hXc,hXm,hXu,hXs,_,hE,hSec⟩ :=
    actual_closure_secants hg hc e hxc hX hM hRead hell hExp hA hL hLc hDiag
  have hE' (v : ℝ) (hv : v∈Icc u s) :
      ell v=(s:ℂ)+bdLog s (a.inv s) (cis (a.w s+e.sign*X v))-
        ((a.w s+e.sign*X v):ℂ)*Complex.I+(n:ℂ)*(2*Real.pi*Complex.I) := by
    have he := hE v hv
    simp only [Complex.neg_mul,Complex.neg_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,neg_neg] at he
    rw [he]
    ring
  obtain ⟨V,x₀,y₀,hV,hSame⟩ := actual_closure_matched_sector hg hc e hXc hXm hXu hXs
    hE' hL hLc hDiag hSec hMark hPosA hPosB hArgA hArgB
  obtain ⟨_,hOff⟩ := actual_closure_common_sheet_offsets hg hc hEarly hell hExp hMark
  have hOffset : b₀.offset-a₀.offset=e.opp.sign*p.r := by rw [hOffA,hOffB];exact hOff
  exact closure_signed_return_jump hPair hF hIn hV hSame hOffset

end IGBlueprint.Lib.N28_2

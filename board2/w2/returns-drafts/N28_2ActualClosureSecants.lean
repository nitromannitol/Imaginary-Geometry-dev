import IGBlueprint.Lib.N28_2ClosedAngularClock

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior

/-- The actual increasing old-circle clock gives an imaginary-axis
secant with one fixed directed real argument on the whole loop. -/
theorem angular_clock_direction {u s : ℝ} (e : Side)
    {X : ℝ→ℝ} (hX : StrictMonoOn X (Icc u s)) (θ : ℝ)
    {v w : ℝ} (hv : v∈Icc u s) (hw : w∈Icc u s) (hvw : v<w) :
    ArgOf (-(e.sign)*Real.pi/2)
      (-((θ+e.sign*X w):ℂ)*Complex.I-(-((θ+e.sign*X v):ℂ)*Complex.I)) := by
  have h := hX hv hw hvw
  have hd : 0<X w-X v := sub_pos.2 h
  cases e
  · have he : -((θ+Side.left.sign*X w):ℂ)*Complex.I-
        (-((θ+Side.left.sign*X v):ℂ)*Complex.I)=((X w-X v):ℂ)*Complex.I := by
      simp only [Side.sign,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
      push_cast
      ring
    rw [he]
    have hArg := N4_2.argOf_arg (mul_ne_zero (Complex.ofReal_ne_zero.2 hd.ne') Complex.I_ne_zero)
    rw [Complex.arg_real_mul _ hd,Complex.arg_I] at hArg
    simpa [Side.sign] using hArg
  · have he : -((θ+Side.right.sign*X w):ℂ)*Complex.I-
        (-((θ+Side.right.sign*X v):ℂ)*Complex.I)=((X w-X v):ℂ)*(-Complex.I) := by
      simp only [Side.sign,one_mul,Complex.ofReal_add,Complex.ofReal_sub]
      ring
    rw [he]
    have hArg := N4_2.argOf_arg (mul_ne_zero (Complex.ofReal_ne_zero.2 hd.ne') (neg_ne_zero.2 Complex.I_ne_zero))
    rw [Complex.arg_real_mul _ hd,Complex.arg_neg_I] at hArg
    simpa [Side.sign] using hArg

/-- Exact exterior pair phase along the actual closed original
Jordan traversal. Retain both endpoint access clocks and the same
absolute deck of the normalized original log. -/
theorem actual_closure_secants {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) (e : Side)
    {x : ℝ→ℝ} (hxc : ContinuousOn x (Ioo u s))
    (hX : BijOn x (Ioo u s) (Ioo 0 fullTurn)) (hM : StrictMonoOn x (Ioo u s))
    (hRead : ∀ v∈Ioo u s,pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x v))))
    {ell : ℝ→ℂ} (hell : ContinuousOn ell (Icc u s))
    (hExp : ∀ v∈Icc u s,Complex.exp (ell v)=a.η v)
    {A : ℝ→ℝ→ℝ} (hA : liftedSecants (Icc u s) ell A)
    {L : ℂ→ℂ→ℝ} (hL : PairLift RightHalf (Psi a s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢRightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase a s z) :
    ∃ X : ℝ→ℝ,∃ n j : ℤ,ContinuousOn X (Icc u s) ∧ StrictMonoOn X (Icc u s) ∧
      X u=0 ∧ X s=fullTurn ∧ EqOn X x (Ioo u s) ∧
      let W := fun v=>-((a.w s+e.sign*X v):ℂ)*Complex.I
      let g := fun z : ℂ=>(s:ℂ)+z+bdLog s (a.inv s) (cis (-z.im))
      let B := extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L)
      (∀ v∈Icc u s,ell v=g (W v)+(n:ℂ)*(2*Real.pi*Complex.I)) ∧
      ∀ v∈Icc u s,∀ w∈Icc u s,v<w→
        A v w=-(e.sign)*Real.pi/2+B (W v,W w)+j*fullTurn := by
  obtain ⟨X,n,hXc,hXm,hXu,hXs,hEq,hE⟩ := closure_closed_log_read hg hc e hxc hX hM hRead hell hExp
  let W := fun v=>-((a.w s+e.sign*X v):ℂ)*Complex.I
  let g := fun z : ℂ=>(s:ℂ)+z+bdLog s (a.inv s) (cis (-z.im))
  let c := (n:ℂ)*(2*Real.pi*Complex.I)
  have hWc : ContinuousOn W (Icc u s) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add (hXc.const_mul _))).neg.mul continuousOn_const
  have hW (v : ℝ) (_ : v∈Icc u s) : (W v).re=0 := by simp [W,Complex.mul_re]
  have hRead' (v : ℝ) (hv : v∈Icc u s) : ell v=g (W v)+c := by
    rw [hE v hv]
    have hIm : -(W v).im=a.w s+e.sign*X v := by simp [W,Complex.mul_im]
    simp only [g,c,hIm,W]
    ring
  have hLimit (z : ℂ) (hz : z.re=0) :
      Tendsto (Psi a s) (𝓝[RightHalf] z) (𝓝 (g z)) := by
    have he : -((-z.im):ℂ)*Complex.I=z := by
      apply Complex.ext <;> simp [hz,Complex.mul_re,Complex.mul_im]
    have h := closure_exterior_log_limit hg hc (-z.im)
    rw [he] at h
    convert h using 1
    dsimp [g]
    rw [←he]
    ring
  obtain ⟨j,hj⟩ := closure_angular_secants hc.1 ((hg.2.2.2 s le_rfl).2.1).1
    hL hLc hDiag hWc hW (fun _ hv _ hw hvw=>angular_clock_direction e hXm _ hv hw hvw)
    hA hRead' hLimit
  exact ⟨X,n,j,hXc,hXm,hXu,hXs,hEq,hRead',hj⟩

end IGBlueprint.Lib.N28_2

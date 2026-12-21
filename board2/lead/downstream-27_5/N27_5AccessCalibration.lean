import IGBlueprint.Lib.N27_5AccessFarPair

/-! Real secant equality at a genuine exposed log bank. The extended
pair lift and the actual carried past secant are compared at one
common far-right anchor, then through the whole surviving exterior. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5AccessCalibration
open N27_5LogExterior N27_5LogExteriorBounds N27_5BoundaryPairLift N27_5AccessFarPair
open N27_5AccessSecantLimit

/-- The joint limit of the normalized pair lift at a first genuine
access is principally calibrated at a sufficiently far-right second
point on its horizontal ray. -/
theorem access_far_principal {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {L : ℂ→ℂ→ℝ}
    (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase e s z)
    {x v : ℂ} (hx : x.re=0) (hxt : Tendsto (Psi e s) (𝓝[RightHalf] x) (𝓝 v))
    (havoid : ∀ y∈RightHalf,Psi e s y≠v) :
    ∀ᶠ t : ℝ in atTop,
      extendFrom (RightHalf×ˢ RightHalf) (Function.uncurry L) (x,x+(t:ℂ))=
        Complex.arg ((Psi e s (x+(t:ℂ))-v)/(t:ℂ)) := by
  have hxcl := right_boundary_mem_closure hx
  obtain ⟨M,hM,hB⟩ := Psi_error_bound hf (by norm_num : 0<(1:ℝ))
  filter_upwards [far_pair_principal_near_access hf hL hLc hDiag hx hxt,
    eventually_gt_atTop (max 1 (v.re+M-s+1))] with t he ht
  let y := x+(t:ℂ)
  have hyr : y.re=t := by simp [y,hx]
  have ht1 : 1≤t := (le_max_left _ _).trans ht.le
  have hty : 0<t := one_pos.trans_le ht1
  have hy : y∈RightHalf := by change 0<y.re;rw [hyr];exact hty
  have hxy : x≠y := fun hh=>by rw [←hh,hx] at hyr;linarith
  have hvy : v≠Psi e s y := (havoid y hy).symm
  have hqt : Tendsto (fun z=>dslope (Psi e s) z y) (𝓝[RightHalf] x)
      (𝓝 ((Psi e s y-v)/(y-x))) := by
    have hd := tendsto_const_nhds.sub (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=RightHalf) (a:=x)))
    refine ((tendsto_const_nhds.sub hxt).div hd (sub_ne_zero.2 hxy.symm)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds ((isOpen_ne.mem_nhds hxy))] with z hz
    simp [dslope_of_ne _ hz.symm,slope_def_field]
  have hright : 0<(Psi e s y-v).re := by
    have h := (abs_re_le_norm (Psi e s y-((s:ℂ)+y))).trans (hB y (by rw [hyr];exact ht1))
    rw [Complex.sub_re,Complex.add_re,Complex.ofReal_re,hyr,abs_le] at h
    rw [Complex.sub_re]
    linarith [h.1,le_max_right 1 (v.re+M-s+1)]
  have hyx : y-x=(t:ℂ) := by unfold y;ring
  have hqright : 0<((Psi e s y-v)/(y-x)).re := by
    rw [hyx,Complex.div_ofReal_re]
    exact div_pos hright hty
  have harglim := (Complex.continuousAt_arg (show (Psi e s y-v)/(y-x)∈slitPlane from Or.inl hqright)).tendsto.comp hqt
  have hLlim := harglim.congr' (he.mono fun z hz=>hz.symm)
  obtain ⟨B,hBarg,hBt⟩ := pair_limit hf hL hLc hDiag hxcl (subset_closure hy) hxy hvy hxt
    ((differentiableOn_Psi hf y hy).continuousWithinAt.tendsto)
  have hprod : Tendsto (fun z : ℂ=>(z,y)) (𝓝[RightHalf] x) (𝓝[RightHalf×ˢ RightHalf] (x,y)) := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_id.prodMk (tendsto_const_nhdsWithin hy)
  haveI : NeBot (𝓝[RightHalf] x) := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  have hEq := tendsto_nhds_unique (hBt.comp hprod) hLlim
  have hcl : (x,y)∈closure (RightHalf×ˢ RightHalf) := by rw [closure_prod_eq];exact ⟨hxcl,subset_closure hy⟩
  change extendFrom (RightHalf×ˢ RightHalf) (Function.uncurry L) (x,y)=_
  rw [extendFrom_eq hcl hBt,hEq,hyx]

/-- Actual past secants and the normalized access divided differences
have the same real branch on the whole surviving exterior. -/
theorem past_secant_through_access {e : PlaneRay} {s u : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {ell : ℝ→ℂ} (hu : u≤s)
    (hc : ContinuousOn ell (Iic s)) (hPast : ∀ v≤s,Complex.exp (ell v)∈e.trace s)
    (hB : ∃ B : ℝ,∀ v≤s,(ell v).re≤B)
    {A : ℝ→ℂ→ℝ} (hAc : ContinuousOn (Function.uncurry A) (Iic s×ˢ RightHalf))
    (hA : ∀ u≤s,∀ w∈RightHalf,ArgOf (A u w) (Psi e s w-ell u))
    (hn : ∀ w∈RightHalf,∀ᶠ v in atBot,A v w=Complex.arg (Psi e s w-ell v))
    {L : ℂ→ℂ→ℝ} (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase e s z)
    {x : ℂ} (hx : x.re=0) (hxt : Tendsto (Psi e s) (𝓝[RightHalf] x) (𝓝 (ell u))) :
    ∀ y∈RightHalf,A u y=Complex.arg (y-x)+
      extendFrom (RightHalf×ˢ RightHalf) (Function.uncurry L) (x,y) := by
  let D := RightHalf×ˢ RightHalf
  let B (y : ℂ) := extendFrom D (Function.uncurry L) (x,y)
  have hAvoid (y : ℂ) (hy : y∈RightHalf) : Psi e s y≠ell u := sub_ne_zero.1 (N27_5PastSecants.past_ne_exterior hf hPast hu hy)
  have hBank := continuous_first_access_lift hf hL hLc hDiag hx hxt hAvoid
  have hArgC : ContinuousOn (fun y=>Complex.arg (y-x)) RightHalf :=
    Complex.continuousOn_arg.comp (continuous_id.sub continuous_const).continuousOn (fun y hy=>Or.inl (by
      change 0<(y-x).re;rw [Complex.sub_re,hx,sub_zero];exact hy))
  have hAc' := hAc.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy=>⟨hu,hy⟩)
  have hRightArg (y : ℂ) (hy : y∈RightHalf) : ArgOf (Complex.arg (y-x)) (y-x) :=
    N4_2.argOf_arg (sub_ne_zero.2 (fun he=>by have hp : 0<y.re:=hy;rw [he,hx] at hp;exact lt_irrefl _ hp))
  have hArg (y : ℂ) (hy : y∈RightHalf) : ArgOf (Complex.arg (y-x)+B y) (Psi e s y-ell u) := by
    have hh := N4_5X.argOf_mul (hRightArg y hy) (hBank.2 y hy)
    rwa [mul_comm (y-x),div_mul_cancel₀ _ (hRightArg y hy).1] at hh
  obtain ⟨C,hC⟩ := hB
  obtain ⟨M,hM,hBound⟩ := Psi_error_bound hf (by norm_num : 0<(1:ℝ))
  obtain ⟨t,ht,hBt⟩ := ((eventually_gt_atTop (max 1 (C+M-s+1))).and
    (access_far_principal hf hL hLc hDiag hx hxt hAvoid)).exists
  let y := x+(t:ℂ)
  have ht1 : 1≤t := (le_max_left _ _).trans ht.le
  have htp : 0<t := one_pos.trans_le ht1
  have hyr : y.re=t := by simp [y,hx]
  have hy : y∈RightHalf := by change 0<y.re;rw [hyr];exact htp
  have hright (r : ℝ) (hr : r≤s) : (ell r).re<(Psi e s y).re := by
    have h := (abs_re_le_norm (Psi e s y-((s:ℂ)+y))).trans (hBound y (by rw [hyr];exact ht1))
    rw [Complex.sub_re,Complex.add_re,Complex.ofReal_re,hyr,abs_le] at h
    linarith [h.1,hC r hr,le_max_right 1 (C+M-s+1)]
  have hAt := past_right_principal hc hAc hA hn hy hright u hu
  have hyx : y-x=(t:ℂ) := by unfold y;ring
  have hAnchor : A u y=Complex.arg (y-x)+B y := by
    rw [hAt,hyx,Complex.arg_ofReal_of_nonneg htp.le,zero_add]
    change Complex.arg (Psi e s y-ell u)=extendFrom D (Function.uncurry L) (x,y)
    rw [hBt]
    have he : (Psi e s y-ell u)/(t:ℂ)=((t⁻¹:ℝ):ℂ)*(Psi e s y-ell u) := by
      rw [Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
    rw [he,Complex.arg_real_mul _ (inv_pos.2 htp)]
  exact fun w hw=>N5_3LiftBase.arg_lifts_eqOn convex_rightHalf.isPreconnected hAc'
    (hArgC.add hBank.1) (hA u hu) hArg hy hAnchor hw

end IGBlueprint.Lib.N27_5AccessCalibration

#print axioms IGBlueprint.Lib.N27_5AccessCalibration.access_far_principal
#print axioms IGBlueprint.Lib.N27_5AccessCalibration.past_secant_through_access

import IGBlueprint.Lib.N27_5BoundaryPairLift

/-! A genuine accessible first endpoint has the same principal
normalization at right infinity as an interior endpoint. The local
continuity at that access supplies the only extra uniform bound. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5AccessFarPair
open N27_5LogExterior N27_5LogExteriorBounds N27_5LogPairNormalization N4_1
open N27_5BoundaryPairLift

/-- The affine error is bounded on a whole thin horizontal strip to
the right of a genuine access, including points arbitrarily close to
the access. -/
theorem strip_error_bound {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {x v : ℂ}
    (hx : x.re=0) (ht : Tendsto (Psi e s) (𝓝[RightHalf] x) (𝓝 v)) :
    ∃ r M : ℝ,0<r ∧ 0≤M ∧ ∀ a∈RightHalf,|a.im-x.im|≤r→
      ‖Psi e s a-((s:ℂ)+a)‖≤M := by
  obtain ⟨δ,hδ,hsmall⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht 1 one_pos
  let r := δ/4
  have hr : 0<r := by dsimp [r];positivity
  obtain ⟨M,hM,hbig⟩ := Psi_error_bound hf hr
  let M' := 1+‖v‖+|s|+δ+‖x‖
  refine ⟨r,max M M',hr,hM.trans (le_max_left _ _),fun a ha hIm=>?_⟩
  by_cases hre : r≤a.re
  · exact (hbig a hre).trans (le_max_left _ _)
  · have ha0 : 0<a.re := ha
    have hdist : ‖a-x‖<δ := by
      have h := Complex.norm_le_abs_re_add_abs_im (a-x)
      rw [Complex.sub_re,Complex.sub_im,hx,sub_zero,abs_of_pos ha0] at h
      dsimp [r] at hIm hre
      linarith
    have hq := hsmall a ha (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at hq
    have h1 : ‖Psi e s a‖≤1+‖v‖ := by
      have h := norm_add_le (Psi e s a-v) v
      rw [sub_add_cancel] at h
      linarith
    have h2 : ‖a‖≤δ+‖x‖ := by
      have h := norm_add_le (a-x) x
      rw [sub_add_cancel] at h
      linarith
    have h3 := norm_sub_le (Psi e s a) ((s:ℂ)+a)
    have h4 := norm_add_le (s:ℂ) a
    rw [Complex.norm_real,Real.norm_eq_abs] at h4
    apply le_trans _ (le_max_right M M')
    dsimp [M']
    linarith

/-- The real normalized pair on the interior agrees with the principal
branch near the first access whenever the second endpoint is far right
on the horizontal line of that access. -/
theorem far_pair_principal_near_access {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {L : ℂ→ℂ→ℝ}
    (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase e s z)
    {x v : ℂ} (hx : x.re=0) (hxt : Tendsto (Psi e s) (𝓝[RightHalf] x) (𝓝 v)) :
    ∀ᶠ t : ℝ in atTop,∀ᶠ z in 𝓝[RightHalf] x,
      L z (x+(t:ℂ))=Complex.arg (dslope (Psi e s) z (x+(t:ℂ))) := by
  obtain ⟨r,M,hr,hM,hstrip⟩ := strip_error_bound hf hx hxt
  obtain ⟨R,hR,huniform⟩ := dslope_Psi_uniform hf (by norm_num : 0<(1/2:ℝ))
  have hph := (phase_horizontal hf x).eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)
  filter_upwards [eventually_gt_atTop (R+4*M+1),hph] with t ht hphase
  let w := x+(t:ℂ)
  have hwr : w.re=t := by simp [w,hx]
  have hwi : w.im=x.im := by simp [w]
  have hw : w∈RightHalf := by change 0<w.re;rw [hwr];linarith
  have hwR : R≤w.re := by rw [hwr];linarith
  have hwI : |w.im-x.im|≤r := by rw [hwi,sub_self,abs_zero];exact hr.le
  filter_upwards [self_mem_nhdsWithin (s:=RightHalf) (a:=x),nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr)] with z hz hzb
  have hzI : |z.im-x.im|≤r := by
    have hi := abs_im_le_norm (z-x)
    rw [Complex.sub_im] at hi
    rw [mem_ball,dist_eq_norm] at hzb
    exact hi.trans hzb.le
  have hclose (q : ℝ) (hq : q∈Icc (0:ℝ) 1) : ‖dslope (Psi e s) w (along z w q)-1‖≤1/2 := by
    let a := along z w q
    have ha : a∈RightHalf := along_mem convex_rightHalf hz hw hq
    have haI : |a.im-x.im|≤r := by
      have he : a.im-x.im=(1-q)*(z.im-x.im) := by
        unfold a along
        simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,hwi,mul_zero,add_zero]
        ring
      rw [he,abs_mul,abs_of_nonneg (sub_nonneg.2 hq.2)]
      calc
        _ ≤ 1*|z.im-x.im| := mul_le_mul_of_nonneg_right (by linarith [hq.1]) (abs_nonneg _)
        _ ≤ r := by simpa using hzI
    by_cases h : R≤a.re
    · exact huniform w a hwR h
    · have hRa : a.re<R := lt_of_not_ge h
      have hsep : 4*M+1<w.re-a.re := by rw [hwr];linarith
      have hnorm : 4*M+1<‖a-w‖ := by
        have hh := Complex.abs_re_le_norm (a-w)
        rw [Complex.sub_re,abs_of_neg (by linarith : a.re-w.re<0)] at hh
        linarith
      have hne : a≠w := fun he=>by rw [he,sub_self,norm_zero] at hnorm;linarith
      have he : dslope (Psi e s) w a-1=
          ((Psi e s a-((s:ℂ)+a))-(Psi e s w-((s:ℂ)+w)))/(a-w) := by
        rw [dslope_of_ne _ hne,slope_def_field]
        field_simp [sub_ne_zero.2 hne] <;> ring
      change ‖dslope (Psi e s) w a-1‖≤1/2
      rw [he,norm_div]
      apply (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))).2
      have hb := (norm_sub_le _ _).trans (add_le_add (hstrip a ha haI) (hstrip w hw hwI))
      linarith
  have hdiag : phase e s w=Complex.arg (deriv (Psi e s) w) := by
    rw [deriv_Psi_exp hf hw,Complex.arg_exp]
    change phase e s w=toIocMod Real.two_pi_pos (-π) (phase e s w)
    symm
    exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨hphase.1,by linarith [hphase.2]⟩
  exact pair_principal_of_segment hf hL hLc hDiag hz hw hdiag (fun q hq=>re_pos_of_close_one (hclose q hq))

end IGBlueprint.Lib.N27_5AccessFarPair

#print axioms IGBlueprint.Lib.N27_5AccessFarPair.strip_error_bound
#print axioms IGBlueprint.Lib.N27_5AccessFarPair.far_pair_principal_near_access

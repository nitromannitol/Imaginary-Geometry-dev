import IGBlueprint.Lib.N27_5LogExteriorBounds

/-! The real divided-difference lift of the log inverse is fixed by its
actual diagonal. A sufficiently far right second endpoint forces the
principal branch even when the first endpoint stays in a fixed compact
part of the log half-plane. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5LogPairNormalization
open N27_5LogExterior N27_5LogExteriorBounds N4_1

/-- A divided difference within one half of one has positive real part. -/
theorem re_pos_of_close_one {z : ℂ} (h : ‖z-1‖≤1/2) : 0<z.re := by
  have ha := (Complex.abs_re_le_norm (z-1)).trans h
  rw [Complex.sub_re,Complex.one_re,abs_le] at ha
  linarith [ha.1]

/-- If the divided differences on the segment to a fixed endpoint all
have positive real part, the actual real lift follows the principal
branch from its specified diagonal. -/
theorem pair_principal_of_segment {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {L : ℂ→ℂ→ℝ}
    (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ w∈RightHalf,L w w=phase e s w)
    {u v : ℂ} (hu : u∈RightHalf) (hv : v∈RightHalf)
    (hphase : phase e s v=Complex.arg (deriv (Psi e s) v))
    (hpos : ∀ t∈Icc (0:ℝ) 1,0<(dslope (Psi e s) v (along u v t)).re) :
    L u v=Complex.arg (dslope (Psi e s) u v) := by
  let p := along u v
  have hp : Continuous p := by unfold p along;fun_prop
  have hpU : MapsTo p (Icc (0:ℝ) 1) RightHalf := fun t ht=>along_mem convex_rightHalf hu hv ht
  let B (t : ℝ) := dslope (Psi e s) v (p t)
  have hB : ContinuousOn B (Icc (0:ℝ) 1) :=
    (N27_5GateLift.continuousOn_dslope_pair isOpen_rightHalf convex_rightHalf (differentiableOn_Psi hf)).comp
      (continuous_const.prodMk hp).continuousOn (fun t ht=>⟨hv,hpU ht⟩)
  have hBc : ContinuousOn (fun t=>Complex.arg (B t)) (Icc (0:ℝ) 1) :=
    Complex.continuousOn_arg.comp hB (fun t ht=>Or.inl (hpos t ht))
  have hA : ContinuousOn (fun t=>L v (p t)) (Icc (0:ℝ) 1) :=
    hLc.comp (continuous_const.prodMk hp).continuousOn (fun t ht=>⟨hv,hpU ht⟩)
  have harg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ArgOf (L v (p t)) (B t) := by
    change ArgOf (L v (p t)) (dslope (Psi e s) v (p t))
    by_cases he : p t=v
    · rw [he,hDiag v hv,dslope_same]
      exact (phase_lift hf).2 v hv
    · have h := (hL.2 v hv (p t) (hpU ht) he.symm).1
      simpa [dslope_of_ne _ he,slope_def_field] using h
  have harg' (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ArgOf (Complex.arg (B t)) (B t) :=
    N4_2.argOf_arg (fun he=>by have h := hpos t ht;change 0<(B t).re at h;rw [he,Complex.zero_re] at h;exact lt_irrefl _ h)
  have hp1 : p 1=v := by unfold p along;push_cast;ring
  have hp0 : p 0=u := by simp [p,along]
  have hanchor : L v (p 1)=Complex.arg (B 1) := by
    rw [hp1,hDiag v hv,hphase]
    dsimp only [B]
    rw [hp1,dslope_same]
  have he := N5_3LiftBase.arg_lifts_eqOn isPreconnected_Icc hA hBc harg harg'
    (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) hanchor 0 ⟨le_rfl,zero_le_one⟩
  change L v (p 0)=Complex.arg (dslope (Psi e s) v (p 0)) at he
  rw [hp0,N27_5GateLift.dslope_pair_symm] at he
  by_cases huv : u=v
  · subst v;exact he
  · rw [(hL.2 v hv u hu huv.symm).2] at he
    exact he

/-- For each fixed log point and each horizontal direction the real
normalized divided-difference lift eventually equals the principal
argument when its second endpoint moves to right infinity. -/
theorem far_pair_principal {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {L : ℂ→ℂ→ℝ}
    (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ w∈RightHalf,L w w=phase e s w)
    {u : ℂ} (hu : u∈RightHalf) (w : ℂ) :
    ∀ᶠ t : ℝ in atTop,L u (w+(t:ℂ))=Complex.arg (dslope (Psi e s) u (w+(t:ℂ))) := by
  have hur : 0<u.re := hu
  obtain ⟨M,hM,hbound⟩ := Psi_error_bound hf hur
  obtain ⟨R,hR,huniform⟩ := dslope_Psi_uniform hf (by norm_num : 0<(1/2:ℝ))
  let N := max R u.re+4*M+1-w.re
  have hPhase := (phase_horizontal hf w).eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)
  filter_upwards [eventually_gt_atTop N,hPhase] with t ht hph
  let v := w+(t:ℂ)
  have hvr : max R u.re+4*M+1<v.re := by
    change max R u.re+4*M+1-w.re<t at ht
    change max R u.re+4*M+1<(w+(t:ℂ)).re
    rw [Complex.add_re,Complex.ofReal_re]
    linarith
  have hvu : u.re≤v.re := by linarith [le_max_right R u.re]
  have hvR : R≤v.re := by linarith [le_max_left R u.re]
  have hv : v∈RightHalf := hur.trans_le hvu
  have hp (q : ℝ) (hq : q∈Icc (0:ℝ) 1) : u.re≤(along u v q).re :=
    along_mem (convex_halfSpace_re_ge u.re) (le_rfl) hvu hq
  have hclose (q : ℝ) (hq : q∈Icc (0:ℝ) 1) : ‖dslope (Psi e s) v (along u v q)-1‖≤1/2 := by
    let a := along u v q
    have ha := hp q hq
    by_cases h : R≤a.re
    · exact huniform v a hvR h
    · have hRa : a.re<R := lt_of_not_ge h
      have hsep : 4*M+1<v.re-a.re := by linarith [le_max_left R u.re]
      have hnorm : 4*M+1<‖a-v‖ := by
        have habs := Complex.abs_re_le_norm (a-v)
        rw [Complex.sub_re,abs_of_neg (by linarith : a.re-v.re<0)] at habs
        linarith
      have hne : a≠v := fun he=>by rw [he,sub_self,norm_zero] at hnorm;linarith
      have he : dslope (Psi e s) v a-1=
          ((Psi e s a-((s:ℂ)+a))-(Psi e s v-((s:ℂ)+v)))/(a-v) := by
        rw [dslope_of_ne _ hne,slope_def_field]
        field_simp [sub_ne_zero.2 hne] <;> ring
      change ‖dslope (Psi e s) v a-1‖≤1/2
      rw [he,norm_div]
      apply (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))).2
      have hb := (norm_sub_le _ _).trans (add_le_add (hbound a ha) (hbound v hvu))
      linarith
  have hdiag : phase e s v=Complex.arg (deriv (Psi e s) v) := by
    rw [deriv_Psi_exp hf hv,Complex.arg_exp]
    change phase e s v=toIocMod Real.two_pi_pos (-π) (phase e s v)
    symm
    apply (toIocMod_eq_self Real.two_pi_pos).2
    exact ⟨hph.1,by linarith [hph.2]⟩
  exact pair_principal_of_segment hf hL hLc hDiag hu hv hdiag (fun q hq=>re_pos_of_close_one (hclose q hq))

/-- The actual lifted divided-difference argument tends to zero for
one fixed point and a second point tending horizontally right. -/
theorem far_pair_tendsto_zero {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {L : ℂ→ℂ→ℝ}
    (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ w∈RightHalf,L w w=phase e s w)
    {u : ℂ} (hu : u∈RightHalf) (w : ℂ) :
    Tendsto (fun t : ℝ=>L u (w+(t:ℂ))) atTop (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := Psi_error_bound hf (show 0<u.re from hu)
  have hquot : Tendsto (fun t : ℝ=>dslope (Psi e s) u (w+(t:ℂ))) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [eventually_gt_atTop (u.re+2*M/ε+1-w.re)] with t ht
    let v := w+(t:ℂ)
    have hv : u.re+2*M/ε+1<v.re := by
      change u.re+2*M/ε+1-w.re<t at ht
      change u.re+2*M/ε+1<(w+(t:ℂ)).re
      rw [Complex.add_re,Complex.ofReal_re]
      linarith
    have hMε : 0≤2*M/ε := div_nonneg (by positivity) hε.le
    have hvr : u.re≤v.re := by linarith
    have hdist : 2*M/ε<‖v-u‖ := by
      have h := Complex.abs_re_le_norm (v-u)
      rw [Complex.sub_re,abs_of_nonneg (sub_nonneg.2 hvr)] at h
      linarith
    have hne : v≠u := fun he=>by rw [he,sub_self,norm_zero] at hdist;linarith
    change dist (dslope (Psi e s) u v) 1<ε
    rw [dist_eq_norm]
    have he : dslope (Psi e s) u v-1=
      ((Psi e s v-((s:ℂ)+v))-(Psi e s u-((s:ℂ)+u)))/(v-u) := by
      rw [dslope_of_ne _ hne,slope_def_field]
      field_simp [sub_ne_zero.2 hne] <;> ring
    rw [he,norm_div]
    apply (div_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))).2
    have hb := (norm_sub_le _ _).trans (add_le_add (hbound v hvr) (hbound u le_rfl))
    have hsep := (div_lt_iff₀ hε).1 hdist
    linarith
  have h := (Complex.continuousAt_arg (show (1:ℂ)∈Complex.slitPlane from Or.inl (by norm_num))).tendsto.comp hquot
  rw [Complex.arg_one] at h
  exact h.congr' ((far_pair_principal hf hL hLc hDiag hu w).mono (fun _ he=>he.symm))

end IGBlueprint.Lib.N27_5LogPairNormalization

#print axioms IGBlueprint.Lib.N27_5LogPairNormalization.pair_principal_of_segment
#print axioms IGBlueprint.Lib.N27_5LogPairNormalization.far_pair_principal

#print axioms IGBlueprint.Lib.N27_5LogPairNormalization.far_pair_tendsto_zero

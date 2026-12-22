import IGBlueprint.Lib.N24_3RelativeLogChain
import IGBlueprint.Lib.N29_1ArgExp

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N29_1

/-- The two relative logarithms and the inverse-chart argument have a
combined phase depending only on the regular reciprocal transition.
This equality holds throughout the collar, before taking any boundary
limit of the individual physical factors. -/
theorem relative_combined_phase {Q L : ℂ} {a C : ℝ} (hC : 0<C)
    {z w v f d : ℂ} (hz : z≠0) (hw : w≠0) (hv : v≠0) (hf : f≠0) (hd : d≠0)
    (harg : ArgOf a f⁻¹)
    (hQ : Complex.exp Q=(C:ℂ)*v*(w/z))
    (hL : Complex.exp L=(C:ℂ)*v^2*d/f) :
    ArgOf (2*Q.im-L.im+a) ((w/z)^2/d) := by
  let E := Q+Q-L+(a:ℂ)*Complex.I
  have hfa : f*cis a=(‖f‖:ℂ) := by
    have he := harg.2
    rw [norm_inv,Complex.ofReal_inv] at he
    have hn : (‖f‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.2 hf).ne'
    have h := congrArg (fun x : ℂ=>x*f*(‖f‖:ℂ)) he
    calc
      f*cis a=(((‖f‖:ℂ)⁻¹*cis a)*f*(‖f‖:ℂ)) := by field_simp [hn]
      _=f⁻¹*f*(‖f‖:ℂ) := h.symm
      _=_ := by rw [inv_mul_cancel₀ hf,one_mul]

  have he : Complex.exp E=((C*‖f‖:ℝ):ℂ)*((w/z)^2/d) := by
    dsimp [E]
    rw [Complex.exp_add,Complex.exp_sub,Complex.exp_add,hQ,hL]
    change ((C:ℂ)*v*(w/z)*((C:ℂ)*v*(w/z))/((C:ℂ)*v^2*d/f))*cis a=_
    rw [show ((C:ℂ)*v*(w/z)*((C:ℂ)*v*(w/z))/((C:ℂ)*v^2*d/f))*cis a=
        (C:ℂ)*(f*cis a)*((w/z)^2/d) by
      field_simp [Complex.ofReal_ne_zero.mpr hC.ne',hz,hw,hv,hf,hd] <;> ring,hfa]
    push_cast
    rfl
  have hpos : 0<C*‖f‖ := mul_pos hC (norm_pos_iff.2 hf)
  have hArg := (argOf_exp_im E).2
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,Complex.ofReal_mul] at hArg
  have hIm : E.im=2*Q.im-L.im+a := by simp [E,Complex.mul_im];ring
  rw [hIm] at hArg
  refine ⟨div_ne_zero (pow_ne_zero 2 (div_ne_zero hw hz)) hd,?_⟩
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') (by
    simpa only [Complex.ofReal_mul,mul_assoc] using hArg)

/-- A continuous absolute argument on the inner half-ball extends as
a harmonic argument across the circle whenever its underlying phase
has a nonzero holomorphic extension. The actual real branch is fixed
at an interior point. -/
theorem absolute_arg_local_extension {q : ℂ} (hq : ‖q‖=1) {r : ℝ} (hr : 0< r)
    {E : ℂ→ℂ} {b : ℂ→ℝ} (hE : DifferentiableOn ℂ E (ball q r)) (hE0 : E q≠0)
    (hb : ContinuousOn b (D∩ball q r)) (hArg : ∀ z∈D∩ball q r,ArgOf (b z) (E z)) :
    ∃ δ>0,δ≤ r ∧ ∃ M : ℂ→ℝ,InnerProductSpace.HarmonicOnNhd M (ball q δ) ∧
      EqOn M b (D∩ball q δ) := by
  have hC := ((hE.differentiableAt (ball_mem_nhds _ hr)).continuousAt.div_const (E q))
  have hSlit : E q/E q∈Complex.slitPlane := by rw [div_self hE0];exact Complex.one_mem_slitPlane
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.1 ((hC.eventually (Complex.isOpen_slitPlane.mem_nhds hSlit)).and
    (ball_mem_nhds q hr))
  let R := min δ r
  have hR : 0<R := lt_min hδ hr
  have hB : ball q R⊆ball q r := ball_subset_ball (min_le_right _ _)
  have hlog (z : ℂ) (hz : z∈ball q R) : E z/E q∈Complex.slitPlane := (hδsub (ball_subset_ball (min_le_left _ _) hz)).1
  let A := ball q R
  let W := D∩A
  let Z := fun z=>Complex.log (E z/E q)
  have hZd : DifferentiableOn ℂ Z A := ((hE.mono hB).div_const _).clog hlog
  have hqcl : q∈closure D := by rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball (0:ℂ) one_ne_zero];exact mem_closedBall_zero_iff.2 hq.le
  obtain ⟨w,hwA,hwD⟩ := mem_closure_iff_nhds.1 hqcl A (ball_mem_nhds _ hR)
  have hwW : w∈W := ⟨hwD,hwA⟩
  let M := fun z=>b w-(Z w).im+(Z z).im
  have hMc : ContinuousOn M A := continuousOn_const.add (Complex.continuous_im.comp_continuousOn hZd.continuousOn)
  have hM : InnerProductSpace.HarmonicOnNhd M A := fun z hz=>
    (InnerProductSpace.harmonicAt_const _).add ((hZd.analyticOnNhd isOpen_ball z hz).harmonicAt_im)
  have hW : W⊆D∩ball q r := inter_subset_inter_right _ hB
  have hZA (z : ℂ) (hz : z∈W) : ArgOf (Z z).im (E z/E q) := by
    have hne := div_ne_zero (hArg z (hW hz)).1 hE0
    simpa [Z,Complex.exp_log hne] using argOf_exp_im (Z z)
  have hphaseBase (z : ℂ) (hz : z∈W) : cis (b z)=(E q/(‖E q‖:ℂ))*cis (Z z).im := by
    have h1 := (hArg z (hW hz)).2
    have h2 := (hZA z hz).2
    have hn := Complex.ofReal_ne_zero.mpr (norm_pos_iff.2 (hArg z (hW hz)).1).ne'
    have hq' := Complex.ofReal_ne_zero.mpr (norm_pos_iff.2 hE0).ne'
    rw [norm_div,Complex.ofReal_div] at h2
    have h3 := congrArg (fun a : ℂ=>a*E q) h2
    have h4 : E z=(‖E z‖:ℂ)/(‖E q‖:ℂ)*cis (Z z).im*E q := by
      simpa only [div_mul_cancel₀ _ hE0] using h3
    apply mul_left_cancel₀ hn
    refine h1.symm.trans (h4.trans ?_)
    ring
  have hphase (z : ℂ) (hz : z∈W) : cis (M z)=cis (b z) := by
    dsimp [M]
    rw [N21_2.cis_add,sub_eq_add_neg,N21_2.cis_add,SW.cis_neg,hphaseBase w hwW,hphaseBase z hz]
    have hcn : cis (Z w).im≠0 := Complex.exp_ne_zero _
    field_simp [hcn]
  haveI : PreconnectedSpace W := Subtype.preconnectedSpace
    (s:=W) ((convex_ball (0:ℂ) 1).inter (convex_ball q R)).isPreconnected
  let f (z : W) : ℂ := (M z:ℂ)*Complex.I
  let g (z : W) : ℂ := (b z:ℂ)*Complex.I
  have hf : Continuous f := ((Complex.continuous_ofReal.comp_continuousOn (hMc.mono inter_subset_right)).mul continuousOn_const).domRestrict
  have hg : Continuous g := ((Complex.continuous_ofReal.comp_continuousOn (hb.mono hW)).mul continuousOn_const).domRestrict
  have he : f=g := Complex.isCoveringMap_exp.eq_of_comp_eq hf hg
    (funext fun z=>Subtype.ext (hphase z z.2)) ⟨w,hwW⟩ (by simp [f,g,M])
  refine ⟨R,hR,min_le_right _ _,M,hM,fun z hz=>?_⟩
  have hh := congrArg Complex.im (congrFun he ⟨z,hz⟩)
  simpa [f,g,Complex.mul_im] using hh

end IGBlueprint.Lib.N24_3

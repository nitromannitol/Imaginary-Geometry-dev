import IGBlueprint.Lib.N5_3LiftEdge
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N25_6SameCutCalibrated

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N4_2 N5_3LiftBase N5_3LiftDivide

theorem argOf_eq_principal {a : ℝ} {z : ℂ} (h : ArgOf a z) (ha : a∈Ioc (-π) π) :
    Complex.arg z=a := by
  apply N5_3LiftEdge.eq_of_argOf_of_abs_sub_lt (argOf_arg h.1) h
  rw [abs_lt]
  exact ⟨by linarith [Complex.neg_pi_lt_arg z,ha.2],
    by linarith [Complex.arg_le_pi z,ha.1]⟩

/-- The principal arguments of two upper-half-plane secants differ by
the principal argument of their quotient, with the full turn fixed. -/
theorem upper_secant_arg_div {z w : ℂ} (hz : 0<z.im) (hw : 0<w.im) :
    Complex.arg (z/w)=Complex.arg z-Complex.arg w := by
  exact N4_2.arg_div_of_upper hz.le hw (fun h=>by simp [h] at hz)

/-- The lower-half-plane counterpart needed at the receiving end. -/
theorem lower_secant_arg_div {z w : ℂ} (hz : z.im<0) (hw : w.im<0) :
    Complex.arg (z/w)=Complex.arg z-Complex.arg w := by
  have h1 : Complex.arg z<0 := Complex.arg_neg_iff.2 hz
  have h2 : Complex.arg w<0 := Complex.arg_neg_iff.2 hw
  exact argOf_eq_principal (argOf_quotient (argOf_arg (fun h=>by simp [h] at hz))
    (argOf_arg (fun h=>by simp [h] at hw))) ⟨by linarith [Complex.neg_pi_lt_arg z],
      by linarith [Complex.neg_pi_lt_arg w]⟩

/-- The initial reciprocal-circle secant has a canonical absolute
argument. This does not require selecting a tube chart. -/
def launchSecantArg (W : ℝ) (p z : ℂ) :=
  W+π/2+Complex.arg ((z-p)/(I*p))

theorem launch_secant_upper {p z : ℂ} (hp : ‖p‖=1) (hz : ‖z‖<1) :
    0<((z-p)/(I*p)).im := by
  have hpne : p≠0 := norm_ne_zero_iff.1 (by rw [hp];norm_num)
  have hnorm : ‖z/p‖<1 := by rw [norm_div,hp,div_one];exact hz
  have hre := (Complex.re_le_norm (z/p)).trans_lt hnorm
  have he : (z-p)/(I*p)= -I*(z/p-1) := by field_simp [hpne,Complex.I_ne_zero];rw [Complex.I_sq];ring
  rw [he]
  simp [Complex.mul_im]
  linarith

theorem launch_secant_argOf {W : ℝ} {p z : ℂ} (hp : ArgOf W p) (hz : z≠p) :
    ArgOf (launchSecantArg W p z) (z-p) := by
  have hI : ArgOf (π/2) I := by
    rw [show π/2=Complex.arg I from Complex.arg_I.symm]
    exact argOf_arg Complex.I_ne_zero
  have hpI := N4_5X.argOf_mul hI hp
  have hn := div_ne_zero (sub_ne_zero.2 hz) hpI.1
  have h := N4_5X.argOf_mul hpI (argOf_arg hn)
  rw [mul_div_cancel₀ _ hpI.1] at h
  convert h using 1
  unfold launchSecantArg;ring

/-- The receiving derivative branch is read from the absolute
reciprocal secant argument and the principal physical receiving
secant. The difference remains well defined even for a spiralling
tail because the physical receiving collar is reflected. -/
theorem receiving_secant_limit {γ η : ℝ→ℂ} {P : ℂ→ℂ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγ1 : γ 1=1)
    (hγH : ∀ t∈Ioo 0 1,0<(γ t).im)
    (hηH : ∀ t∈Ioo 0 1,0<(η t).im)
    {U : Set ℂ} (hU : IsOpen U) (hP : DifferentiableOn ℂ P U)
    (h1U : (1:ℂ)∈U) (hη : ∀ t∈Icc 0 1,η t=P (γ t))
    {x : ℝ} (hη1 : η 1=(x:ℂ)) (hP' : 0<(deriv P 1).re) (hP'real : (deriv P 1).im=0)
    {d : ℝ×ℝ→ℝ} (hd : ContinuousOn d (Icc (0:ℝ) 1×ˢ Icc 0 1))
    {B : ℝ→ℝ}
    (hB : ∀ t∈Ioo 0 1,B t=d (1,t)+Complex.arg (1-γ t)) :
    Tendsto (fun t=>B t-Complex.arg ((x:ℂ)-η t)) (𝓝[<] 1) (𝓝 (d (1,1))) := by
  have hγT : Tendsto γ (𝓝[<] (1:ℝ)) (𝓝 (1:ℂ)) := by
    have hsub : 𝓝[<] (1:ℝ)≤𝓝[Icc (0:ℝ) 1] 1 :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset
        (Ioo_mem_nhdsLT zero_lt_one) fun v hv=>⟨hv.1.le,hv.2.le⟩))
    exact hγ1 ▸ ((hγ 1 (by norm_num)).tendsto.mono_left hsub)
  have hdd : Tendsto (fun t=>dd P 1 (γ t)) (𝓝[<] (1:ℝ)) (𝓝 (deriv P 1)) := by
    have h1 : (1:ℂ)∈U := h1U
    have hd := (continuousOn_dd hU hP).continuousAt (x:=((1:ℂ),(1:ℂ))) ((hU.prod hU).mem_nhds ⟨h1,h1⟩)
    simpa [dd,Function.comp_def] using hd.tendsto.comp (tendsto_const_nhds.prodMk_nhds hγT)
  have hargT : Tendsto (fun t=>Complex.arg (dd P 1 (γ t))) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have he : deriv P 1=(deriv P 1).re := Complex.ext rfl (by simpa using hP'real)
    have h0 : Complex.arg (deriv P 1)=0 := by rw [he,Complex.arg_ofReal_of_nonneg hP'.le]
    simpa [h0,Function.comp_def] using (Complex.continuousAt_arg (mem_slitPlane_iff.2 (Or.inl hP'))).tendsto.comp hdd
  have hdT : Tendsto (fun t=>d (1,t)) (𝓝[<] (1:ℝ)) (𝓝 (d (1,1))) := by
    have hc : ContinuousOn (fun t=>d (1,t)) (Icc (0:ℝ) 1) :=
      hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨by norm_num,ht⟩)
    exact (hc 1 (by norm_num)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset
        (Ioo_mem_nhdsLT zero_lt_one) fun v hv=>⟨hv.1.le,hv.2.le⟩)))
  have heq : (fun t=>B t-Complex.arg ((x:ℂ)-η t))=ᶠ[𝓝[<] (1:ℝ)]
      fun t=>d (1,t)-Complex.arg (dd P 1 (γ t)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hne : (1:ℂ)≠γ t := fun he=>by have h:=hγH t ht;rw [←he] at h;simpa using h
    have hdde : dd P 1 (γ t)=((x:ℂ)-η t)/(1-γ t) := by
      rw [dd,if_neg hne,←hγ1,←hη 1 (by norm_num),hη1,←hη t (Ioo_subset_Icc_self ht)]
    rw [hB t ht,hdde,lower_secant_arg_div (by simpa [Complex.sub_im] using neg_lt_zero.2 (hηH t ht))
      (by simpa [Complex.sub_im] using neg_lt_zero.2 (hγH t ht))]
    ring
  have hlim := hdT.sub hargT
  rw [sub_zero] at hlim
  exact hlim.congr' heq.symm

end IGBlueprint.Lib.N25_6

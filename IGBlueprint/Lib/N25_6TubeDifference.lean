import IGBlueprint.Lib.N25_6TargetBranch
import IGBlueprint.Lib.N25_6OpeningBranches

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- The lower target logarithm has its fixed global branch on the
closed half-plane. -/
def lowerTargetLog (a z : ℂ) := Complex.log (-I*(z-star a))

def tubeTargetDiff (a b : ℝ) (target : ℂ) (L : ℂ→ℂ) (z : ℂ) :=
  a*((L z).im+(lowerTargetLog target z).im)+
    b*Real.log (‖z-target‖/‖z-star target‖)

/-- The exact normalization constant shared with the existing round
opening calculation. -/
def openingMeanConstant (o : Opening) (q : ℝ) :=
  let g₁ := fun z : ℂ=>Complex.log (I*(z-o.z))-lowerTargetLog o.z z
  let g₂ := fun z : ℂ=>-2*lowerTargetLog o.z z
  o.a.strength q*(o.a.w-(g₁ 0).im)-chi q*(o.a.w+π/2-(g₂ 0).im)

/-- The arbitrary compact-cap mean difference is the identical
target correction, with the numerator argument continued on the
actual cap. The normalizing constant is exactly the round opening's
one because both branches are fixed at zero. -/
theorem windowTerm_targetDiff (o : Opening) (N : Nest) (hu : o.usable N) (q b : ℝ) :
    ∃ L : ℂ→ℂ,
      ContinuousOn L (closure (points N.outer.inside)) ∧
      DifferentiableOn ℂ L (points N.outer.inside) ∧
      (∀ z∈closure (points N.outer.inside),Complex.exp (L z)=I*(z-o.z)) ∧
      (∀ x∈N.outer.flat,L x=Complex.log (I*((x:ℂ)-o.z))) ∧
      ∀ z∈closure (points N.outer.inside),
        o.windowTerm N q b z - tubeTargetDiff (o.a.strength q) b o.z L z =
          -2*(o.a.strength q-chi q)*(lowerTargetLog o.z z).im+openingMeanConstant o q := by
  let K := closure (points N.outer.inside)
  have hN := hu.2.1
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have hz0 : o.z≠0 := fun he=>by simpa [he] using hz
  have hK : K⊆Hbar := cap_closure_Hbar hN.2.2.1
  obtain ⟨L,hLc,hLd,hLe,hLreal⟩ := cap_target_log hN.2.2.1 hz hu.2.2
  let M := lowerTargetLog o.z
  have hMr (z : ℂ) (hzK : z∈K) : 0<(-I*(z-star o.z)).re := by
    have him : 0≤z.im := hK hzK
    simp [Complex.mul_re];linarith
  have hMc : ContinuousOn M K := by
    intro z hz
    exact ContinuousAt.comp_continuousWithinAt (g:=Complex.log) (f:=fun w : ℂ=>-I*(w-star o.z)) (x:=z)
      (continuousAt_clog (Or.inl (hMr z hz)))
      (show Continuous (fun w : ℂ=>-I*(w-star o.z)) by fun_prop).continuousWithinAt
  have hden (z : ℂ) (hzK : z∈K) : z-star o.z≠0 := by
    intro h
    have hh := congrArg Complex.im h
    have him : 0≤z.im := hK hzK
    simp at hh
    linarith
  have hMe (z : ℂ) (hzK : z∈K) : Complex.exp (M z)= -I*(z-star o.z) :=
    Complex.exp_log (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hden z hzK))
  have h0 : (0:ℂ)∈K := by
    simpa using N4_1.cap_real_mem_closure hN.2.2.1
      (show (0:ℝ)∈N.outer.flat from ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩)
  have hL0 : L 0=Complex.log (I*(0-o.z)) := by
    simpa using hLreal 0 ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩
  let A (z : ℂ) := (o.a.w:ℂ)*I+(L z-M z)-(L 0-M 0)
  let B (z : ℂ) := (Real.log ‖deriv o.f 0‖:ℂ)+((o.a.w:ℂ)+(π:ℂ)/2)*I-2*(M z-M 0)
  have hAe (z : ℂ) (hzK : z∈K) : Complex.exp (A z)=o.f z := by
    unfold A
    rw [Complex.exp_sub,Complex.exp_add,Complex.exp_sub,Complex.exp_sub,
      hLe z hzK,hMe z hzK,hLe 0 h0,hMe 0 h0]
    unfold Opening.f Opening.poleImage cis
    field_simp [hz0,star_ne_zero.2 hz0,hden z hzK,Complex.I_ne_zero]
    <;> (try simp only [Complex.re_ofNat,Complex.im_ofNat]) <;> ring
  have hB0 : Complex.exp ((Real.log ‖deriv o.f 0‖:ℂ)+((o.a.w:ℂ)+(π:ℂ)/2)*I)=deriv o.f 0 := by
    obtain ⟨-,⟨L',-,hL'0,hL'e⟩⟩ := PlaneTurn.logsExist o.a.w 0 0 o.z o.R o.x hu.1.2.1 hu.1.2.2.1
    have h := hL'e 0 (Metric.mem_ball_self (by linarith [hu.1.2.1]))
    rw [hL'0] at h
    exact h
  have hBe (z : ℂ) (hzK : z∈K) : Complex.exp (B z)=deriv o.f z := by
    unfold B
    rw [Complex.exp_sub,hB0,show (2:ℂ)*(M z-M 0)=((2:ℕ):ℂ)*(M z-M 0) by norm_num,
      Complex.exp_nat_mul,Complex.exp_sub,hMe z hzK,hMe 0 h0]
    have hd0 := (PlaneTurn.hasDerivAt_f o.a.w 0 0 o.z o.R o.x (hden 0 h0)).deriv
    have hd := (PlaneTurn.hasDerivAt_f o.a.w 0 0 o.z o.R o.x (hden z hzK)).deriv
    change deriv o.f 0=_ at hd0
    change deriv o.f z=_ at hd
    rw [hd0,hd]
    field_simp [hz0,star_ne_zero.2 hz0,hden z hzK,Complex.I_ne_zero]
    <;> (try simp only [Complex.re_ofNat,Complex.im_ofNat]) <;> ring
  have hAc : ContinuousOn A K := ((continuousOn_const.add (hLc.sub hMc)).sub continuousOn_const)
  have hBc : ContinuousOn B K := continuousOn_const.sub ((hMc.sub continuousOn_const).const_mul _)
  have hA0 : (A 0).im=o.a.w := by simp [A,Complex.mul_im]
  have hB0' : (B 0).im=o.a.w+π/2 := by simp [B,Complex.mul_im,Complex.div_re]
  have hAarg (z : ℂ) (hz : z∈K) : ArgOf (A z).im (o.f z) :=
    hAe z hz ▸ N29_1.argOf_exp_im (A z)
  have hBarg (z : ℂ) (hz : z∈K) : ArgOf (B z).im (deriv o.f z) :=
    hBe z hz ▸ N29_1.argOf_exp_im (B z)
  have hAeq := sameBranch_eq_of_candidate hN (Complex.continuous_im.comp_continuousOn hAc) hA0 hAarg
  have hBeq := sameBranch_eq_of_candidate hN (Complex.continuous_im.comp_continuousOn hBc) hB0' hBarg
  refine ⟨L,hLc,hLd,hLe,hLreal,?_⟩
  intro z hzK
  have hpNorm : ‖o.poleImage‖=1 := by
    unfold Opening.poleImage cis
    rw [norm_div,norm_mul,Complex.norm_exp_ofReal_mul_I,norm_star,one_mul,div_self (norm_ne_zero_iff.2 hz0)]
  have hn : ‖o.f z‖=‖z-o.z‖/‖z-star o.z‖ := by
    unfold Opening.f
    rw [norm_div,norm_mul,hpNorm,one_mul]
  unfold Opening.windowTerm tubeTargetDiff openingMeanConstant
  rw [hAeq hzK,hBeq hzK,hn]
  dsimp [A,B,lowerTargetLog,M]
  rw [hL0]
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,Complex.div_im,Complex.div_re,
    Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
  simp only [Complex.neg_re,Complex.neg_im,Complex.re_ofNat,Complex.im_ofNat,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.one_re,Complex.one_im,mul_zero,zero_mul,neg_zero,add_zero,sub_zero]
  ring

/-- The continued target difference is harmonic in the whole outer
cap and vanishes exactly on its real contact interval. -/
theorem tubeTargetDiff_harmonic {C : Cap} (hC : C.valid) {a : ℂ} (ha : 0<a.im)
    (haK : a∉closure (points C.inside)) {L : ℂ→ℂ}
    (hLc : ContinuousOn L (closure (points C.inside)))
    (hLd : DifferentiableOn ℂ L (points C.inside))
    (hLe : ∀ z∈closure (points C.inside),Complex.exp (L z)=I*(z-a))
    (hLreal : ∀ x∈C.flat,L x=Complex.log (I*((x:ℂ)-a))) (u b : ℝ) :
    ContinuousOn (tubeTargetDiff u b a L) (closure (points C.inside)) ∧
    Harmonic (points C.inside) (tubeTargetDiff u b a L) ∧
    ∀ x∈C.flat,tubeTargetDiff u b a L x=0 := by
  let U := points C.inside
  let K := closure U
  let M := lowerTargetLog a
  have hK := cap_closure_Hbar hC
  have hMr (z : ℂ) (hz : z∈K) : 0<(-I*(z-star a)).re := by
    have him : 0≤z.im := hK hz
    simp [Complex.mul_re];linarith
  have hMc : ContinuousOn M K := by
    intro z hz
    exact ContinuousAt.comp_continuousWithinAt (g:=Complex.log) (f:=fun w : ℂ=>-I*(w-star a)) (x:=z)
      (continuousAt_clog (Or.inl (hMr z hz)))
      (show Continuous (fun w : ℂ=>-I*(w-star a)) by fun_prop).continuousWithinAt
  have hMd : DifferentiableOn ℂ M U := by
    intro z hz
    exact ((Complex.differentiableAt_log (Or.inl (hMr z (subset_closure hz)))).comp z
      ((differentiableAt_id.sub (differentiableAt_const (star a))).const_mul (-I))).differentiableWithinAt
  have hnorm (z : ℂ) (hz : z∈K) :
      Real.log (‖z-a‖/‖z-star a‖)=(L z).re-(M z).re := by
    have hza : z-a≠0 := sub_ne_zero.2 fun he=>haK (he ▸ hz)
    have hzst : z-star a≠0 := by
      intro h
      have hh := congrArg Complex.im h
      have him : 0≤z.im := hK hz
      simp at hh
      linarith
    have hre := congrArg norm (hLe z hz)
    rw [Complex.norm_exp,norm_mul,Complex.norm_I,one_mul] at hre
    have hLre := congrArg Real.log hre
    rw [Real.log_exp] at hLre
    have hMre : (M z).re=Real.log ‖z-star a‖ := by
      simp [M,lowerTargetLog,Complex.log_re,norm_mul]
    rw [Real.log_div (norm_ne_zero_iff.2 hza) (norm_ne_zero_iff.2 hzst),hLre,hMre]
  let A (z : ℂ) := u*((L z).im+(M z).im)+b*((L z).re-(M z).re)
  have heq : EqOn A (tubeTargetDiff u b a L) K := by
    intro z hz
    unfold A tubeTargetDiff
    rw [hnorm z hz]
  have hAc : ContinuousOn A K := (((Complex.continuous_im.comp_continuousOn hLc).add
    (Complex.continuous_im.comp_continuousOn hMc)).const_mul _).add
    (((Complex.continuous_re.comp_continuousOn hLc).sub (Complex.continuous_re.comp_continuousOn hMc)).const_mul _)
  refine ⟨hAc.congr heq.symm,?_,?_⟩
  · intro z hz
    have hL := hLd.analyticOnNhd C.inside.isOpen z hz
    have hM := hMd.analyticOnNhd C.inside.isOpen z hz
    have hh := ((hL.harmonicAt_im.add hM.harmonicAt_im).const_smul (c:=u)).add
      ((hL.harmonicAt_re.sub hM.harmonicAt_re).const_smul (c:=b))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Filter.mem_of_superset (C.inside.isOpen.mem_nhds hz)
      (fun w hw=>?_))).1 hh
    exact heq (subset_closure hw)
  · intro x hx
    have hs : (x:ℂ)∈K := N4_1.cap_real_mem_closure hC hx
    rw [←heq hs]
    have hstar : -I*((x:ℂ)-(starRingEnd ℂ) a)=(starRingEnd ℂ) (I*((x:ℂ)-a)) := by
      apply Complex.ext <;> simp
    have hreal : 0<(I*((x:ℂ)-a)).re := by simpa [Complex.mul_re] using ha
    have hne : Complex.arg (I*((x:ℂ)-a))≠π := fun he=>
      (not_le_of_gt hreal) ((Complex.arg_eq_pi_iff.1 he).1.le)
    have him : (M x).im=-(L x).im := by
      rw [hLreal x hx]
      dsimp [M,lowerTargetLog]
      rw [hstar,Complex.log_im,Complex.log_im,Complex.arg_conj,if_neg hne]
    have hre : (M x).re=(L x).re := by
      rw [hLreal x hx]
      simp only [M,lowerTargetLog,Complex.log_re]
      rw [show -I*((x:ℂ)-star a)=(starRingEnd ℂ) (I*((x:ℂ)-a)) from hstar,Complex.norm_conj]
    simp [A,him,hre]

/-- Near a real contact the continued logarithm equals the local
principal one, including continuation through a force-mark jump
of the ambient word. The identity is a property of the actual
continuous argument branch and the nonzero target clearance. -/
theorem cap_log_local_real {C : Cap} (hC : C.valid) {a : ℂ} (ha : 0<a.im)
    {L : ℂ→ℂ} (hLc : ContinuousOn L (closure (points C.inside)))
    (hLe : ∀ z∈closure (points C.inside),Complex.exp (L z)=I*(z-a))
    {x : ℝ} (hx : x∈C.flat) (hLx : L x=Complex.log (I*((x:ℂ)-a))) :
    ∀ᶠ z in 𝓝[closure (points C.inside)] (x:ℂ),
      L z=Complex.log (I*(z-a)) := by
  let K := closure (points C.inside)
  let f (z : ℂ) := I*(z-a)
  have hf : Continuous f := continuous_const.mul (continuous_id.sub continuous_const)
  have hK : (x:ℂ)∈K := N4_1.cap_real_mem_closure hC hx
  have hre : 0<(f x).re := by simpa [f,Complex.mul_re] using ha
  have hlog : ContinuousAt (fun z=>Complex.log (f z)) (x:ℂ) :=
    (continuousAt_clog (Or.inl hre)).comp hf.continuousAt
  have hlim := ((hLc x hK).sub hlog.continuousWithinAt).tendsto
  change Tendsto (fun z=>L z-Complex.log (f z)) (𝓝[K] (x:ℂ))
    (𝓝 (L x-Complex.log (f x))) at hlim
  rw [show L x-Complex.log (f x)=0 from sub_eq_zero.2 hLx] at hlim
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 Real.pi_pos),
    (hf.continuousAt.tendsto.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with z hz hzr hzK
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hLe z hzK).trans (Complex.exp_log (Complex.slitPlane_ne_zero (Or.inl hzr))).symm)
  have hv := congrArg Complex.im hn
  simp [Complex.mul_im] at hv
  have him : |(n:ℝ)*(2*π)|<π := by
    have hb : ‖L z-Complex.log (f z)‖<π := by simpa [Metric.mem_ball,dist_zero_right] using hz
    have hi := Complex.abs_im_le_norm (L z-Complex.log (f z))
    rw [Complex.sub_im,show (L z).im-(Complex.log (f z)).im=(n:ℝ)*(2*π) by linarith] at hi
    exact hi.trans_lt hb
  have hn0 : n=0 := by
    by_contra hne
    have ha : 1≤|(n:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [abs_mul,abs_of_pos (by positivity : 0<2*π)] at him
    nlinarith [Real.pi_pos]
  simpa [hn0] using hn

end IGBlueprint.Lib.N25_6

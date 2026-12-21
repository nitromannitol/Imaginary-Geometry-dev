import IGBlueprint.Lib.N21_1DiskAngleDeriv
import InteractingSLE.Spec.Ito.Observable

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Ito

/-- The finite variation coordinates at a surviving point comprise the
compensated driver, the labelled force angles, its image and two logs. -/
abbrev DiskCoord (a : CircleWord) := ℝ × (a.Idx → ℝ) × ℂ × ℂ × ℂ

def diskCoordW {a : CircleWord} (q : ℝ) (p : DiskCoord a × ℝ) : ℝ := p.1.1+Real.sqrt q*p.2

def diskCoordZ {a : CircleWord} (p : DiskCoord a × ℝ) : ℂ := p.1.2.2.1

def diskObservable (a : CircleWord) (q b C : ℝ) (p : DiskCoord a × ℝ) : ℝ :=
  C+(diskAngleTerm q 2 (diskCoordW q p) (diskCoordZ p)+
    ∑ i : a.Idx,diskAngleTerm q (a.ρ i) (p.1.2.1 i) (diskCoordZ p)+
    ((a.strength q:ℂ)+(b:ℂ)*I)*p.1.2.2.2.1-(chi q:ℂ)*p.1.2.2.2.2).im

/-- Smoothness of the actual analytic angle expression in the joint real
angle and complex image coordinates. -/
theorem diskAngleTerm_contDiffAt (q ρ : ℝ) {p : ℝ × ℂ} (hp : ‖p.2‖<1) :
    ContDiffAt ℝ 3 (fun p : ℝ × ℂ => diskAngleTerm q ρ p.1 p.2) p := by
  have hv : ContDiff ℝ 3 (fun p : ℝ × ℂ => (p.1:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hz : ContDiff ℝ 3 (fun p : ℝ × ℂ => p.2) := contDiff_snd
  have hc : ContDiff ℝ 3 (fun p : ℝ × ℂ => cis (-p.1)) := by
    unfold cis
    have hphase : ContDiff ℝ 3 (fun p : ℝ × ℂ => (-(p.1:ℂ))*I) := hv.neg.mul contDiff_const
    have hexpC : ContDiff ℂ 3 Complex.exp := Complex.contDiff_exp
    have hexp : ContDiff ℝ 3 Complex.exp := hexpC.restrict_scalars ℝ
    simpa only [Complex.ofReal_neg,Function.comp_def] using hexp.comp hphase
  let h (p : ℝ × ℂ) : ℂ := 1-p.2*cis (-p.1)
  have hh : ContDiff ℝ 3 h := contDiff_const.sub (hz.mul hc)
  have hlog : ContDiffAt ℝ 3 Complex.log (h p) :=
    (Complex.contDiffAt_log (IGBlueprint.Lib.N21_3.mem_slitPlane_one_sub (norm_cis _) hp)).restrict_scalars ℝ
  have hl : ContDiffAt ℝ 3 (fun p : ℝ × ℂ => Complex.log (1-p.2*cis (-p.1))) p := hlog.comp p hh.contDiffAt
  unfold diskAngleTerm
  exact (contDiff_const.mul hv).contDiffAt.sub (contDiffAt_const.mul hl)

/-- The radial mean observable is smooth wherever the image is inside
the disk. Contacts of marked angles create no singularity in this function. -/
theorem diskObservable_contDiffAt (a : CircleWord) (q b C : ℝ) {p : DiskCoord a × ℝ}
    (hp : ‖diskCoordZ p‖<1) : ContDiffAt ℝ 3 (diskObservable a q b C) p := by
  have hW : ContDiff ℝ 3 (diskCoordW (a := a) q) := by unfold diskCoordW; fun_prop
  have hZ : ContDiff ℝ 3 (diskCoordZ (a := a)) := by unfold diskCoordZ; fun_prop
  have hA (ρ : ℝ) (v : DiskCoord a × ℝ → ℝ) (hv : ContDiff ℝ 3 v) :
      ContDiffAt ℝ 3 (fun p => diskAngleTerm q ρ (v p) (diskCoordZ p)) p := by
    exact (diskAngleTerm_contDiffAt q ρ (p := (v p,diskCoordZ p)) hp).comp p (hv.prodMk hZ).contDiffAt
  have hsum : ContDiffAt ℝ 3 (fun p : DiskCoord a × ℝ => ∑ i : a.Idx,
      diskAngleTerm q (a.ρ i) (p.1.2.1 i) (diskCoordZ p)) p := by
    apply ContDiffAt.sum
    intro i _
    exact hA (a.ρ i) _ ((contDiff_pi.1 (contDiff_fst.snd.fst : ContDiff ℝ 3 (fun p : DiskCoord a × ℝ => p.1.2.1))) i)
  have hR : ContDiff ℝ 3 (fun p : DiskCoord a × ℝ => ((a.strength q:ℂ)+(b:ℂ)*I)*p.1.2.2.2.1) := by fun_prop
  have hD : ContDiff ℝ 3 (fun p : DiskCoord a × ℝ => (chi q:ℂ)*p.1.2.2.2.2) := by fun_prop
  exact contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp p
    ((((hA 2 (diskCoordW q) hW).add hsum).add hR.contDiffAt).sub hD.contDiffAt))

end IGBlueprint.Lib.N21_1Pair

set_option autoImplicit false
noncomputable section

open Set Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Simultaneous angular and spatial derivative of the labelled analytic
profile along an arbitrary real differentiable curve. -/
theorem diskAngleTerm_hasDerivAt_curve {q ρ t v' : ℝ} {v : ℝ → ℝ} {z : ℝ → ℂ} {z' : ℂ}
    (hq : 0<q) (hv : HasDerivAt v v' t) (hz : HasDerivAt z z' t) (hD : ‖z t‖<1) :
    HasDerivAt (fun u : ℝ => diskAngleTerm q ρ (v u) (z u))
      ((-I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*radQ (z t*cis (-v t)))*(v':ℂ)+
        (((ρ/Real.sqrt q:ℝ):ℂ)*cis (-v t)/(1-z t*cis (-v t)))*z') t := by
  let x := z t*cis (-v t)
  have hx : ‖x‖<1 := by simp [x,norm_mul,norm_cis,hD]
  have hx1 : 1-x≠0 := by intro he; have h := sub_eq_zero.1 he; rw [← h,norm_one] at hx; exact lt_irrefl _ hx
  have hphase := (hasDerivAt_cis_neg (v t)).scomp t hv
  have hx' := hz.mul hphase
  have hlog := (hx'.const_sub 1).clog_real (IGBlueprint.Lib.N21_3.mem_slitPlane_one_sub (norm_cis _) hD)
  have hvC := (hasDerivAt_id (v t:ℂ)).comp_ofReal.scomp t hv
  have h := (hvC.const_mul (-I*((ρ/(2*Real.sqrt q):ℝ):ℂ))).sub (hlog.const_mul ((ρ/Real.sqrt q:ℝ):ℂ))
  refine h.congr_deriv ?_
  simp only [Complex.real_smul,Function.comp_apply,Pi.mul_apply]
  change -I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*((v':ℂ)*1)-((ρ/Real.sqrt q:ℝ):ℂ)*
    (-(z' * cis (-v t) + z t * ((v':ℂ)*(-I*cis (-v t)))) / (1-x)) = _
  have hs : (Real.sqrt q:ℂ)≠0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hq)
  unfold radQ
  push_cast
  have hx1' : 1-z t*cis (-v t)≠0 := hx1
  dsimp [x]
  have hx1'' : 1-cis (-v t)*z t≠0 := by simpa only [mul_comm] using hx1'
  field_simp [hx1',hx1'',hs]
  ring

end IGBlueprint.Lib.N21_1Pair
namespace IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Ito

/-- The Brownian derivative of the survivor observable is the negative
Poisson kernel at the image. -/
theorem diskObservable_partialSnd (a : CircleWord) {q : ℝ} (hq : 0<q) (b C : ℝ)
    {p : DiskCoord a × ℝ} (hp : ‖diskCoordZ p‖<1) :
    partialSnd (diskObservable a q b C) p=-(radQ (diskCoordZ p*cis (-diskCoordW q p))).re := by
  have hd := (diskObservable_contDiffAt a q b C hp).differentiableAt (by norm_num)
  apply partialSnd_eq_of_hasDerivAt hd
  have hw : HasDerivAt (fun u : ℝ => diskCoordW q (p.1,u)) (Real.sqrt q) p.2 := by
    unfold diskCoordW
    simpa only [one_mul,mul_one,id_eq] using ((hasDerivAt_id p.2).const_mul (Real.sqrt q)).const_add p.1.1
  have ha := diskAngleTerm_hasDerivAt_curve (ρ := 2) hq hw (hasDerivAt_const p.2 (diskCoordZ p)) hp
  let K := ∑ i : a.Idx,diskAngleTerm q (a.ρ i) (p.1.2.1 i) (diskCoordZ p)+
    ((a.strength q:ℂ)+(b:ℂ)*I)*p.1.2.2.2.1-(chi q:ℂ)*p.1.2.2.2.2
  have h := (imCLM.hasFDerivAt.comp_hasDerivAt p.2 (ha.add_const K)).const_add C
  have hnoise := diskAngleTerm_driver_noise hq (diskCoordZ p*cis (-diskCoordW q p))
  have he : (fun u : ℝ => diskObservable a q b C (p.1,u)) =
      fun u => C+(diskAngleTerm q 2 (diskCoordW q (p.1,u)) (diskCoordZ p)+K).im := by
    funext u
    unfold diskObservable K diskCoordZ
    congr 1
    congr 1
    ring
  rw [he]
  refine h.congr_deriv ?_
  simp only [mul_zero,add_zero,imCLM_apply]
  rw [mul_comm _ (Real.sqrt q:ℂ)]
  exact hnoise

/-- Second Brownian derivative is the actual angular variance correction. -/
theorem diskObservable_partialSndSnd (a : CircleWord) {q : ℝ} (hq : 0<q) (b C : ℝ)
    {p : DiskCoord a × ℝ} (hp : ‖diskCoordZ p‖<1) :
    partialSndSnd (diskObservable a q b C) p=
      (-(Real.sqrt q:ℂ)*(diskCoordZ p*cis (-diskCoordW q p))*(2/(1-diskCoordZ p*cis (-diskCoordW q p))^2)).im := by
  have hF := (diskObservable_contDiffAt a q b C hp).of_le (show (2:WithTop ℕ∞)≤3 by norm_num)
  let x (u : ℝ) := diskCoordZ p*cis (-diskCoordW q (p.1,u))
  have hEq : ∀ᶠ u in 𝓝 p.2,partialSnd (diskObservable a q b C) (p.1,u)=-(radQ (x u)).re :=
    Eventually.of_forall fun u => diskObservable_partialSnd a hq b C (p := (p.1,u)) hp
  apply partialSndSnd_eq_of_hasDerivAt hF hEq
  have hw : HasDerivAt (fun u : ℝ => diskCoordW q (p.1,u)) (Real.sqrt q) p.2 := by
    unfold diskCoordW
    simpa only [one_mul,mul_one,id_eq] using ((hasDerivAt_id p.2).const_mul (Real.sqrt q)).const_add p.1.1
  have hx : HasDerivAt x ((Real.sqrt q:ℂ)*(-I*x p.2)) p.2 := by
    have h := ((hasDerivAt_cis_neg (diskCoordW q p)).scomp p.2 hw).const_mul (diskCoordZ p)
    refine h.congr_deriv ?_
    simp only [Complex.real_smul,x]
    ring
  have hx1 : x p.2≠1 := by
    have hh : ‖x p.2‖<1 := by simpa only [x,norm_mul,norm_cis,mul_one] using hp
    intro he
    rw [he,norm_one] at hh
    exact lt_irrefl _ hh
  have hr := ((radQ_hasDerivAt hx1).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt p.2 hx
  have h := (reCLM.hasFDerivAt.comp_hasDerivAt p.2 hr).neg
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,reCLM_apply]
  have he : ((Real.sqrt q:ℂ)*(-I*x p.2))*(2/(1-x p.2)^2)=
      -I*((Real.sqrt q:ℂ)*x p.2*(2/(1-x p.2)^2)) := by ring
  rw [he,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,neg_zero,zero_mul,zero_sub,neg_mul,one_mul,neg_neg]
  simp only [neg_mul,Complex.neg_im,x]

end IGBlueprint.Lib.N21_1Pair

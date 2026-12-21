import IGBlueprint.Lib.N21_1DiskAngleChain
import IGBlueprint.Lib.N21_1DiskDriftCut
import IGBlueprint.Lib.N21_1DiskMeanExpr
import IGBlueprint.Lib.RadialChordal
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


/-- The finite-variation derivative in an arbitrary coordinate direction. -/
theorem diskObservable_partialFst (a : CircleWord) {q : ℝ} (hq : 0<q) (b C : ℝ)
    {p : DiskCoord a × ℝ} (hp : ‖diskCoordZ p‖<1) (v : DiskCoord a) :
    partialFst (diskObservable a q b C) p v=
      ((-I*((2/(2*Real.sqrt q):ℝ):ℂ)*radQ (diskCoordZ p*cis (-diskCoordW q p)))*(v.1:ℂ)+
      (((2/Real.sqrt q:ℝ):ℂ)*cis (-diskCoordW q p)/(1-diskCoordZ p*cis (-diskCoordW q p)))*v.2.2.1+
      (∑ i : a.Idx,((-I*((a.ρ i/(2*Real.sqrt q):ℝ):ℂ)*radQ (diskCoordZ p*cis (-p.1.2.1 i)))*(v.2.1 i:ℂ)+
        (((a.ρ i/Real.sqrt q:ℝ):ℂ)*cis (-p.1.2.1 i)/(1-diskCoordZ p*cis (-p.1.2.1 i)))*v.2.2.1))+
      ((a.strength q:ℂ)+(b:ℂ)*I)*v.2.2.2.1-(chi q:ℂ)*v.2.2.2.2).im := by
  apply partialFst_eq_of_hasDerivAt ((diskObservable_contDiffAt a q b C hp).differentiableAt (by norm_num))
  let w (u : ℝ) := diskCoordW q p+u*v.1
  let z (u : ℝ) := diskCoordZ p+u • v.2.2.1
  let V (i : a.Idx) (u : ℝ) := p.1.2.1 i+u*v.2.1 i
  have hw : HasDerivAt w v.1 0 := by simpa [w] using ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add (diskCoordW q p)
  have hz : HasDerivAt z v.2.2.1 0 := by simpa [z] using ((hasDerivAt_id (0:ℝ)).smul_const v.2.2.1).const_add (diskCoordZ p)
  have hV (i : a.Idx) : HasDerivAt (V i) (v.2.1 i) 0 := by
    simpa [V] using ((hasDerivAt_id (0:ℝ)).mul_const (v.2.1 i)).const_add (p.1.2.1 i)
  have hD : ‖z 0‖<1 := by simpa [z] using hp
  have hA := diskAngleTerm_hasDerivAt_curve (ρ := 2) hq hw hz hD
  have hS := HasDerivAt.sum (u := Finset.univ) fun i _ => diskAngleTerm_hasDerivAt_curve (ρ := a.ρ i) hq (hV i) hz hD
  have hR := (((hasDerivAt_id (0:ℝ)).smul_const v.2.2.2.1).const_add p.1.2.2.2.1).const_mul
    ((a.strength q:ℂ)+(b:ℂ)*I)
  have hL := (((hasDerivAt_id (0:ℝ)).smul_const v.2.2.2.2).const_add p.1.2.2.2.2).const_mul (chi q:ℂ)
  have h := (imCLM.hasFDerivAt.comp_hasDerivAt 0 (((hA.add hS).add hR).sub hL)).const_add C
  have he : (fun t : ℝ => diskObservable a q b C (p.1+t • v,p.2)) =
      fun t : ℝ => C+(diskAngleTerm q 2 (w t) (z t)+∑ i : a.Idx,diskAngleTerm q (a.ρ i) (V i t) (z t)+
        ((a.strength q:ℂ)+(b:ℂ)*I)*(p.1.2.2.2.1+t • v.2.2.2.1)-(chi q:ℂ)*(p.1.2.2.2.2+t • v.2.2.2.2)).im := by
    funext t
    have hW : diskCoordW q (p.1+t • v,p.2)=w t := by simp [diskCoordW,w];ring
    simp only [diskObservable,hW,diskCoordZ,z,V,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  simpa only [w,z,V,zero_mul,zero_smul,add_zero,imCLM_apply,Function.comp_apply,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,id_eq,one_smul] using h


open IGBlueprint.Lib.RadSew

/-- Finite-variation state of the surviving point on an actual radial path. -/
def diskCoordAt (a : CircleWord) (q : ℝ) (r : Radial) (B : Angle) (z : ℂ) (t : ℝ≥0) : DiskCoord a :=
  (r.W t-Real.sqrt q*B t,fun i => r.V i.val t,r.g t z,
    logRatio (r.dom t) (r.g t) t z,logDeriv (r.dom t) (r.g t) t z)

/-- The coordinate density uses the original lifted gaps and the
normalized radial Loewner factors. -/
def diskCoordDensity (a : CircleWord) (q b : ℝ) (r : Radial) (z : ℂ) (u : ℝ) : DiskCoord a :=
  (Real.sqrt q*b-(∑ i : a.Idx,a.ρ i*Real.cot (r.gap a i u.toNNReal/2))/2,
    fun i => Real.cot (r.gap a i u.toNNReal/2),
    r.g u.toNNReal z*radQ (radialImageFactor r.W u z),radQ (radialImageFactor r.W u z),
    radialDerivFactor (radialImageFactor r.W u z))

@[simp] theorem diskCoordW_at (a : CircleWord) (q : ℝ) (r : Radial) (B : Angle) (z : ℂ) (t : ℝ≥0) :
    diskCoordW q (diskCoordAt a q r B z t,B t)=r.W t := by unfold diskCoordW diskCoordAt;ring

@[simp] theorem diskCoordZ_at (a : CircleWord) (q : ℝ) (r : Radial) (B : Angle) (z : ℂ) (t : ℝ≥0) :
    diskCoordZ (diskCoordAt a q r B z t,B t)=r.g t z := rfl

theorem diskObservable_at (a : CircleWord) (q b C : ℝ) (r : Radial) (B : Angle) (z : ℂ) (t : ℝ≥0) :
    diskObservable a q b C (diskCoordAt a q r B z t,B t)=r.survivorMean a q b C t z := by
  rw [radial_survivorMean_complex]
  unfold diskObservable
  simp only [diskCoordW_at,diskCoordZ_at]
  rfl

/-- Lifted gaps change the raw cotangent by a sign, with exact periodicity
in the retained integer turn. -/
theorem radial_cot_gap_eq (r : Radial) (a : CircleWord) (i : a.Idx) (t : ℝ≥0) :
    Real.cot (r.gap a i t/2)= -Real.cot ((r.W t-r.V i.val t)/2) := by
  have he : r.gap a i t/2= -(r.W t-r.V i.val t)/2+(a.turns i:ℝ)*π := by
    unfold Radial.gap CircleWord.offset
    ring
  rw [he,IGBlueprint.Lib.RadialChordal.cot_add_int_mul_pi,neg_div,Real.cot_eq_cos_div_sin,Real.cos_neg,Real.sin_neg,div_neg]
  rw [Real.cot_eq_cos_div_sin]

/-- The actual Itô generator in the surviving radial coordinates is
precisely the earlier complex drift expression, with its imaginary part. -/
theorem diskObservable_itoGen_at {q : ℝ} (hq : 0<q) (a : CircleWord) (b C : ℝ) (r : Radial)
    (B : Angle) (z : ℂ) {u : ℝ} (hz : z∈r.dom u.toNNReal) :
    itoGen (diskObservable a q b C) (diskCoordAt a q r B z u.toNNReal,B u.toNNReal) (diskCoordDensity a q b r z u)=
      (diskComplexDrift (r.atCut a u.toNNReal) q b (radialImageFactor r.W u z)).im := by
  have hp : ‖diskCoordZ (diskCoordAt a q r B z u.toNNReal,B u.toNNReal)‖<1 :=
    mem_ball_zero_iff.1 (radialMap_mem hz)
  rw [itoGen,diskObservable_partialFst a hq b C hp,diskObservable_partialSndSnd a hq b C hp]
  simp only [diskCoordW_at,diskCoordZ_at]
  simp only [diskCoordAt,diskCoordDensity,radial_cot_gap_eq]
  unfold diskComplexDrift
  dsimp only
  simp_rw [← Equiv.sum_comp (cutLabel r a u.toNNReal)]
  simp only [cutLabel_ρ,cutLabel_v,cutWord_strength,show (r.atCut a u.toNNReal).w=r.W u.toNNReal from rfl]
  let x := radialImageFactor r.W u z
  let y (i : a.Idx) := r.g u.toNNReal z*cis (-r.V i.val u.toNNReal)
  let c (i : a.Idx) := Real.cot ((r.W u.toNNReal-r.V i.val u.toNNReal)/2)
  have hy (i : a.Idx) : cis (r.W u.toNNReal-r.V i.val u.toNNReal)*x=y i := by
    unfold x y radialImageFactor
    change _ * (r.g u.toNNReal z * cis (-r.W u.toNNReal)) = _
    calc
      _ = r.g u.toNNReal z*(cis (r.W u.toNNReal-r.V i.val u.toNNReal)*cis (-r.W u.toNNReal)) := by ring
      _ = _ := by rw [← IGBlueprint.Lib.N21_1.cis_add,show r.W u.toNNReal-r.V i.val u.toNNReal + -r.W u.toNNReal = -r.V i.val u.toNNReal by ring]
  have hX : r.g u.toNNReal z*cis (-r.W u.toNNReal)=x := rfl
  have hx : ‖x‖<1 := by
    have hh : ‖radialMap r.W u.toNNReal z‖<1 := mem_ball_zero_iff.1 (radialMap_mem hz)
    simpa [x,radialImageFactor,norm_cis] using hh
  have hx1 : 1-x≠0 := by intro hh; have he := sub_eq_zero.1 hh;rw [← he,norm_one] at hx;exact lt_irrefl _ hx
  have hder : radialDerivFactor x=radQ x+x*(2/(1-x)^2) := by
    unfold radialDerivFactor radQ
    field_simp [hx1]
    ring
  have hhalf (v : ℂ) : (1/2:ℝ)*v.im=((1/2:ℂ)*v).im := by simp [Complex.mul_im]
  rw [hhalf,← Complex.add_im]
  apply congrArg Complex.im
  change -I*((2/(2*Real.sqrt q):ℝ):ℂ)*radQ x*((Real.sqrt q*b-(∑ i : a.Idx,a.ρ i*(-c i))/2:ℝ):ℂ)+
      ((2/Real.sqrt q:ℝ):ℂ)*cis (-r.W u.toNNReal)/(1-x)*(r.g u.toNNReal z*radQ x)+
      (∑ i : a.Idx,((-I*((a.ρ i/(2*Real.sqrt q):ℝ):ℂ)*radQ (y i))*((-c i:ℝ):ℂ)+
        ((a.ρ i/Real.sqrt q:ℝ):ℂ)*cis (-r.V i.val u.toNNReal)/(1-y i)*(r.g u.toNNReal z*radQ x)))+
      ((a.strength q:ℂ)+(b:ℂ)*I)*radQ x-(chi q:ℂ)*radialDerivFactor x+
      1/2*(-(Real.sqrt q:ℂ)*x*(2/(1-x)^2)) =
    -I*radQ x*((Real.sqrt q:ℂ)*(b:ℂ)+(∑ i : a.Idx,(a.ρ i:ℂ)*(c i:ℂ))/2)/(Real.sqrt q:ℂ)+
    (∑ i : a.Idx,I*(a.ρ i:ℂ)*(c i:ℂ)*radQ (cis (r.W u.toNNReal-r.V i.val u.toNNReal)*x))/(2*(Real.sqrt q:ℂ))+
    2/(Real.sqrt q:ℂ)*x/(1-x)*radQ x+
    (∑ i : a.Idx,(a.ρ i:ℂ)*(cis (r.W u.toNNReal-r.V i.val u.toNNReal)*x)/(1-cis (r.W u.toNNReal-r.V i.val u.toNNReal)*x))*radQ x/(Real.sqrt q:ℂ)-
    (Real.sqrt q:ℂ)/2*x*(2/(1-x)^2)+((a.strength q:ℂ)+I*(b:ℂ))*radQ x-(chi q:ℂ)*(radQ x+x*(2/(1-x)^2))
  rw [hder]
  simp_rw [hy]
  push_cast
  simp only [mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add]
  rw [Finset.sum_add_distrib]
  have hs : (Real.sqrt q:ℂ)≠0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hq)
  have h2 : (2:ℂ)/(2*(Real.sqrt q:ℂ))=1/(Real.sqrt q:ℂ) := by field_simp
  rw [h2]
  have hA : (∑ i : a.Idx,-(-I*((a.ρ i:ℂ)/(2*(Real.sqrt q:ℂ)))*radQ (y i)*(c i:ℂ)))=
      (∑ i : a.Idx,I*(a.ρ i:ℂ)*(c i:ℂ)*radQ (y i))/(2*(Real.sqrt q:ℂ)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hB : (∑ i : a.Idx,(a.ρ i:ℂ)/(Real.sqrt q:ℂ)*cis (-r.V i.val u.toNNReal)/(1-y i)*
      (r.g u.toNNReal z*radQ x))=(∑ i : a.Idx,(a.ρ i:ℂ)*y i/(1-y i))*radQ x/(Real.sqrt q:ℂ) := by
    rw [Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold y
    ring
  rw [hA,hB]
  have hC : 2/(Real.sqrt q:ℂ)*cis (-r.W u.toNNReal)/(1-x)*(r.g u.toNNReal z*radQ x)=
      2/(Real.sqrt q:ℂ)*x/(1-x)*radQ x := by rw [← hX];ring
  rw [hC]
  ring


end IGBlueprint.Lib.N21_1Pair

import IGBlueprint.Lib.N21_1DiskAngleChain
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

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.diskObservable
#print axioms IGBlueprint.Lib.N21_1Pair.diskAngleTerm_contDiffAt
#print axioms IGBlueprint.Lib.N21_1Pair.diskObservable_contDiffAt
#print axioms IGBlueprint.Lib.N21_1Pair.diskObservable_partialSnd
#print axioms IGBlueprint.Lib.N21_1Pair.diskObservable_partialSndSnd
#print axioms IGBlueprint.Lib.N21_1Pair.diskObservable_partialFst

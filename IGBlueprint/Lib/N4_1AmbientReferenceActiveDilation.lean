import IGBlueprint.Lib.N4_1AmbientActiveMeanRead
import IGBlueprint.Lib.N4_1AmbientPkDilation
import IGBlueprint.Lib.N61_1S
import InteractingSLE.Spec.Sec7.Lemma725RefFullDil

/-! The actual active restarted mean is invariant under positive
reference dilation, including the zero read on the swallowed region. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N2_2Adapt N61_1 Sec7.Dilation Sec7.Lemma725RefFull
variable {Ω : Type} [MeasurableSpace Ω] {X : Ω → Stage} {σ : Ω → ℝ≥0} {q : ℝ} {w : Word}

theorem ambient_arg_scaled_sub {a : ℝ} (ha : 0<a) (z : ℂ) (b : ℝ) :
    arg (z/(a:ℂ)-((a⁻¹*b:ℝ):ℂ))=arg (z-(b:ℂ)) := by
  rw [show z/(a:ℂ)-((a⁻¹*b:ℝ):ℂ)=((a⁻¹:ℝ):ℂ)*(z-(b:ℂ)) by
    push_cast
    rw [div_eq_mul_inv]
    ring,Complex.arg_real_mul _ (inv_pos.2 ha)]

set_option maxHeartbeats 1000000 in
theorem ambient_reference_active_dilation {c : ℝ≥0} (hc : c≠0)
    (ω : Ω) (hW : Continuous (X ω).W) {z : ℂ} (hz : z∈H) :
    let v := wdil (√(c:ℝ))⁻¹ w
    let Y (ω : Ω) := sdil c (X ω)
    ambientActiveMean q v (drvW Y) (drvL v Y) (drvR v Y) (fun ω => σ ω/c) ω (z/(√(c:ℝ):ℂ))=
      ambientActiveMean q w (drvW X) (drvL w X) (drvR w X) σ ω z := by
  classical
  intro v Y
  let a := √(c:ℝ)
  let t := σ ω/c
  let W := Ito.rpath (X ω).W
  let V := Ito.rpath (Y ω).W
  have hcpos : 0<c := pos_iff_ne_zero.2 hc
  have ha : 0<a := Real.sqrt_pos.2 (NNReal.coe_pos.2 hcpos)
  have hca : a^2=(c:ℝ) := Real.sq_sqrt c.coe_nonneg
  have htime : c*t=σ ω := by simp [t,mul_comm c,hc]
  have htime' : a^2*(t:ℝ)=(σ ω:ℝ) := by
    rw [hca,←NNReal.coe_mul,htime]
  have hV : V=dilDrv a W := by
    funext u
    change a⁻¹*(X ω).W (c*u.toNNReal)=(X ω).W (a^2*u).toNNReal/a
    rw [hca,Real.toNNReal_mul c.coe_nonneg,Real.toNNReal_coe,div_eq_mul_inv,mul_comm]
  have hz' : z/(a:ℂ)∈H := by
    change 0<(z/(a:ℂ)).im
    rw [div_eq_mul_inv,←ofReal_inv,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add]
    exact mul_pos (show 0<z.im from hz) (inv_pos.2 ha)
  have he : (a:ℂ)*(z/(a:ℂ))=z := by field_simp [ha.ne']
  have hhull : z/(a:ℂ)∈fwdHull V t ↔ z∈fwdHull W (σ ω) := by
    rw [hV]
    exact (LoewnerAlgebra.mem_fwdHull_scale_iff W ha t.coe_nonneg (z/(a:ℂ))).trans (by rw [he,htime'])
  by_cases h : z∈fwdHull W (σ ω)
  · have hn : z∉H\fwdHull W (σ ω) := fun hh => hh.2 h
    have hn' : z/(a:ℂ)∉H\fwdHull V t := fun hh => hh.2 (hhull.2 h)
    have hz0 : ambientLiveForward (drvW X) ω z (σ ω)=0 := by
      rw [ambientLiveForward,max_eq_left (σ ω).coe_nonneg]
      exact if_neg hn
    have hz0' : ambientLiveForward (drvW Y) ω (z/(a:ℂ)) t=0 := by
      rw [ambientLiveForward,max_eq_left t.coe_nonneg]
      exact if_neg hn'
    change ambientActiveMean q v (drvW Y) (drvL v Y) (drvR v Y) (fun ω => σ ω/c) ω (z/(a:ℂ))=_
    unfold ambientActiveMean
    change (if 0<(ambientLiveForward (drvW Y) ω (z/(a:ℂ)) t).im then _ else 0)=
      if 0<(ambientLiveForward (drvW X) ω z (σ ω)).im then _ else 0
    rw [hz0,hz0']
    simp
  · have hzlive : z∈H\fwdHull W (σ ω) := ⟨hz,h⟩
    have hzlive' : z/(a:ℂ)∈H\fwdHull V t := ⟨hz',fun hh => h (hhull.1 hh)⟩
    have hNew := ambient_active_mean_read (q:=q) (w:=v) (W:=drvW Y) (VL:=drvL v Y) (VR:=drvR v Y)
      (σ:=fun ω => σ ω/c) ω (continuous_dil c hW) hzlive'
    have hOld := ambient_active_mean_read (q:=q) (w:=w) (W:=drvW X) (VL:=drvL w X) (VR:=drvR w X)
      (σ:=σ) ω hW hzlive
    rw [hNew,hOld]
    unfold couplingMean
    change ambientEvolutionMean q v (drvW Y) (drvL v Y) (drvR v Y) ω t (fwdMap V t (z/(a:ℂ)))-
      chi q*(logDerivFwd V t (z/(a:ℂ))).im =
      ambientEvolutionMean q w (drvW X) (drvL w X) (drvR w X) ω (σ ω) (fwdMap W (σ ω) z)-
        chi q*(logDerivFwd W (σ ω) z).im
    have hf : fwdMap V t (z/(a:ℂ))=fwdMap W (σ ω) z/(a:ℂ) := by
      rw [hV,fwdMap_dilDrv ha W t.coe_nonneg]
      rw [show dil a (z/(a:ℂ))=z from he,htime']
    have hl : logDerivFwd V t (z/(a:ℂ))=logDerivFwd W (σ ω) z := by
      rw [hV,logDerivFwd_dilDrv ha W t.coe_nonneg,show dil a (z/(a:ℂ))=z from he,htime']
    rw [hf,hl]
    congr 1
    let f := fwdMap W (σ ω) z
    have hWval : drvW Y t ω=a⁻¹*drvW X (σ ω) ω := by
      change a⁻¹*(X ω).W (c*t)=_
      rw [htime]
      rfl
    have hVL (i : Fin v.left.length) : drvL v Y i t ω=a⁻¹*drvL w X (Fin.cast (length_left a⁻¹ w).symm i) (σ ω) ω := by
      change a⁻¹*(X ω).V .left i.val (c*t)=_
      rw [htime]
      rfl
    have hVR (i : Fin v.right.length) : drvR v Y i t ω=a⁻¹*drvR w X (Fin.cast (length_right a⁻¹ w).symm i) (σ ω) ω := by
      change a⁻¹*(X ω).V .right i.val (c*t)=_
      rw [htime]
      rfl
    have hmin (x : ℝ) : min 0 (a⁻¹*x)=a⁻¹*min 0 x := by
      simpa only [mul_zero] using (mul_min_of_nonneg (a:=a⁻¹) 0 x (inv_nonneg.2 ha.le)).symm
    have hmax (x : ℝ) : max 0 (a⁻¹*x)=a⁻¹*max 0 x := by
      simpa only [mul_zero] using (mul_max_of_nonneg (a:=a⁻¹) 0 x (inv_nonneg.2 ha.le)).symm
    unfold ambientEvolutionMean Impl.forceExt
    simp only [Ito.weightWord,Impl.jumpExt_eq]
    change Real.pi/Real.sqrt q*( -1+2*(1-arg (f/(a:ℂ)-((0:ℝ):ℂ))/π)-
        (∑ i : Fin v.left.length,v.ρL i*(1-(1-arg (f/(a:ℂ)-(min 0 (drvL v Y i t ω-drvW Y t ω):ℝ))/π)))+
        (∑ i : Fin v.right.length,v.ρR i*(1-arg (f/(a:ℂ)-(max 0 (drvR v Y i t ω-drvW Y t ω):ℝ))/π))) = _
    rw [show arg (f/(a:ℂ)-((0:ℝ):ℂ))=arg (f-((0:ℝ):ℂ)) by simpa only [mul_zero] using ambient_arg_scaled_sub ha f 0]
    have hsumL : (∑ i : Fin v.left.length,v.ρL i*(1-(1-arg (f/(a:ℂ)-(min 0 (drvL v Y i t ω-drvW Y t ω):ℝ))/π)))=
        ∑ i : Fin w.left.length,w.ρL i*(1-(1-arg (f-(min 0 (drvL w X i (σ ω) ω-drvW X (σ ω) ω):ℝ))/π)) := by
      refine Fintype.sum_equiv (finCongr (length_left a⁻¹ w).symm) _ _ fun i => ?_
      rw [hVL,hWval,←mul_sub,hmin,ambient_arg_scaled_sub ha]
      exact congrArg (fun r => r*_) (congrFun (ρL_wdil a⁻¹ w) i)
    have hsumR : (∑ i : Fin v.right.length,v.ρR i*(1-arg (f/(a:ℂ)-(max 0 (drvR v Y i t ω-drvW Y t ω):ℝ))/π))=
        ∑ i : Fin w.right.length,w.ρR i*(1-arg (f-(max 0 (drvR w X i (σ ω) ω-drvW X (σ ω) ω):ℝ))/π) := by
      refine Fintype.sum_equiv (finCongr (length_right a⁻¹ w).symm) _ _ fun i => ?_
      rw [hVR,hWval,←mul_sub,hmax,ambient_arg_scaled_sub ha]
      exact congrArg (fun r => r*_) (congrFun (ρR_wdil a⁻¹ w) i)
    rw [hsumL,hsumR]
    rfl

end IGBlueprint.Lib.N4_1

import IGBlueprint.Lib.N24_3CircleLift
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N24_3BankHeight
import IGBlueprint.Lib.N74_1Circle

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The absolute angle correction is read directly from the
normalized logarithms of the two physical maps and the supplied
inverse-chart argument. This fixes the complete integer turn
without an auxiliary normalization of the circle diffeomorphism. -/
def absoluteCircleCorrection (Q L : ℂ) (a : ℝ) : ℝ := 2*Q.im-L.im+a

/-- At a unit circle point, the derivative stretch is positive in
oriented coordinates. The actual logarithm ratios then give an
absolute lift of the image angle, with the correct turn already
fixed by the prescribed field coordinate change. -/
theorem absolute_circle_correction_phase {Q L : ℂ} {a C R : ℝ}
    (hC : 0<C) (hR : 0<R)
    {z w v f d : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) (hv : v≠0)
    (hf : f≠0) (harg : ArgOf a f⁻¹)
    (hd : d=(R:ℂ)*(w/z))
    (hQ : Complex.exp Q=(C:ℂ)*v*(w/z))
    (hL : Complex.exp L=(C:ℂ)*v^2*d/f) :
    cis (absoluteCircleCorrection Q L a)=w/z := by
  have hz0 : z≠0 := norm_pos_iff.1 (by rw [hz];norm_num)
  have hw0 : w≠0 := norm_pos_iff.1 (by rw [hw];norm_num)
  have hC0 : (C:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hR0 : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hfn : (‖f‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.2 hf).ne'
  have hfa : f*cis a=(‖f‖:ℂ) := by
    have he := harg.2
    rw [norm_inv,Complex.ofReal_inv] at he
    have h := congrArg (fun x : ℂ=>x*f*(‖f‖:ℂ)) he
    rw [inv_mul_cancel₀ hf,one_mul] at h
    calc
      f*cis a = ((‖f‖:ℂ)⁻¹*cis a*f*(‖f‖:ℂ)) := by field_simp <;> ring
      _=(‖f‖:ℂ) := h.symm
  let E := Q+Q-L+(a:ℂ)*Complex.I
  have hEi : E.im=absoluteCircleCorrection Q L a := by
    simp [E,absoluteCircleCorrection,Complex.mul_im]
    ring
  have hExp : Complex.exp E=((C*‖f‖/R:ℝ):ℂ)*(w/z) := by
    dsimp [E]
    rw [Complex.exp_add,Complex.exp_sub,Complex.exp_add,hQ,hL,hd]
    change ((C:ℂ)*v*(w/z)*((C:ℂ)*v*(w/z))/
        ((C:ℂ)*v^2*((R:ℂ)*(w/z))/f))*cis a=_
    push_cast
    rw [show ((C:ℂ)*v*(w/z)*((C:ℂ)*v*(w/z))/
        ((C:ℂ)*v^2*((R:ℂ)*(w/z))/f))*cis a=
        (C:ℂ)/(R:ℂ)*(f*cis a)*(w/z) by field_simp [hC0,hR0,hz0,hw0,hv,hf] <;> ring]
    rw [hfa]
    ring
  have hpos : 0<C*‖f‖/R := div_pos (mul_pos hC (norm_pos_iff.2 hf)) hR
  have he := (N29_1.argOf_exp_im E).2
  rw [hExp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,norm_div,hz,hw,div_one,mul_one,hEi] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') he.symm

/-- The absolute lift from the relative logarithms is continuous,
has degree one and exactly cancels the two normalized regular
mean corrections. The orientation and jump-side information are
those of the physical circle diffeomorphism. -/
theorem absolute_circle_lift_and_mean {Q L : ℂ→ℂ} {a : ℂ→ℝ}
    {F : ℂ→ℂ}
    (hQc : Continuous (fun θ : ℝ=>Q (cis θ))) (hLc : Continuous (fun θ : ℝ=>L (cis θ)))
    (hac : Continuous (fun θ : ℝ=>a (cis θ)))
    (hphase : ∀ θ,cis (absoluteCircleCorrection (Q (cis θ)) (L (cis θ)) (a (cis θ)))=
      F (cis θ)/cis θ) :
    let ell := fun θ=>θ+absoluteCircleCorrection (Q (cis θ)) (L (cis θ)) (a (cis θ))
    Continuous ell ∧ (∀ θ,cis (ell θ)=F (cis θ)) ∧
      (∀ θ,ell (θ+fullTurn)=ell θ+fullTurn) ∧
      ∀ (k θ m m' : ℝ),m'-m= -chi k*(ell θ-θ)→
        m'-m+2*chi k*(Q (cis θ)).im-chi k*(L (cis θ)).im= -chi k*a (cis θ) := by
  intro ell
  have hcorr : Continuous (fun θ : ℝ=>absoluteCircleCorrection (Q (cis θ)) (L (cis θ)) (a (cis θ))) :=
    ((continuous_const.mul (Complex.continuous_im.comp hQc)).sub
      (Complex.continuous_im.comp hLc)).add hac
  refine ⟨continuous_id.add hcorr,?_,?_,?_⟩
  · intro θ
    have hn : cis θ≠0 := Complex.exp_ne_zero _
    dsimp [ell]
    rw [N21_2.cis_add,hphase θ,mul_comm,div_mul_cancel₀ _ hn]
  · intro θ
    dsimp [ell]
    rw [show cis (θ+fullTurn)=cis θ by unfold fullTurn;exact N74_1Full.cis_add_two_pi θ]
    ring
  · intro k θ m m' h
    dsimp [ell,absoluteCircleCorrection] at h
    linear_combination h

end IGBlueprint.Lib.N24_3

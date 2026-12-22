import IGBlueprint.Lib.N3_2ZhanDensity
import IGBlueprint.Lib.N3_2ZhanMartAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

/-- The logarithm of the actual one-coordinate factor on the
strictly positive seed/remote/force gaps. Signed driver gaps can
be used here because the real logarithm is even. -/
def intermediateOneLog (k ρ X Y Z A : ℝ) : ℝ :=
    (-ρ/k)*Real.log X+(-(k-6-ρ)/k)*Real.log Y+
      (-ρ*(k-6-ρ)/(2*k))*Real.log Z+
      ((ρ+2)*(k-6-ρ)/(4*k))*Real.log A

theorem exp_intermediateOneLog {k ρ X Y Z A : ℝ}
    (hX : X≠0) (hY : Y≠0) (hZ : Z≠0) (hA : 0<A) :
    Real.exp (intermediateOneLog k ρ X Y Z A)=
      intermediateOneFactor k ρ |X| |Y| |Z| A := by
  unfold intermediateOneLog intermediateOneFactor
  rw [Real.rpow_def_of_pos (abs_pos.2 hX),Real.rpow_def_of_pos (abs_pos.2 hY),
    Real.rpow_def_of_pos (abs_pos.2 hZ),Real.rpow_def_of_pos hA]
  simp only [Real.log_abs,mul_comm (Real.log _) _,Real.exp_add]

/-- The first two derivatives in the free driver coordinate of the
one-coordinate logarithm. The other entries are held fixed. -/
theorem intermediateOneLog_space {k ρ x P Q Z A : ℝ}
    (hP : x≠P) (hQ : x≠Q) :
    let f := fun y=>intermediateOneLog k ρ (y-P) (y-Q) Z A
    HasDerivAt f ((-ρ/k)/(x-P)+(-(k-6-ρ)/k)/(x-Q)) x ∧
      HasDerivAt (deriv f) (-(-ρ/k)/(x-P)^2-(-(k-6-ρ)/k)/(x-Q)^2) x := by
  intro f
  have h (y : ℝ) (hyP : y≠P) (hyQ : y≠Q) :
      HasDerivAt f ((-ρ/k)/(y-P)+(-(k-6-ρ)/k)/(y-Q)) y := by
    have hp := (Real.hasDerivAt_log (sub_ne_zero.mpr hyP)).comp y ((hasDerivAt_id y).sub_const P)
    have hq := (Real.hasDerivAt_log (sub_ne_zero.mpr hyQ)).comp y ((hasDerivAt_id y).sub_const Q)
    have hd := ((hp.const_mul (-ρ/k)).add (hq.const_mul (-(k-6-ρ)/k))).add_const
      ((-ρ*(k-6-ρ)/(2*k))*Real.log Z+((ρ+2)*(k-6-ρ)/(4*k))*Real.log A)
    have hf : f=(fun z=>-ρ/k*Real.log (z-P)+(-(k-6-ρ)/k)*Real.log (z-Q)+
        ((-ρ*(k-6-ρ)/(2*k))*Real.log Z+((ρ+2)*(k-6-ρ)/(4*k))*Real.log A)) := by
      funext z; unfold f intermediateOneLog; ring
    rw [hf]
    simpa only [Function.comp_apply,Pi.add_apply,id_eq,mul_one,div_eq_mul_inv] using hd
  refine ⟨h x hP hQ,?_⟩
  have hEq : (fun y=>(-ρ/k)/(y-P)+(-(k-6-ρ)/k)/(y-Q))=ᶠ[𝓝 x] deriv f := by
    filter_upwards [continuous_id.continuousAt.eventually_ne hP,
      continuous_id.continuousAt.eventually_ne hQ] with y hyP hyQ
    exact (h y hyP hyQ).deriv.symm
  have h1 := (hasDerivAt_const x (-ρ/k)).div ((hasDerivAt_id x).sub_const P)
    (sub_ne_zero.mpr hP)
  have h2 := (hasDerivAt_const x (-(k-6-ρ)/k)).div ((hasDerivAt_id x).sub_const Q)
    (sub_ne_zero.mpr hQ)
  apply ((h1.add h2).congr_of_eventuallyEq hEq.symm).congr_deriv
  simp only [id_eq,zero_mul,mul_one,zero_sub]
  field_simp [sub_ne_zero.mpr hP,sub_ne_zero.mpr hQ]
  ring

/-- Time derivative of the same logarithm when the free Brownian
coordinate is held fixed and the original integrated force drift
enters through the signed gaps. -/
theorem intermediateOneLog_time {k ρ t l : ℝ} {X Y Z A : ℝ→ℝ} {J : Set ℝ}
    (hX : X t≠0) (hY : Y t≠0) (hZ : Z t≠0) (hA : A t≠0)
    (hXd : HasDerivWithinAt X (l+2/X t) J t)
    (hYd : HasDerivWithinAt Y (l+2/Y t) J t)
    (hZd : HasDerivWithinAt Z (Z t*(-2/(X t*Y t))) J t)
    (hAd : HasDerivWithinAt A (A t*(-2/(Y t)^2)) J t) :
    HasDerivWithinAt (fun s=>intermediateOneLog k ρ (X s) (Y s) (Z s) (A s))
      ((-ρ/k)*(l/X t+2/(X t)^2)+(-(k-6-ρ)/k)*(l/Y t+2/(Y t)^2)+
        (-ρ*(k-6-ρ)/(2*k))*(-2/(X t*Y t))+
        ((ρ+2)*(k-6-ρ)/(4*k))*(-2/(Y t)^2)) J t := by
  have h1 := (Real.hasDerivAt_log hX).comp_hasDerivWithinAt t hXd
  have h2 := (Real.hasDerivAt_log hY).comp_hasDerivWithinAt t hYd
  have h3 := (Real.hasDerivAt_log hZ).comp_hasDerivWithinAt t hZd
  have h4 := (Real.hasDerivAt_log hA).comp_hasDerivWithinAt t hAd
  apply ((((h1.const_mul (-ρ/k)).add (h2.const_mul (-(k-6-ρ)/k))).add
    (h3.const_mul (-ρ*(k-6-ρ)/(2*k)))).add
    (h4.const_mul ((ρ+2)*(k-6-ρ)/(4*k)))).congr_deriv
  field_simp [hX,hY,hZ,hA] <;> ring

/-- The total logarithmic generator on a protected positive-time box
is zero, expressed in the exact format consumed by
ZhanGT4.IsDriverLogField.gen. The individual normalized factor
generators are the one-time factor, determinant, Gauss factor,
and N/F correction from (4.11), (4.26), (4.31–4.33). -/
theorem intermediate_log_generator {k ρ l g u t p q s : ℝ} (hk : k≠0) (hs : s≠0)
    {rx rxx rt dx dxx dt vx vxx vt nx nxx nt : ℝ}
    (hrx : rx= -l/k) (hdx : dx=0) (hdxx : dxx=0)
    (hvx : vx=g*(p-q)/k) (hnx : nx=(3-k/2)*(u-2*t)/k)
    (hr : rt+k/2*(rxx+rx^2)=ρ*(k-4-ρ)/(2*k*s^2))
    (hd : dt= -ρ*(k-4-ρ)/(4*k)*(-2*(p-q)^2+2/s^2))
    (hv : vt+k/2*(vxx+vx^2)=g*(p-q)/k*(l-(3-k/2)*(u-2*t))-
      ρ*(k-4-ρ)/(2*k)*(p-q)^2)
    (hn : nt+k/2*(nxx+nx^2)=(3-k/2)*(u-2*t)*l/k) :
    rt+dt+vt+nt+k/2*(rxx+dxx+vxx+nxx+(rx+dx+vx+nx)^2)=0 := by
  rw [hrx] at hr ⊢
  rw [hdx,hdxx,hd,hvx,hnx] at ⊢
  rw [hvx] at hv
  rw [hnx] at hn
  have he := intermediate_density_drift_zero (k:=k) (ρ:=ρ) (l:=l) (g:=g)
    (u:=u) (t:=t) (p:=p) (q:=q) (s:=s) (sch:=0) hk hs
  dsimp only at he
  have hcross : k/2*((-l/k+0+g*(p-q)/k+(3-k/2)*(u-2*t)/k)^2-
      (-l/k)^2-(g*(p-q)/k)^2-((3-k/2)*(u-2*t)/k)^2)=
      (-l*(g*(p-q))-l*((3-k/2)*(u-2*t))+g*(p-q)*((3-k/2)*(u-2*t)))/k := by
    field_simp [hk]
    ring
  linear_combination hr+hv+hn+he+hcross

end IGBlueprint.Lib.N3_2

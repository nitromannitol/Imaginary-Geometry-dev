import IGBlueprint.Lib.N3_2ZhanCrossField

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology Complex
open InteractingSLE.ZhanGT4
open QuantumZipper (IsForwardSol fwdMap)

namespace IGBlueprint.Lib.N3_2

/-- The actual frozen-driver time derivative of the cross-ratio field
on the protected two-hull geometry. Its space derivatives are supplied
by the same analytic own-coordinate map. -/
theorem intermediate_cross_time {W : ℝ → ℝ} {K : Set ℂ} {φ : ℂ → ℂ} {T : ℝ} {a W' : ℝ → ℝ}
    (h : OwnData W K φ T a W') {b c y r : ℝ}
    (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (Metric.ball (y:ℂ) (2*r)) ((fun z=>fwdMap W t z+W t) '' K))
    (hWm : ∀ t∈Icc b c,(W t:ℂ)∈Metric.ball (y:ℂ) r)
    (hq0 : ∀ t∈Icc b c,∀ z∈Metric.ball (y:ℂ) r,dslope (ownExt W W' a φ t) (W t) z≠0)
    {t : ℝ} (ht : t∈Icc b c)
    {V : ℝ → ℝ} (hV : HasDerivWithinAt V (2/(V t-W t)) (Icc 0 T) t)
    {ρ η : ℝ} (hρ : 0<ρ) (hη : 0<η)
    (hclear : ∀ s∈Icc (max 0 (t-η)) (min T (t+η)),Disjoint (Metric.ball (V t:ℂ) ρ) ((fun z=>fwdMap W s z+W s) '' K))
    (hVW : V t≠W t) (hVF : (ownExt W W' a φ t (V t)).re≠W' (a t))
    {ζ ζ₀ : ℝ} {v v₀ : ℝ → ℂ} (hv : IsForwardSol W' ζ (a T) v) (hv₀ : IsForwardSol W' ζ₀ (a T) v₀)
    (hζ : ζ₀≠ζ) (hB : frzImg W' a ζ₀ t≠(ownExt W W' a φ t (V t)).re) :
    let A := fun s=>(ownExt W W' a φ s (W t)).re
    let B := fun s=>(ownExt W W' a φ s (V s)).re
    let C := frzImg W' a ζ
    let O := frzImg W' a ζ₀
    let A1 := frzA W W' a φ 1 t
    let A2 := frzA W W' a φ 2 t
    let p := A1/(A t-B t)
    let q := A1/(A t-C t)
    let u := A2/A1
    let v := A1/(A t-O t)
    HasDerivWithinAt (fun s=>intermediateCross (A s) (B s) (C s) (O s))
      (intermediateCross (A t) (B t) (C t) (O t)*(-3*u*(p-q)+2*(p^2-q^2)+2*v*(p-q))) (Icc b c) t := by
  intro A B C O A1 A2 p q u v
  have hA0 : A t=frzA W W' a φ 0 t := rfl
  have hA := h.hasDerivWithinAt_re_ownExt_box hJ hdisj hWm hq0 ht (hWm t ht)
  rw [(h.re_dHat_drive hJ hdisj hWm hq0 ht).1] at hA
  obtain ⟨hB',hC',_,_,_,_⟩ := intermediate_mark_calculus h (hJ ht) hV hρ hη hclear hVW hVF hv
  have hO := h.hasDerivWithinAt_frzImg hv₀ (hJ ht)
  have hAB : A t≠B t := by rw [hA0,h.frzA_zero (hJ ht)]; exact hVF.symm
  have hAC : A t≠C t := by rw [hA0]; exact (sub_ne_zero.mp (h.frzImg_sub_ne_zero hv (hJ ht))).symm
  have hAO : A t≠O t := by rw [hA0]; exact (sub_ne_zero.mp (h.frzImg_sub_ne_zero hv₀ (hJ ht))).symm
  have hOC : O t≠C t := sub_ne_zero.mp (h.frzImg_sub_frzImg_ne_zero hv₀ hv hζ (hJ ht))
  have hder := intermediateCross_time_deriv hA (hB'.mono hJ) (hC'.mono hJ) (hO.mono hJ) hAB hAC hB hOC
  apply hder.congr_deriv
  change intermediateCross (A t) (B t) (C t) (O t)*
    ((-3*A2-2*A1^2/(B t-A t))/(A t-B t)+(2*A1^2/(O t-A t)-2*A1^2/(C t-A t))/(O t-C t)-
      (-3*A2-2*A1^2/(C t-A t))/(A t-C t)-(2*A1^2/(O t-A t)-2*A1^2/(B t-A t))/(O t-B t))=_
  dsimp [p,q,u,v]
  have hOB : O t≠B t := hB
  field_simp [sub_ne_zero.mpr hAB,sub_ne_zero.mpr hAB.symm,sub_ne_zero.mpr hAC,sub_ne_zero.mpr hAC.symm,
    sub_ne_zero.mpr hAO,sub_ne_zero.mpr hAO.symm,sub_ne_zero.mpr hOB,sub_ne_zero.mpr hOB.symm,sub_ne_zero.mpr hOC,sub_ne_zero.mpr hOC.symm,(h.frzA_one_pos (hJ ht)).ne']
  ring

end IGBlueprint.Lib.N3_2

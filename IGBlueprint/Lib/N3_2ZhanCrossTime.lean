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
  have key : ∀ a1 a2 b c o : ℝ,a1≠0→b≠0→c≠0→o≠0→c-o≠0→b-o≠0→
      (-3*a2-2*a1^2/(-b))/b+(2*a1^2/(-o)-2*a1^2/(-c))/(c-o)-(-3*a2-2*a1^2/(-c))/c-
        (2*a1^2/(-o)-2*a1^2/(-b))/(b-o)=
      -3*(a2/a1)*(a1/b-a1/c)+2*((a1/b)^2-(a1/c)^2)+2*(a1/o)*(a1/b-a1/c) := by
    intro a1 a2 b c o ha hb hc ho hco hbo
    have h1 : (2*a1^2/(-o)-2*a1^2/(-c))/(c-o)= -(2*a1^2/(c*o)) := by
      rw [div_eq_iff hco]
      field_simp
      ring
    have h2 : (2*a1^2/(-o)-2*a1^2/(-b))/(b-o)= -(2*a1^2/(b*o)) := by
      rw [div_eq_iff hbo]
      field_simp
      ring
    rw [h1,h2]
    field_simp
    ring
  have hk := key A1 A2 (A t-B t) (A t-C t) (A t-O t) (h.frzA_one_pos (hJ ht)).ne'
    (sub_ne_zero.mpr hAB) (sub_ne_zero.mpr hAC) (sub_ne_zero.mpr hAO)
    (by rw [show A t-C t-(A t-O t)=O t-C t by ring]; exact sub_ne_zero.mpr hOC)
    (by rw [show A t-B t-(A t-O t)=O t-B t by ring]; exact sub_ne_zero.mpr hOB)
  rw [show A t-C t-(A t-O t)=O t-C t by ring,show A t-B t-(A t-O t)=O t-B t by ring] at hk
  simp only [neg_sub] at hk
  exact congrArg (fun z=>intermediateCross (A t) (B t) (C t) (O t)*z) hk

end IGBlueprint.Lib.N3_2

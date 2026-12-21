import InteractingSLE.Spec.ZhanGT4.DualSeedFieldMark

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open Complex
open QuantumZipper (IsForwardSol fwdMap)
open InteractingSLE.ZhanGT4

namespace IGBlueprint.Lib.N3_2

/-- The actual own-coordinate derivatives in Zhan (4.19), (4.20),
(4.24), (4.25), and their product and difference consequences, for a
protected two-hull cell. The frozen-hull map and capacity rate come from
the native conformal-image theorem. -/
theorem intermediate_mark_calculus {W : ℝ→ℝ} {A : Set ℂ} {φ : ℂ→ℂ} {T : ℝ} {a W' : ℝ→ℝ}
    (h : OwnData W A φ T a W') {t : ℝ} (ht : t∈Icc (0:ℝ) T)
    {V : ℝ→ℝ} (hV : HasDerivWithinAt V (2/(V t-W t)) (Icc 0 T) t)
    {ρ η : ℝ} (hρ : 0<ρ) (hη : 0<η)
    (hclear : ∀ s∈Icc (max 0 (t-η)) (min T (t+η)),
      Disjoint (Metric.ball (V t:ℂ) ρ) ((fun z=>fwdMap W s z+W s) '' A))
    (hVW : V t≠W t) (hVF : (ownExt W W' a φ t (V t)).re≠W' (a t))
    {ζ : ℝ} {v : ℝ→ℂ} (hv : IsForwardSol W' ζ (a T) v) :
    let Aj := frzA W W' a φ 0
    let A1 := frzA W W' a φ 1
    let Bj := fun s=>(ownExt W W' a φ s (V s)).re
    let Bk := frzImg W' a ζ
    let Dj := fun s=>(deriv (ownExt W W' a φ s) (V s)).re
    let Dk := frzImgD W' a ζ
    HasDerivWithinAt Bj (2*A1 t^2/(Bj t-Aj t)) (Icc 0 T) t ∧
      HasDerivWithinAt Bk (2*A1 t^2/(Bk t-Aj t)) (Icc 0 T) t ∧
      HasDerivWithinAt Dj (Dj t*(-2*A1 t^2/(Bj t-Aj t)^2+2/(V t-W t)^2)) (Icc 0 T) t ∧
      HasDerivWithinAt Dk (-2*A1 t^2*Dk t/(Bk t-Aj t)^2) (Icc 0 T) t ∧
      HasDerivWithinAt (fun s=>Bj s-Bk s)
        (-2*A1 t^2*(Bj t-Bk t)/((Aj t-Bj t)*(Aj t-Bk t))) (Icc 0 T) t ∧
      HasDerivWithinAt (fun s=>Dj s*Dk s)
        (Dj t*Dk t*(-2*A1 t^2/(Bj t-Aj t)^2-2*A1 t^2/(Bk t-Aj t)^2+2/(V t-W t)^2)) (Icc 0 T) t := by
  dsimp only
  let Aj := frzA W W' a φ 0
  let A1 := frzA W W' a φ 1
  let Bj := fun s=>(ownExt W W' a φ s (V s)).re
  let Bk := frzImg W' a ζ
  let Dj := fun s=>(deriv (ownExt W W' a φ s) (V s)).re
  let Dk := frzImgD W' a ζ
  have hBj : HasDerivWithinAt Bj (2*A1 t^2/(Bj t-Aj t)) (Icc 0 T) t := by
    simpa [Aj,h.frzA_zero ht] using h.hasDerivWithinAt_markVal (J:=Icc 0 T) subset_rfl ht hV hρ hη hclear hVW hVF
  have hBk := h.hasDerivWithinAt_frzImg hv ht
  have hDj : HasDerivWithinAt Dj (Dj t*(-2*A1 t^2/(Bj t-Aj t)^2+2/(V t-W t)^2)) (Icc 0 T) t := by
    simpa [Aj,h.frzA_zero ht] using h.hasDerivWithinAt_markDeriv (J:=Icc 0 T) subset_rfl ht hV hρ hη hclear hVW hVF
  have hDk := h.hasDerivWithinAt_frzImgD hv ht
  refine ⟨hBj,hBk,hDj,hDk,?_,?_⟩
  have hj : Bj t-Aj t≠0 := by dsimp [Bj,Aj]; rw [h.frzA_zero ht]; exact sub_ne_zero.mpr hVF
  have hk : Bk t-Aj t≠0 := h.frzImg_sub_ne_zero hv ht
  · apply (hBj.sub hBk).congr_deriv
    change 2*A1 t^2/(Bj t-Aj t)-2*A1 t^2/(Bk t-Aj t)=
      -2*A1 t^2*(Bj t-Bk t)/((Aj t-Bj t)*(Aj t-Bk t))
    have hj' := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hj))
    have hk' := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hk))
    field_simp [hj,hk,hj',hk']
    ring
  · apply (hDj.mul hDk).congr_deriv
    change _=Dj t*Dk t*(-2*A1 t^2/(Bj t-Aj t)^2-2*A1 t^2/(Bk t-Aj t)^2+2/(V t-W t)^2)
    ring

end IGBlueprint.Lib.N3_2

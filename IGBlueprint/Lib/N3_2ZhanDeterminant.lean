import IGBlueprint.Lib.N3_2ZhanMarkCalculus

set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
open Set Filter Topology Complex
open QuantumZipper (IsForwardSol fwdMap)
open InteractingSLE.ZhanGT4

namespace IGBlueprint.Lib.N3_2

/-- The actual determinant factor of (4.26) in the own-coordinate time
of a pair of separated hulls. -/
theorem intermediate_determinant_deriv {W : ℝ → ℝ} {A : Set ℂ} {φ : ℂ → ℂ} {T : ℝ} {a W' : ℝ → ℝ}
    (h : OwnData W A φ T a W') {t : ℝ} (ht : t∈Icc (0:ℝ) T)
    {V : ℝ → ℝ} (hV : HasDerivWithinAt V (2/(V t-W t)) (Icc 0 T) t)
    {ρ η : ℝ} (hρ : 0<ρ) (hη : 0<η)
    (hclear : ∀ s∈Icc (max 0 (t-η)) (min T (t+η)),
      Disjoint (Metric.ball (V t:ℂ) ρ) ((fun z=>fwdMap W s z+W s) '' A))
    (hVW : V t≠W t) (hVF : (ownExt W W' a φ t (V t)).re≠W' (a t))
    {ζ : ℝ} {v : ℝ → ℂ} (hv : IsForwardSol W' ζ (a T) v)
    (hsep : (ownExt W W' a φ t (V t)).re≠frzImg W' a ζ t) :
    let Aj := frzA W W' a φ 0
    let A1 := frzA W W' a φ 1
    let Bj := fun s=>(ownExt W W' a φ s (V s)).re
    let Bk := frzImg W' a ζ
    let Dj := fun s=>(deriv (ownExt W W' a φ s) (V s)).re
    let Dk := frzImgD W' a ζ
    let D := fun s=>Dj s*Dk s/(Bj s-Bk s)^2
    HasDerivWithinAt D
      (D t*(-2*(A1 t/(Aj t-Bj t)-A1 t/(Aj t-Bk t))^2+2/(V t-W t)^2))
      (Icc 0 T) t := by
  intro Aj A1 Bj Bk Dj Dk D
  obtain ⟨_,_,_,_,hgap,hprod⟩ := intermediate_mark_calculus h ht hV hρ hη hclear hVW hVF hv
  have hj : Bj t-Aj t≠0 := by dsimp [Bj,Aj]; rw [h.frzA_zero ht]; exact sub_ne_zero.mpr hVF
  have hk : Bk t-Aj t≠0 := h.frzImg_sub_ne_zero hv ht
  have hj' := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hj))
  have hk' := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hk))
  have hg : Bj t-Bk t≠0 := sub_ne_zero.mpr hsep
  have hpow := hgap.pow 2
  have hdiv := hprod.div hpow (pow_ne_zero 2 hg)
  apply hdiv.congr_deriv
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  change ((Dj t*Dk t*(-2*A1 t^2/(Bj t-Aj t)^2-2*A1 t^2/(Bk t-Aj t)^2+2/(V t-W t)^2))*(Bj t-Bk t)^2-(Dj t*Dk t)*(2*(Bj t-Bk t)*(-2*A1 t^2*(Bj t-Bk t)/((Aj t-Bj t)*(Aj t-Bk t)))))/((Bj t-Bk t)^2)^2=
    (Dj t*Dk t/(Bj t-Bk t)^2)*(-2*(A1 t/(Aj t-Bj t)-A1 t/(Aj t-Bk t))^2+2/(V t-W t)^2)
  field_simp [hj,hk,hj',hk',hg,sub_ne_zero.mpr hVW]
  ring

end IGBlueprint.Lib.N3_2

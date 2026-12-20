import IGBlueprint.Lib.N3_2ZhanDensity

set_option autoImplicit false
noncomputable section
open Set

namespace IGBlueprint.Lib.N3_2

/-- The exact geometric identity needed to cancel the Gauss equation in
(4.31), for strictly ordered driver and force coordinates. -/
theorem crossRatio_gap_identity {a b c d A : ℝ} (hab : a<b) (hbc : b<c) (hcd : c<d) :
    let R := ((b-a)*(d-c))/((c-a)*(d-b))
    let p := A/(a-b)
    let q := A/(a-c)
    let t := A/(a-d)
    (p-q)*(R+1)/(R-1)=-(p+q)+2*t := by
  dsimp only
  have hx : a-b≠0 := sub_ne_zero.mpr hab.ne
  have hy : a-c≠0 := sub_ne_zero.mpr (hab.trans hbc).ne
  have hz : a-d≠0 := sub_ne_zero.mpr (hab.trans (hbc.trans hcd)).ne
  have hca : c-a≠0 := sub_ne_zero.mpr (hab.trans hbc).ne'
  have hdb : d-b≠0 := sub_ne_zero.mpr (hbc.trans hcd).ne'
  have hcb : c-b≠0 := sub_ne_zero.mpr hbc.ne'
  have hda : d-a≠0 := sub_ne_zero.mpr (hab.trans (hbc.trans hcd)).ne'
  have he : ((b-a)*(d-c))/((c-a)*(d-b))-1=-(c-b)*(d-a)/((c-a)*(d-b)) := by
    field_simp [hca,hdb]
    ring
  rw [he]
  field_simp [hx,hy,hz,hca,hdb,hcb,hda]
  ring

/-- The cross-ratio's normalized drift (4.28), written in terms of the
current chart derivative ratios p,q,u,t and original driver drift l. -/
theorem crossRatio_drift_algebra {k l p q u t : ℝ} :
    (p-q)*l+(k/2-3)*u*(p-q)+2*(p^2-q^2)+k*(q^2-p*q)+2*t*(p-q)=
    (p-q)*(l+(k/2-3)*u+2*(p+q)-k*q+2*t) := by ring

/-- The exact V factor has the drift (4.31) when its argument follows the
cross-ratio's one-coordinate diffusion and drift (4.27–4.28). -/
theorem intermediateV_crossRatio_drift {k ρ a b c d A l u : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hab : a<b) (hbc : b<c) (hcd : c<d) :
    let R := ((b-a)*(d-c))/((c-a)*(d-b))
    let p := A/(a-b)
    let q := A/(a-c)
    let t := A/(a-d)
    (deriv (intermediateV k ρ) R/intermediateV k ρ R)*R*
      ((p-q)*(l+(k/2-3)*u+2*(p+q)-k*q+2*t)) +
      k/2*(deriv (deriv (intermediateV k ρ)) R/intermediateV k ρ R)*(R*(p-q))^2 =
      intermediateG k ρ R/k*(p-q)*(l-(3-k/2)*(u-2*t))-ρ*(k-4-ρ)/(2*k)*(p-q)^2 := by
  dsimp only
  let R := ((b-a)*(d-c))/((c-a)*(d-b))
  let p := A/(a-b)
  let q := A/(a-c)
  let t := A/(a-d)
  have hR : R∈Ioo (0:ℝ) 1 := ⟨div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd))
    (mul_pos (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr (hbc.trans hcd))),
    (intermediate_crossRatio_bounds hab.le hbc hcd.le).2⟩
  obtain ⟨h₁,h₂⟩ := intermediateV_equations hk hk4 hρ hR
  have he : (p-q)*(R+1)/(R-1)=-(p+q)+2*t := crossRatio_gap_identity hab hbc hcd
  change (deriv (intermediateV k ρ) R/intermediateV k ρ R)*R*
      ((p-q)*(l+(k/2-3)*u+2*(p+q)-k*q+2*t)) +
      k/2*(deriv (deriv (intermediateV k ρ)) R/intermediateV k ρ R)*(R*(p-q))^2 = _
  rw [show deriv (intermediateV k ρ) R/intermediateV k ρ R*R=intermediateG k ρ R/k by simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h₁]
  rw [show k/2*(deriv (deriv (intermediateV k ρ)) R/intermediateV k ρ R)*(R*(p-q))^2 =
    (k/2*(deriv (deriv (intermediateV k ρ)) R/intermediateV k ρ R)*R^2)*(p-q)^2 by ring,h₂]
  have he' : (R+1)/(R-1)*(p-q)=-(p+q)+2*t := by simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using he
  change intermediateG k ρ R/k*((p-q)*(l+(k/2-3)*u+2*(p+q)-k*q+2*t)) +
    (((2-k/2)*(R+1)/(R-1)-k/2)*intermediateG k ρ R/k-ρ*(k-4-ρ)/(2*k))*(p-q)^2 =
      intermediateG k ρ R/k*(p-q)*(l-(3-k/2)*(u-2*t))-ρ*(k-4-ρ)/(2*k)*(p-q)^2
  linear_combination (2-k/2)*(intermediateG k ρ R/k)*(p-q)*he'

end IGBlueprint.Lib.N3_2

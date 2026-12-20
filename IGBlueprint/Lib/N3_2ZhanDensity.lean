import IGBlueprint.Lib.N3_2ZhanAxis
import IGBlueprint.Lib.N3_2ZhanVDeriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N3_2

/-- The cross-ratio of the four ordered real coordinates in (4.27).
It is in the half-open unit interval even on an axis. -/
theorem intermediate_crossRatio_bounds {a b c d : ℝ} (hab : a≤b) (hbc : b<c) (hcd : c≤d) :
    ((b-a)*(d-c))/((c-a)*(d-b))∈Ico (0:ℝ) 1 := by
  have hca : 0<c-a := sub_pos.mpr (hab.trans_lt hbc)
  have hdb : 0<d-b := sub_pos.mpr (hbc.trans_le hcd)
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)) (mul_pos hca hdb).le,?_⟩
  apply (div_lt_one (mul_pos hca hdb)).2
  have he : (c-a)*(d-b)-(b-a)*(d-c)=(c-b)*(d-a) := by ring
  have hp := mul_pos (sub_pos.mpr hbc) (sub_pos.mpr (hab.trans_lt (hbc.trans_le hcd)))
  linarith

/-- The actual one-coordinate density factor (4.10). -/
def intermediateOneFactor (k ρ a b c D : ℝ) : ℝ :=
    a^(-ρ/k)*b^(-(k-6-ρ)/k)*c^(-ρ*(k-6-ρ)/(2*k))*D^((ρ+2)*(k-6-ρ)/(4*k))

/-- The extended factor (4.36) has no singular seed-gap term. -/
def intermediateOneFactorExt (k ρ b c D : ℝ) : ℝ :=
    b^(-(k-6-ρ)/k)*c^(-ρ*(k-6-ρ)/(2*k))*D^((ρ+2)*(k-6-ρ)/(4*k))

/-- The scalar density (4.34) on the positive-time region, with the actual
Euler factor V. -/
def intermediateDensity (k ρ s r₁ r₂ D R N F : ℝ) : ℝ :=
    s^((ρ+2)*(k-6-ρ)/(2*k))*r₁*r₂*D^(-ρ*(k-4-ρ)/(4*k))*intermediateV k ρ R*
      N^((6-k)/(2*k))*F^(-(8-3*k)*(6-k)/(2*k))

/-- The continuous extension (4.37–4.38) after cancellation of the seed
gaps. E is the product of the two nonzero cross-gaps. -/
def intermediateDensityExt (k ρ s r₁ r₂ D R N F E L₁ L₂ : ℝ) : ℝ :=
    s^((ρ+2)*(k-6-ρ)/(2*k))*r₁*r₂*D^(-ρ*(k-4-ρ)/(4*k))*E^(-ρ/k)*intermediateU k ρ R*
      N^((6-k)/(2*k))*F^(-(8-3*k)*(6-k)/(2*k))*L₁^(ρ/k)*L₂^(ρ/k)

/-- The extended density is strictly positive throughout the protected
cross-ratio region, including zero own times. -/
theorem intermediateDensityExt_pos {k ρ s r₁ r₂ D R N F E L₁ L₂ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hs : 0<s) (h₁ : 0<r₁) (h₂ : 0<r₂)
    (hD : 0<D) (hR : R∈Icc (0:ℝ) 1) (hN : 0<N) (hF : 0<F) (hE : 0<E)
    (hL₁ : 0<L₁) (hL₂ : 0<L₂) : 0 < intermediateDensityExt k ρ s r₁ r₂ D R N F E L₁ L₂ := by
  unfold intermediateDensityExt
  have hU := intermediateU_pos hk hk4 hρ hR
  positivity

/-- The positive-time singular and extended expressions coincide exactly
when the two seed gaps are related to their images by divided differences. -/
theorem intermediateDensity_eq_ext {k ρ s r₁ r₂ D N F E g₁ g₂ L₁ L₂ : ℝ}
    (hE : 0<E) (hg₁ : 0<g₁) (hg₂ : 0<g₂) (hL₁ : 0<L₁) (hL₂ : 0<L₂) :
    intermediateDensity k ρ s (g₁^(-ρ/k)*r₁) (g₂^(-ρ/k)*r₂) D ((g₁*L₁)*(g₂*L₂)/E) N F=
      intermediateDensityExt k ρ s r₁ r₂ D ((g₁*L₁)*(g₂*L₂)/E) N F E L₁ L₂ := by
  unfold intermediateDensity intermediateDensityExt intermediateV
  have hpow : (((g₁*L₁)*(g₂*L₂))/E)^(ρ/k)=
      g₁^(ρ/k)*L₁^(ρ/k)*g₂^(ρ/k)*L₂^(ρ/k)*E^(-ρ/k) := by
    rw [Real.div_rpow (by positivity) hE.le,Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hg₁.le hL₁.le,Real.mul_rpow hg₂.le hL₂.le,neg_div,Real.rpow_neg hE.le]
    ring
  rw [hpow]
  simp only [neg_div,Real.rpow_neg hg₁.le,Real.rpow_neg hg₂.le]
  field_simp [(Real.rpow_pos_of_pos hg₁ (ρ/k)).ne',(Real.rpow_pos_of_pos hg₂ (ρ/k)).ne']

/-- The Itô drift of the one-coordinate factor (4.11), after inserting the
original one-coordinate force drift and the two ordinary gap equations.
The variables X,Y are signed gaps from driver to seed and remote mark. -/
theorem intermediateOneFactor_ito_algebra {k ρ X Y : ℝ} (hk : k≠0) (hX : X≠0) (hY : Y≠0) :
    let a := -ρ/k
    let b := -(k-6-ρ)/k
    let c := -ρ*(k-6-ρ)/(2*k)
    let d := (ρ+2)*(k-6-ρ)/(4*k)
    let l := ρ/X+(k-6-ρ)/Y
    a*(l/X+(2-k/2)/X^2)+b*(l/Y+(2-k/2)/Y^2)+c*(-2/(X*Y))+d*(-2/Y^2)+
      k/2*(a/X+b/Y)^2=ρ*(k-4-ρ)/(2*k*X^2) := by
  dsimp only
  field_simp [hk,hX,hY]
  ring

end IGBlueprint.Lib.N3_2

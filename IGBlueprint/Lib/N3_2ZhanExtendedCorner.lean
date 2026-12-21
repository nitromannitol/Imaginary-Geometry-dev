import IGBlueprint.Lib.N3_2ZhanCornerGeometry
import IGBlueprint.Lib.N3_2ZhanSeedSlopes

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- Seed-gap-free corner formula, continuous through either entrance
axis. The two slope factors are actual holomorphic divided
differences in the own coordinates. -/
def cornerDensityExt (k ρ s r₁ r₂ L₁ L₂ : ℝ) (d : IntermediateCorner) : ℝ :=
  intermediateDensityExt k ρ s r₁ r₂ d.det d.cross d.noise (Real.exp d.logF)
    (|(d.A-d.C)*(d.O-d.B)|) L₁ L₂

theorem cornerDensityExt_swap (k ρ s r₁ r₂ L₁ L₂ : ℝ) (d : IntermediateCorner) (z : ℝ) :
    cornerDensityExt k ρ s r₂ r₁ L₂ L₁ (d.swap z)=cornerDensityExt k ρ s r₁ r₂ L₁ L₂ d := by
  obtain ⟨hD,hR,hN,hF⟩ := intermediate_corner_swap d z
  have hE : ((d.swap z).A-(d.swap z).C)*((d.swap z).O-(d.swap z).B)=
      (d.A-d.C)*(d.O-d.B) := by simp [IntermediateCorner.swap];ring
  unfold cornerDensityExt
  rw [hD,hR,hN,hF,hE]
  unfold intermediateDensityExt
  ring

/-- The cross-ratio product factors into the two own seed gaps, their
genuine divided-difference slopes, and the two opposite cross gaps. -/
theorem intermediate_cross_eq_slopes {d : IntermediateCorner} {g₁ g₂ L₁ L₂ : ℝ}
    (hAB : d.A≤d.B) (hBC : d.B<d.C) (hCO : d.C≤d.O)
    (h₁ : |d.A-d.B|=g₁*L₁) (h₂ : |d.O-d.C|=g₂*L₂) :
    d.cross=((g₁*L₁)*(g₂*L₂))/|(d.A-d.C)*(d.O-d.B)| := by
  have hAC : d.A-d.C<0 := sub_neg.2 (hAB.trans_lt hBC)
  have hOB : 0<d.O-d.B := sub_pos.2 (hBC.trans_le hCO)
  have hACOB : (d.A-d.C)*(d.O-d.B)<0 := mul_neg_of_neg_of_pos hAC hOB
  have hAB' : d.A-d.B≤0 := sub_nonpos.2 hAB
  have hOC' : 0≤d.O-d.C := sub_nonneg.2 hCO
  rw [abs_of_nonpos hAB'] at h₁
  rw [abs_of_nonneg hOC'] at h₂
  unfold IntermediateCorner.cross intermediateCross
  rw [←h₁,←h₂,abs_of_neg hACOB]
  ring

/-- Exact matching of the extended and original density at every
strictly positive two-time corner. -/
theorem cornerDensity_eq_ext {k ρ s r₁ r₂ g₁ g₂ L₁ L₂ : ℝ} {d : IntermediateCorner}
    (hAB : d.A<d.B) (hBC : d.B<d.C) (hCO : d.C<d.O)
    (hg₁ : 0<g₁) (hg₂ : 0<g₂) (hL₁ : 0<L₁) (hL₂ : 0<L₂)
    (h₁ : |d.A-d.B|=g₁*L₁) (h₂ : |d.O-d.C|=g₂*L₂) :
    cornerDensity k ρ s (g₁^(-ρ/k)*r₁) (g₂^(-ρ/k)*r₂) d=
      cornerDensityExt k ρ s r₁ r₂ L₁ L₂ d := by
  have hE : 0<|(d.A-d.C)*(d.O-d.B)| := abs_pos.2 (mul_ne_zero
    (sub_ne_zero.mpr (hAB.trans hBC).ne) (sub_ne_zero.mpr (hBC.trans hCO).ne'))
  unfold cornerDensity cornerDensityExt
  rw [intermediate_cross_eq_slopes hAB.le hBC hCO.le h₁ h₂]
  exact intermediateDensity_eq_ext hE hg₁ hg₂ hL₁ hL₂

/-- On the first axis, the physical factors reduce to the single
unfrozen chart and its positive remote gaps. The extended density
equals one including zero force. -/
theorem cornerDensityExt_first_axis {k ρ s g d A : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hs : 0<s) (hg : 0<g) (hd : 0<d) (hA : 0<A) {z : ℝ} :
    cornerDensityExt k ρ s (s^(-((ρ+2)*(k-6-ρ)/(2*k))))
      (g^(-(k-6-ρ)/k)*d^(-ρ*(k-6-ρ)/(2*k))*A^((ρ+2)*(k-6-ρ)/(4*k)))
      A 1 ⟨z,z+g,z,z+d,A,1,A,1,0⟩=1 := by
  -- On the axis the unfrozen seed lies strictly between its remote
  -- source and driver; the cross determinants use its two gaps.
  have hcross : intermediateCross z z (z+d) (z+g)=0 := by simp [intermediateCross]
  have hdet : (⟨z,z+g,z,z+d,A,1,A,1,0⟩:IntermediateCorner).det=A/d^2 := by
    unfold IntermediateCorner.det
    simp only [mul_one]
    congr 1
    ring
  have hnoise : (⟨z,z+g,z,z+d,A,1,A,1,0⟩:IntermediateCorner).noise=A/g^2 := by
    unfold IntermediateCorner.noise
    simp only [mul_one]
    congr 1
    ring
  have hE : |(z-(z+d))*(z+g-z)|=d*g := by
    rw [show (z-(z+d))*(z+g-z)=-(d*g) by ring,abs_neg,abs_of_pos (mul_pos hd hg)]
  unfold cornerDensityExt intermediateDensityExt
  rw [hdet,hnoise,show (⟨z,z+g,z,z+d,A,1,A,1,0⟩:IntermediateCorner).cross=0 from hcross,
    intermediateU_zero hk hk4 hρ]
  simp only [Real.exp_zero,Real.one_rpow,mul_one]
  rw [hE,Real.rpow_neg hs.le]
  have hAxis := intermediate_density_axis (ρ:=ρ) hk.ne' hg hd hA
  have he : s^((ρ+2)*(k-6-ρ)/(2*k))*(s^((ρ+2)*(k-6-ρ)/(2*k)))⁻¹=1 :=
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hs _).ne'
  rw [he,one_mul]
  convert hAxis using 1 <;> ring

end IGBlueprint.Lib.N3_2

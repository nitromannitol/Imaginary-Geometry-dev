import IGBlueprint.Lib.N3_2ZhanFieldJets

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

/-- The two-driver logarithmic correction is exactly the logarithm of
Zhan's positive N/F factor, with its genuine Schwarzian integral. -/
theorem exp_intermediateNFLog {k A A1 O O1 L : ℝ}
    (hA1 : 0<A1) (hO1 : 0<O1) (hAO : A≠O) :
    Real.exp (intermediateNFLog k A A1 O O1 L)=
      (A1*O1/(A-O)^2)^((6-k)/(2*k))*(Real.exp L)^(-(8-3*k)*(6-k)/(2*k)) := by
  have hGap : A-O≠0 := sub_ne_zero.mpr hAO
  unfold intermediateNFLog
  rw [Real.rpow_def_of_pos (div_pos (mul_pos hA1 hO1) (sq_pos_of_ne_zero hGap)),
    Real.rpow_def_of_pos (Real.exp_pos L),Real.log_div (mul_ne_zero hA1.ne' hO1.ne') (pow_ne_zero 2 hGap),
    Real.log_mul hA1.ne' hO1.ne',Real.log_pow,Real.log_exp,←Real.exp_add]
  congr 1
  ring

/-- On separated positive times the own-coordinate log-field is the
actual density (4.34) after dividing by the two factors constant in
its own time. No new logarithmic normalization enters the Itô proof. -/
theorem exp_intermediateLogField {k ρ P Q Z J D O O1 C B L A A1 x s r₂ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hXP : x≠P) (hXQ : x≠Q) (hZ : Z≠0) (hJ : 0<J) (hD : 0<D)
    (hA1 : 0<A1) (hO1 : 0<O1) (hAO : A≠O)
    (hR : intermediateCross A B C O∈Ioo (0:ℝ) 1) :
    s^((ρ+2)*(k-6-ρ)/(2*k))*r₂*
      Real.exp (intermediateLogField k ρ P Q Z J D O O1 C B L A A1 x)=
      intermediateDensity k ρ s (intermediateOneFactor k ρ |x-P| |x-Q| |Z| J) r₂ D
        (intermediateCross A B C O) (A1*O1/(A-O)^2) (Real.exp L) := by
  have hv := intermediateV_pos hk hk4 hρ hR
  unfold intermediateLogField intermediateDensity
  rw [Real.exp_add,Real.exp_add,Real.exp_sub,
    exp_intermediateOneLog (sub_ne_zero.mpr hXP) (sub_ne_zero.mpr hXQ) hZ hJ,
    exp_intermediateNFLog hA1 hO1 hAO,Real.exp_log hv]
  rw [Real.rpow_def_of_pos hD]
  have hE : Real.exp (ρ*(k-4-ρ)/(4*k)*Real.log D)=
      (Real.exp (Real.log D*(-ρ*(k-4-ρ)/(4*k))))⁻¹ := by
    rw [←Real.exp_neg]
    congr 1;ring
  rw [hE]
  field_simp [Real.exp_ne_zero (Real.log D*(-ρ*(k-4-ρ)/(4*k)))] <;> ring

end IGBlueprint.Lib.N3_2

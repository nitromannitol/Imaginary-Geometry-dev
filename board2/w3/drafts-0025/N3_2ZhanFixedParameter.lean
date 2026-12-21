import IGBlueprint.Lib.N3_2ZhanOwnParameter
import IGBlueprint.Lib.N3_2ZhanNFActual
import IGBlueprint.Lib.N3_2ZhanVActual
import IGBlueprint.Lib.N3_2ZhanOneTimeJet
import IGBlueprint.Lib.N3_2ZhanDeterminant

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE.ZhanGT4
open QuantumZipper (fwdMap IsForwardSol)
namespace IGBlueprint.Lib.N3_2

/-- The ten actual parameters constant in the free spatial coordinate
of the one-time logarithmic density. -/
def intermediateFixedParameter (W W' a V Q J : ℝ→ℝ) (φ : ℂ→ℂ) (ζ ζ₀ : ℝ) (s : ℝ) : Fin 10→ℝ :=
  let B := (ownExt W W' a φ s (V s)).re
  let C := frzImg W' a ζ s
  let D := (deriv (ownExt W W' a φ s) (V s)).re*frzImgD W' a ζ s/(B-C)^2
  ![V s,Q s,V s-Q s,J s,D,frzImg W' a ζ₀ s,frzImgD W' a ζ₀ s,C,B,frzLogF W W' a φ s]

/-- Its exact time derivative at positive times, calculated using the
original force ODE, the native seam-map calculus, and the Schwarzian
rate. -/
def intermediateFixedParameterTime (W W' a V Q J : ℝ→ℝ) (φ : ℂ→ℂ) (ζ ζ₀ : ℝ) (s : ℝ) : Fin 10→ℝ :=
  let m := intermediateFixedParameter W W' a V Q J φ ζ ζ₀ s
  let A := frzA W W' a φ 0 s
  let A1 := frzA W W' a φ 1 s
  ![2/(V s-W s),2/(Q s-W s),-2*(V s-Q s)/((V s-W s)*(Q s-W s)),
    -2*J s/(Q s-W s)^2,
    m 4*(-2*(A1/(A-m 8)-A1/(A-m 7))^2+2/(V s-W s)^2),
    2*A1^2/(m 5-A),-2*A1^2*m 6/(m 5-A)^2,2*A1^2/(m 7-A),2*A1^2/(m 8-A),frzRate W W' a φ s]

theorem intermediateFixedParameter_hasDerivWithinAt {W W' a V Q J : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : ℝ}
    (h : OwnData W K φ T a W') {t : ℝ} (ht : t∈Icc (0:ℝ) T)
    (hV : HasDerivWithinAt V (2/(V t-W t)) (Icc 0 T) t)
    (hQ : HasDerivWithinAt Q (2/(Q t-W t)) (Icc 0 T) t)
    (hJ : HasDerivWithinAt J (-2*J t/(Q t-W t)^2) (Icc 0 T) t)
    {ρ η : ℝ} (hρ : 0<ρ) (hη : 0<η)
    (hclear : ∀ s∈Icc (max 0 (t-η)) (min T (t+η)),
      Disjoint (ball (V t:ℂ) ρ) ((fun z=>fwdMap W s z+W s) '' K))
    (hVW : V t≠W t) (hQW : Q t≠W t) (hVF : (ownExt W W' a φ t (V t)).re≠W' (a t))
    {ζ ζ₀ : ℝ} {z z₀ : ℝ→ℂ} (hz : IsForwardSol W' ζ (a T) z)
    (hz₀ : IsForwardSol W' ζ₀ (a T) z₀)
    (hBC : (ownExt W W' a φ t (V t)).re≠frzImg W' a ζ t) :
    HasDerivWithinAt (intermediateFixedParameter W W' a V Q J φ ζ ζ₀)
      (intermediateFixedParameterTime W W' a V Q J φ ζ ζ₀ t) (Icc 0 T) t := by
  obtain ⟨hB,hC,_,_,_,_⟩ := intermediate_mark_calculus h ht hV hρ hη hclear hVW hVF hz
  have hD := intermediate_determinant_deriv h ht hV hρ hη hclear hVW hVF hz hBC
  have hO := h.hasDerivWithinAt_frzImg hz₀ ht
  have hO1 := h.hasDerivWithinAt_frzImgD hz₀ ht
  have hF := h.hasDerivWithinAt_frzLogF ht
  have hGap : HasDerivWithinAt (fun t=>V t-Q t)
      (-2*(V t-Q t)/((V t-W t)*(Q t-W t))) (Icc 0 T) t := by
    apply (hV.sub hQ).congr_deriv
    field_simp [sub_ne_zero.mpr hVW,sub_ne_zero.mpr hQW] <;> ring
  apply hasDerivWithinAt_pi.2
  intro i
  fin_cases i <;> simp only [intermediateFixedParameter,intermediateFixedParameterTime,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  · exact hV
  · exact hQ
  · exact hGap
  · exact hJ
  · exact hD
  · exact hO
  · exact hO1
  · exact hC
  · exact hB
  · exact hF

end IGBlueprint.Lib.N3_2

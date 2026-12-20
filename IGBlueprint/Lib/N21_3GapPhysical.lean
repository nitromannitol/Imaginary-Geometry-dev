import IGBlueprint.Lib.N21_3GapCalc
import IGBlueprint.Lib.N21_3SlopeIto

set_option autoImplicit false
noncomputable section
open Set Complex
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

def gapNoise (p : Seed) (e : PlaneRay) (u : ℝ) : ℝ := -Real.sin (e.X u)/cc p

def gapDrift (p : Seed) (e : PlaneRay) (u : ℝ) : ℝ :=
    (cc p+uu p)/cc p*(1+Real.cos (e.X u))+Real.cos (e.X u)/(2*cc p^2)+p.b/cc p*Real.sin (e.X u)

theorem cis_eq_trig (w : ℝ) : cis w = ⟨Real.cos w,Real.sin w⟩ := by
  apply Complex.ext <;> simp [cis,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]

theorem physicalSlope_normSq (p : Seed) (e : PlaneRay) (t : ℝ) :
    Complex.normSq (physicalSlope p e t)=cc p^2+uu p^2+2*cc p*uu p*Real.cos (e.X t) := by
  have hh := normSq_circ_sum (cc p) (uu p) (-e.U t) (-e.V t)
  have hθ : -e.U t - -e.V t=e.X t := by unfold PlaneRay.V;ring
  rw [hθ] at hh
  simpa [physicalSlope,circ,cis] using hh

theorem gapMap_physical (p : Seed) (e : PlaneRay) (t : ℝ) (hc : cc p≠0) (hu : uu p≠0)
    (x : ModeIndex → ℝ) (hR : x (some 0)=(physicalSlope p e t).re) (hI : x (some 1)=(physicalSlope p e t).im) :
    gapMap p x=1-Real.cos (e.X t) := by
  rw [gapMap,hR,hI]
  simp only [pow_two]
  rw [← Complex.normSq_apply,physicalSlope_normSq]
  field_simp
  ring

theorem slope_noise_dot (p : Seed) (e : PlaneRay) (t : ℝ) :
    (physicalSlope p e t).re*slopeNoise e t (some 0)+(physicalSlope p e t).im*slopeNoise e t (some 1)=uu p*Real.sin (e.X t) := by
  have he : e.V t-e.U t=e.X t := by unfold PlaneRay.V;ring
  rw [← he,Real.sin_sub]
  simp [physicalSlope,slopeNoise,chartCLM,cis_eq_trig,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

theorem slope_noise_sq (e : PlaneRay) (t : ℝ) :
    (slopeNoise e t (some 0))^2+(slopeNoise e t (some 1))^2=1 := by
  simp [slopeNoise,chartCLM,cis_eq_trig,Complex.mul_re,Complex.mul_im]

theorem slope_drift_dot (p : Seed) (e : PlaneRay) (t : ℝ) :
    (physicalSlope p e t).re*slopeDrift p e t (some 0)+(physicalSlope p e t).im*slopeDrift p e t (some 1)=
      -(Complex.normSq (physicalSlope p e t)+p.A*(cc p+uu p*Real.cos (e.X t))+p.b*uu p*Real.sin (e.X t)) := by
  have he : e.V t-e.U t=e.X t := by unfold PlaneRay.V;ring
  rw [← he,Real.sin_sub,Real.cos_sub,Complex.normSq_apply]
  simp [slopeDrift,chartCLM,physicalSlope,cis_eq_trig,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  linear_combination -p.A*cc p*(Real.sin_sq_add_cos_sq (e.U t))

theorem fderiv_gap_physical (p : Seed) (e : PlaneRay) (t : ℝ) (hu : uu p≠0)
    (x : ModeIndex → ℝ) (hR : x (some 0)=(physicalSlope p e t).re) (hI : x (some 1)=(physicalSlope p e t).im) :
    fderiv ℝ (gapMap p) x (slopeNoise e t)=gapNoise p e t := by
  rw [fderiv_gapMap,hR,hI,slope_noise_dot,gapNoise]
  simp [div_eq_mul_inv, mul_inv_rev,hu]
  field_simp

theorem itoGen_gap_physical (p : Seed) (hp : p.good) (e : PlaneRay) (t : ℝ) (hu : uu p≠0)
    (x : ModeIndex → ℝ) (hR : x (some 0)=(physicalSlope p e t).re) (hI : x (some 1)=(physicalSlope p e t).im) :
    itoGen (gapMap p) x (slopeDrift p e t) (fun i j=>slopeNoise e t i*slopeNoise e t j)=gapDrift p e t := by
  have hc := (cc_pos p hp.1).ne'
  have hA : p.A=uu p-cc p+1/(2*cc p) := by linarith [drift_identity p hp.1]
  rw [itoGen_rank_one,fderiv_gapMap,fderiv2_gapMap,hR,hI,slope_drift_dot,slope_noise_sq,physicalSlope_normSq,gapDrift,hA]
  field_simp [hu,hc]
  ring

end IGBlueprint.Lib.N21_3

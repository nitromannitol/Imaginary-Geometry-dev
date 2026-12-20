import IGBlueprint.Lib.N21_3SlopeCalc
import IGBlueprint.Lib.N21_3AppendChart

set_option autoImplicit false
noncomputable section
open Set Complex
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

def physicalSlope (p : Seed) (e : PlaneRay) (u : ℝ) : ℂ := (cc p:ℂ)*cis (e.U u)+(uu p:ℂ)*cis (e.V u)

theorem slopeMap_physical (p : Seed) (e : PlaneRay) (u C : ℝ) (hC : C≠0)
    (x : ChartIndex → ℝ) (ht : x (.inr none)=u)
    (hR : x (.inl (some 0))=(actualFirst p e u).im/2*C)
    (hI : x (.inl (some 1))=(actualFirst p e u).re/2*C)
    (hkR : x (.inr (some 0))=(kCoef e u).re) (hkI : x (.inr (some 1))=(kCoef e u).im)
    (i : Fin 2) : slopeMap p C i x=chartCLM i (physicalSlope p e u) := by
  fin_cases i
  all_goals simp [slopeMap,slopeLinear,clockCLM,coord,chartCLM,ht,hR,hI,hkR,hkI,actualFirst,physicalSlope,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Real.exp_neg,← Complex.ofReal_exp]
  all_goals field_simp [hC,(Real.exp_pos u).ne']
  all_goals ring

def chartNoise (C : ℝ) (e : PlaneRay) (u : ℝ) : ChartIndex → ℝ := Sum.elim (jointNoise C e u) (fun _=>0)

def chartDrift (e : PlaneRay) (u : ℝ) : ChartIndex → ℝ := Sum.elim (fun _=>0) (fun i=>i.elim 1 (fun j=>chartCLM j (kVel e u)))

theorem cis_inward_re_im (e : PlaneRay) {u : ℝ} (hu : 0≤u) :
    (cis (e.U u)).re=Real.cos ((e.inward 0).W u.toNNReal) ∧
    (cis (e.U u)).im= -Real.sin ((e.inward 0).W u.toNNReal) := by
  have hh := cis_neg_inward e 0 u.toNNReal
  rw [zero_add,Real.coe_toNNReal _ hu] at hh
  rw [← hh]
  simp [cis,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]

theorem transformed_noise_physical (p : Seed) (e : PlaneRay) (u C : ℝ) (hu : 0≤u) (hC : C≠0)
    (x : ChartIndex → ℝ) (ht : clockCLM x=u) (i : ModeIndex) :
    fderiv ℝ (transformed p C i) x (chartNoise C e u)=i.elim 1 (fun j=>chartCLM j (I*cis (e.U u))) := by
  rw [fderiv_transformed_noise _ _ _ _ _ (by rfl),ht]
  cases i with
  | none=>rfl
  | some j=>
    have hc := cis_inward_re_im e hu
    fin_cases j <;> simp [slopeLinear,coord,chartNoise,jointNoise,centerCrossDens,chartCLM,Complex.mul_re,Complex.mul_im,hc.1,hc.2,Real.exp_neg]
    all_goals field_simp [hC,(Real.exp_pos u).ne']

theorem transformed_drift_physical (p : Seed) (e : PlaneRay) (u C : ℝ) (x : ChartIndex → ℝ)
    (ht : clockCLM x=u) (hs : ∀ j,slopeMap p C j x=chartCLM j (physicalSlope p e u)) (i : ModeIndex) :
    fderiv ℝ (transformed p C i) x (chartDrift e u)=i.elim 0 (fun j=> -chartCLM j (physicalSlope p e u+((p.A:ℂ)+I*p.b)*cis (e.U u))) := by
  rw [fderiv_transformed_drift _ _ _ _ _ (by rfl)]
  cases i with
  | none=>rfl
  | some j=>
    have h := hs j
    simp only [slopeMap,ht] at h
    simp only [Option.elim_some,clockCLM,coord,ContinuousLinearMap.proj_apply,chartDrift,Sum.elim_inr,Option.elim_none,one_mul]
    have ht' : x (.inr none)=u := ht
    rw [ht',mul_sub,h]
    fin_cases j <;> simp [slopeLinear,coord,chartDrift,chartCLM,kVel,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,ht,Real.exp_neg,← Complex.ofReal_exp]
    all_goals field_simp [(Real.exp_pos u).ne']
    all_goals ring

end IGBlueprint.Lib.N21_3

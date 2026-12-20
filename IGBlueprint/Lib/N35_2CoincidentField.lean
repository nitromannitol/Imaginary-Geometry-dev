import IGBlueprint.Lib.N35_2Coincident
import IGBlueprint.DiskMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneRad

def shiftedFusionConstant (a : CircleWord) (q C : ℝ) : ℝ :=
  C+(∑ i, a.ρ i*a.offset i)/(2*Real.sqrt q)

abbrev fusedWord (a : CircleWord) := CircleWord.one a.w a.w a.total

theorem zero_gap_raw_angle {a : CircleWord} (h : ∀ i, a.gap i = 0) (i : a.Idx) :
    a.v i = a.w-a.offset i := by
  have he := h i
  unfold CircleWord.gap at he
  linarith

theorem zero_gap_cis {a : CircleWord} (h : ∀ i, a.gap i = 0) (i : a.Idx) :
    cis (-a.v i) = cis (-a.w) := by
  rw [zero_gap_raw_angle h i,show -(a.w-a.offset i) = -a.w+a.offset i by ring,
    IGBlueprint.Lib.N21_1.cis_add]
  simp [CircleWord.offset,IGBlueprint.Lib.N21_1.cis_int]

theorem fused_harmonic_eq {a : CircleWord} (h : ∀ i, a.gap i = 0) {q : ℝ} (hq : 0 < q) (C : ℝ) :
    a.harmonic q C = (fusedWord a).harmonic q (shiftedFusionConstant a q C) := by
  funext z
  have hsum : (∑ i, a.ρ i*a.v i) = a.total*a.w-∑ i,a.ρ i*a.offset i := by
    simp_rw [zero_gap_raw_angle h,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,CircleWord.total]
  have harg : (∑ i, a.ρ i/Real.sqrt q*(1-z*cis (-a.v i)).arg) =
      a.total/Real.sqrt q*(1-z*cis (-a.w)).arg := by
    simp_rw [zero_gap_cis h,div_mul_eq_mul_div,←Finset.sum_div,←Finset.sum_mul,CircleWord.total]
  unfold CircleWord.harmonic
  rw [hsum,harg]
  simp only [fusedWord,one_v,one_ρ]
  change C-(a.w+(a.total*a.w-∑ i,a.ρ i*a.offset i)/2)/Real.sqrt q-
    2/Real.sqrt q*(1-z*cis (-a.w)).arg-a.total/Real.sqrt q*(1-z*cis (-a.w)).arg =
      shiftedFusionConstant a q C-(a.w+(∑ _ : Fin 1,a.total*a.w)/2)/Real.sqrt q-
      2/Real.sqrt q*(1-z*cis (-a.w)).arg-(∑ _ : Fin 1,a.total/Real.sqrt q*(1-z*cis (-a.w)).arg)
  simp [shiftedFusionConstant]
  field_simp [Real.sqrt_ne_zero'.2 hq]
  ring

theorem expanded_innovation_eq (a : CircleWord) (r : Radial) (q b : ℝ) (t : ℝ≥0) :
    (expandCoincident a r).innovation a q b t = r.innovation (fusedWord a) q b t := by
  unfold Radial.innovation
  simp only [expandCoincident_gap,←Finset.sum_mul,fusedWord,one_ρ,radial_gap_one]
  change (r.W t-a.w+a.total*cotInt r.oneGap t/2)/Real.sqrt q-b*t =
    (r.W t-a.w+(∑ _ : Fin 1,a.total)*cotInt r.oneGap t/2)/Real.sqrt q-b*t
  simp

theorem expanded_residual_eq (a : CircleWord) (r : Radial) (t : ℝ≥0) :
    (expandCoincident a r).residual t = r.residual t := rfl

theorem expanded_poisson_eq (a : CircleWord) (r : Radial) (t : ℝ≥0) :
    (expandCoincident a r).poisson t = r.poisson t := rfl

end IGBlueprint.Lib.N35_2

import IGBlueprint.Lib.N37_4FinGau
import IGBlueprint.Lib.N9_5G
import IGBlueprint.Lib.N22_1KernLoc
import IGBlueprint.Lib.N22_1FinInv
import IGBlueprint.Lib.N22_1FinAC

/-!
# Node 37.4, `LocalStep`: shifts of a field with Gaussian characters

`ν` is a law of fields on `U` with the characters of a Gaussian field with mean `M` and the Green form of `A ⊆ U`. `cm_gau`: the density of
the law shifted by a Green potential. `char_shift`: if a bounded function is almost surely unchanged by the shifts by `ψ / (n + 1)`, its product
with a character changes under `ψ` as the expectation does. `ae_shift`: these shifts keep the null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper.CameronMartin
open IGBlueprint.Lib.N22_1Fin (dirFld dirFld_apply cis_add' norm_cis)
open IGBlueprint.Lib.N25_2 (ev measurable_ev)

variable {U A : Window} {ν : Measure (Fld U)} [IsProbabilityMeasure ν] {M : Fld U}
  (hU : ZBAdmissible U) (hAU : A ≤ U) (hc : Gau A ν (fun T => T) M)
include hU hAU hc

/-- **The density of the shifted law.** -/
theorem cm_gau (f : Test U) {G : Fld U} (hG : ∀ g : Test U, G g = greenCov (points A) f g) :
    ν.map (· + G) = weight ν (fun T => Real.exp (dev (fun T => T) M f T - greenCov (points A) f f / 2)) := by
  let X : Test U → Fld U → ℝ := fun φ T => dev (fun T => T) M φ T
  have hXm : ∀ φ, Measurable (X φ) := fun φ => measurable_dev measurable_id φ
  have hXg : IsGaussianProcess X ν := dev_process hU hAU (h := fun T => T) measurable_id hc fun φ => φ
  have hX0 : ∀ φ, ∫ T, X φ T ∂ν = 0 := fun φ => dev_mean hU hAU (h := fun T => T) measurable_id hc φ
  have hsupp : (Finsupp.single f (1 : ℝ)).support = {f} := Finsupp.support_single _ one_ne_zero
  have hcs : ∀ j, covShift X ν (Finsupp.single f 1) j = greenCov (points A) f j := fun j => by
    simp only [covShift, covK, hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    exact Eq.trans (covariance_comm _ _) (dev_cov hU hAU (h := fun T => T) measurable_id hc _ _)
  have hcn : covNorm X ν (Finsupp.single f 1) = greenCov (points A) f f := by
    simp only [covNorm, hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    exact hcs f
  have hcomb : ∀ T : Fld U, QuantumZipper.CameronMartin.comb X (Finsupp.single f 1) T = X f T := fun T => by
    simp only [QuantumZipper.CameronMartin.comb, hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
  have hcm := map_tiltMeasure_path hXg hXm hX0 (Finsupp.single f 1)
  have hA : Measurable fun (T : Fld U) (j : Test U) => X j T := measurable_pi_iff.2 hXm
  have hF : Measurable fun (T : Fld U) (j : Test U) => X j T + covShift X ν (Finsupp.single f 1) j :=
    measurable_pi_iff.2 fun j => (hXm j).add_const _
  have hS : Measurable fun (v : Test U → ℝ) (j : Test U) => v j + M j := measurable_pi_iff.2 fun j => (measurable_pi_apply j).add_const _
  apply N9_5.fld_eq_of_map_ev
  have L : (ν.map (· + G)).map ev = ν.map (fun (T : Fld U) (j : Test U) => X j T + covShift X ν (Finsupp.single f 1) j + M j) := by
    rw [Measure.map_map measurable_ev (N25_2.measurable_add_fld G)]
    congr 1
    funext T j
    show T j + G j = (T j - M j) + covShift X ν (Finsupp.single f 1) j + M j
    rw [hG, hcs]
    ring
  have R : (weight ν (fun T => Real.exp (dev (fun T => T) M f T - greenCov (points A) f f / 2))).map ev =
      (ν.map (fun (T : Fld U) (j : Test U) => X j T + covShift X ν (Finsupp.single f 1) j)).map
        (fun (v : Test U → ℝ) (j : Test U) => v j + M j) := by
    rw [← hcm, Measure.map_map hS hA]
    unfold weight tiltMeasure
    congr 1
    · funext T j
      show T j = (T j - M j) + M j
      ring
    · congr 1
      funext T
      show ENNReal.ofReal (Real.exp (X f T - greenCov (points A) f f / 2)) =
        ((Real.exp (QuantumZipper.CameronMartin.comb X (Finsupp.single f 1) T - covNorm X ν (Finsupp.single f 1) / 2)).toNNReal : ℝ≥0∞)
      rw [hcomb, hcn]
      rfl
  rw [L, R, Measure.map_map hS hF]
  rfl

/-- The exponential moments. -/
theorem dev_exp (φ : Test U) (a : ℝ) : Integrable (fun T => Real.exp (a * dev (fun T => T) M φ T)) ν := by
  have hm : Measurable (dev (fun T : Fld U => T) M φ) := measurable_dev measurable_id φ
  have h1 : Integrable (fun x : ℝ => Real.exp (a * x)) (ν.map (dev (fun T => T) M φ)) := by
    rw [dev_law hU hAU (h := fun T => T) measurable_id hc φ]; exact integrable_exp_mul_gaussianReal a
  exact (integrable_map_measure (by fun_prop) hm.aemeasurable).1 h1

section Shift

variable (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (hψ : tsupport ψ.1 ⊆ points A)

/-- the test which gives the shift by `ψ` -/
def lapOf (U : Window) (f : ℂ → ℝ) : Test U := asTest U (negLap f)

omit [IsProbabilityMeasure ν] hc in
include hψ in
theorem green_lapOf (φ : Test U) : greenCov (points A) (lapOf U ψ.1) φ = ∫ z, ψ.1 z * φ z := by
  have h1 : ψ.1 ∈ zeroSpace (A : Set ℂ) := ⟨ψ.2.1, ψ.2.2.1, hψ⟩
  have h2 : lapOf U ψ.1 = cmTestOn (⟨ψ.1, N26_1Fin.zs_mono hAU h1⟩ : zsSub (U : Set ℂ)) :=
    N26_1Fin.asTest_negLap (⟨ψ.1, N26_1Fin.zs_mono hAU h1⟩ : zsSub (U : Set ℂ))
  rw [h2, N26_1Fin.coe_cmTestOn]
  exact N26_1Fin.greenCov_lap hU hAU h1 φ

omit [IsProbabilityMeasure ν] hc in
include hψ in
theorem green_dir (s : ℝ) (φ : Test U) : dirFld U ψ s φ = greenCov (points A) (s • lapOf U ψ.1 : Test U) φ := by
  rw [N26_1Fin.greenCov_smul_left hU hAU, green_lapOf hU hAU ψ hψ, dirFld_apply]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

include hψ in
/-- **The shifts keep the null sets.** -/
theorem ae_shift (s : ℝ) {q : Fld U → Prop} (h : ∀ᵐ T ∂ν, q T) : ∀ᵐ T ∂ν, q (T + dirFld U ψ s) := by
  have h1 := cm_gau hU hAU hc (s • lapOf U ψ.1) (green_dir hU hAU ψ hψ s)
  have hac : ν.map (· + dirFld U ψ s) ≪ ν := by rw [h1]; exact withDensity_absolutelyContinuous _ _
  exact ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable (hac.ae_le h)

include hψ in
/-- The change of variables. -/
theorem int_shift (s : ℝ) {F : Fld U → ℂ} (hF : Measurable F) : ∫ T, F (T + dirFld U ψ s) ∂ν =
    ∫ T, F T * Complex.exp (s * dev (fun T => T) M (lapOf U ψ.1) T) * Complex.exp (-(s ^ 2 * greenCov (points A) (lapOf U ψ.1) (lapOf U ψ.1) / 2 : ℝ)) ∂ν := by
  have h1 := cm_gau hU hAU hc (s • lapOf U ψ.1) (green_dir hU hAU ψ hψ s)
  have hm : Measurable fun T : Fld U => T + dirFld U ψ s := N25_2.measurable_add_fld _
  have e1 : ∫ T, F (T + dirFld U ψ s) ∂ν = ∫ T, F T ∂ν.map (· + dirFld U ψ s) := (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
  have hd : Measurable fun T : Fld U => Real.exp (dev (fun T => T) M (s • lapOf U ψ.1) T -
      greenCov (points A) (s • lapOf U ψ.1 : Test U) (s • lapOf U ψ.1 : Test U) / 2) :=
    Real.measurable_exp.comp ((measurable_dev measurable_id _).sub_const _)
  have e2 : weight ν (fun T => Real.exp (dev (fun T => T) M (s • lapOf U ψ.1) T -
      greenCov (points A) (s • lapOf U ψ.1 : Test U) (s • lapOf U ψ.1 : Test U) / 2)) =
      ν.withDensity fun T => ((Real.exp (dev (fun T => T) M (s • lapOf U ψ.1) T -
        greenCov (points A) (s • lapOf U ψ.1 : Test U) (s • lapOf U ψ.1 : Test U) / 2)).toNNReal : ℝ≥0∞) := rfl
  rw [e1, h1, e2, integral_withDensity_eq_integral_smul hd.real_toNNReal]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  have e3 : dev (fun T => T) M (s • lapOf U ψ.1) T = s * dev (fun T => T) M (lapOf U ψ.1) T := by
    unfold dev; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have e4 : greenCov (points A) (s • lapOf U ψ.1 : Test U) (s • lapOf U ψ.1 : Test U) =
      s ^ 2 * greenCov (points A) (lapOf U ψ.1) (lapOf U ψ.1) := by
    rw [N26_1Fin.greenCov_smul_left hU hAU, N26_1Fin.greenCov_comm hU hAU, N26_1Fin.greenCov_smul_left hU hAU]; ring
  show (Real.exp _).toNNReal • F T = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, Complex.real_smul, e3, e4, sub_eq_add_neg, Real.exp_add]
  push_cast
  ring_nf

include hψ in
/-- **An invariant function and the characters.** -/
theorem char_shift {b : Fld U → ℂ} (hb : Measurable b) {C : ℝ} (hC : ∀ T, ‖b T‖ ≤ C)
    (hinv : ∀ n : ℕ, ∀ᵐ T ∂ν, b (T + dirFld U ψ (1 / ((n : ℝ) + 1))) = b T) (χ : Test U) :
    ∫ T, b T * cis (T χ) * cis (dev (fun T => T) M (lapOf U ψ.1) T) ∂ν = (∫ T, b T * cis (T χ) ∂ν) *
      Complex.exp (-(greenCov (points A) (lapOf U ψ.1) (lapOf U ψ.1) / 2 : ℝ) - (∫ z, χ z * ψ.1 z : ℝ)) := by
  set L := lapOf U ψ.1
  set X : Fld U → ℝ := dev (fun T => T) M L with hX
  set v := greenCov (points A) L L
  set I := ∫ z, χ z * ψ.1 z
  have hXm : Measurable X := measurable_dev measurable_id _
  have hf : Measurable fun T : Fld U => b T * cis (T χ) := hb.mul (N22_1Kern.measurable_cisp χ)
  have hlim : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Complex.ofReal_zero] at this
      exact this
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact Complex.ofReal_ne_zero.2 this.ne'
  have h1 := N22_1Fin.exp_everywhere (μ := ν) (X := X) (f := fun T => b T * cis (T χ)) hXm.aemeasurable (dev_exp hU hAU hc L)
    hf.aestronglyMeasurable (C := C) (ae_of_all _ fun T => by rw [norm_mul, norm_cis, mul_one]; exact hC T)
    (c := ∫ T, b T * cis (T χ) ∂ν) (a := (v / 2 : ℝ)) (b := Complex.I * (I : ℝ))
    (hlim.frequently (Frequently.of_forall fun n => ?_)) Complex.I
  · have e : ∀ T : Fld U, cis (X T) = Complex.exp (Complex.I * X T) := fun T => by unfold cis; rw [mul_comm]
    simp only [e]
    rw [h1]
    congr 2
    rw [Complex.I_sq, mul_comm (Complex.I * _) Complex.I, ← mul_assoc, Complex.I_mul_I]
    push_cast; ring
  · set s : ℝ := 1 / ((n : ℝ) + 1)
    have h2 := int_shift hU hAU hc ψ hψ s hf
    have h3 : ∫ T, b (T + dirFld U ψ s) * cis ((T + dirFld U ψ s) χ) ∂ν = cis (s * I) * ∫ T, b T * cis (T χ) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hinv n] with T hT
      show b (T + dirFld U ψ s) * cis (T χ + dirFld U ψ s χ) = _
      rw [hT, cis_add', dirFld_apply]
      ring
    rw [h3, integral_mul_const] at h2
    have h4 : Complex.exp (-(s ^ 2 * v / 2 : ℝ)) ≠ 0 := Complex.exp_ne_zero _
    have h5 : ∫ T, b T * cis (T χ) * Complex.exp (s * X T) ∂ν = (cis (s * I) * ∫ T, b T * cis (T χ) ∂ν) * Complex.exp ((s ^ 2 * v / 2 : ℝ)) := by
      rw [h2, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    refine Eq.trans h5 ?_
    unfold cis
    rw [mul_comm (Complex.exp _) (∫ T, _ ∂ν), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring

end Shift

end IGBlueprint.Lib.N37_4Fin

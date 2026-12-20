import IGBlueprint.Fields
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint

/-- Every fixed field test of the actual GFF has all finite moments. -/
theorem gff_test_memLp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}
    {m : ℂ → ℝ} (hh : GFF P h m) (φ : HTest) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => h ω φ) p P := by
  letI : IsProbabilityMeasure P := hh.1
  have hL := (hh.2.2.gaussian.hasGaussianLaw_eval φ).memLp hp
  exact (hL.add (memLp_const (∫ z, m z*φ z))).ae_eq (ae_of_all _ fun ω => by simp)

/-- The product of two tested field values is square integrable, as required
by the reverse-martingale transfer of conditional second moments. -/
theorem gff_product_memLp_two {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → HField} {m : ℂ → ℝ} (hh : GFF P h m) (φ ψ : HTest) :
    MemLp (fun ω => h ω φ*h ω ψ) 2 P := by
  letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have h : (4⁻¹ + 4⁻¹ : ℝ≥0) = 2⁻¹ := by norm_num
    simpa [ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),ENNReal.coe_inv_two] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h⟩
  exact (gff_test_memLp hh ψ (p := 4) (by norm_num)).mul' (gff_test_memLp hh φ (p := 4) (by norm_num))

end IGBlueprint.Lib.N29_4

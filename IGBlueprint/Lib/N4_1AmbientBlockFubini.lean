import IGBlueprint.Lib.N2_2Act
import Mathlib.MeasureTheory.Integral.Prod

/-! Spatial integration commutes with the actual block-average stopped
predictable sum, including the last partially stopped increment. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Avg
variable {Ω Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsFiniteMeasure Q]
  {X : ℝ≥0 → Ω → ℝ}

/-- The moving-average block coefficient is the spatial integral
of the pointwise coefficients. -/
theorem ambient_avgB_integral (g : ℝ × Z → ℝ) (hg : Measurable g) {K : ℝ}
    (hb : ∀ p, |g p| ≤ K) (n i : ℕ) :
    avgB n (fun u => ∫ z,g (u,z) ∂Q) i =
      ∫ z, avgB n (fun u => g (u,z)) i ∂Q := by
  let μ := volume.restrict (Ioc (grid n (i-1)) (grid n i))
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hint : Integrable g (μ.prod Q) :=
    Integrable.of_bound hg.aestronglyMeasurable K (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hb p)
  have he := integral_prod_symm _ hint
  have he' := integral_prod _ hint
  unfold avgB
  have hle := grid_mono n (Nat.sub_le i 1)
  simp_rw [intervalIntegral.integral_of_le hle]
  rw [integral_div,← he,he']

/-- Interchange the spatial integral and exact stopped predictable
sums for each path, using ordinary Fubini on the finite time blocks. -/
theorem ambient_predSum_spatial_integral (g : Ω × Z → ℝ → ℝ)
    (hg : ∀ ω, Measurable fun p : ℝ × Z => g (ω,p.2) p.1)
    {K : ℝ} (hb : ∀ p u, |g p u| ≤ K) (n : ℕ) (ω : Ω) :
    predSum X (fun ω u => ∫ z,g (ω,z) u ∂Q) n ω =
      ∫ z,predSum X (fun ω => g (ω,z)) n ω ∂Q := by
  unfold predSum elemSum coef
  have hread (i : ℕ) : avgB n (fun u => ∫ z,g (ω,z) u ∂Q) i =
      ∫ z,avgB n (g (ω,z)) i ∂Q :=
    ambient_avgB_integral (fun p => g (ω,p.2) p.1) (hg ω) (fun p => hb (ω,p.2) p.1) n i
  have hi (i : ℕ) : Integrable (fun z => avgB n (g (ω,z)) i) Q := by
    let μ := volume.restrict (Ioc (grid n (i-1)) (grid n i))
    haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have hG : Integrable (fun p : ℝ × Z => g (ω,p.2) p.1) (μ.prod Q) :=
      Integrable.of_bound (hg ω).aestronglyMeasurable K
        (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hb (ω,p.2) p.1)
    unfold avgB
    simp_rw [intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le i 1))]
    exact hG.integral_prod_right.div_const _
  rw [integral_finsetSum _ (fun i _ => (hi i).mul_const _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hread,integral_mul_const]

end IGBlueprint.Lib.N4_1

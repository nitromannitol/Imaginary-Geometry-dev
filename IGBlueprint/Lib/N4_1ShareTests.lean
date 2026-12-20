import IGBlueprint.Lib.N4_1ShareKernel
import IGBlueprint.Lib.N2_2Law

/-! A common sealed law can be retained in test coordinates. It suffices to
verify the characteristic functional for finite linear combinations, even if
the decomposition is only defined separately at each observed segment. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex

namespace IGBlueprint.Lib.N4_1

open IGBlueprint LQGMetric

def testWave (J : Finset CoordJ) (u : CoordJ → ℝ) (x : CoordJ → ℝ) : ℂ :=
  cexp (I * ((∑ j ∈ J, u j * x j : ℝ) : ℂ))

theorem testWave_add (J : Finset CoordJ) (u x y : CoordJ → ℝ) :
    testWave J u (x + y) = testWave J u x * testWave J u y := by
  simp only [testWave, Pi.add_apply, mul_add, Finset.sum_add_distrib, ofReal_add, Complex.exp_add]

/-- Characteristic functions of arbitrary finite test combinations for the
field given the segment. The sealed part includes the field lost on the trace. -/
def SplitTests {U V : Window} (μ : Measure (Fld U)) (α : Measure (Fld V))
    (f : Fld V → CoordJ → ℝ) (P : Measure (CoordJ → ℝ)) : Prop :=
  ∀ (J : Finset CoordJ) (u : CoordJ → ℝ),
    (∫ T, testWave J u (pairJ U T) ∂μ) =
      (∫ T, testWave J u (f T) ∂α) * ∫ y, testWave J u y ∂P

theorem coord_law_of_split {U V : Window} {μ : Measure (Fld U)} {α : Measure (Fld V)}
    {f : Fld V → CoordJ → ℝ} {P : Measure (CoordJ → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure α] [IsProbabilityMeasure P]
    (hf : Measurable f) (h : SplitTests μ α f P) :
    μ.map (pairJ U) = (α.prod P).map (fun p => f p.1 + p.2) := by
  classical
  have hm : Measurable (fun p : Fld V × (CoordJ → ℝ) => f p.1 + p.2) :=
    (hf.comp measurable_fst).add measurable_snd
  refine N2_2Law.map_eq_of_cf (measurable_pairJ U) hm ?_
  intro J u
  change (∫ T, testWave J u (pairJ U T) ∂μ) =
    ∫ p, testWave J u (f p.1 + p.2) ∂α.prod P
  simp_rw [testWave_add]
  exact (h J u).trans (integral_prod_mul (fun T => testWave J u (f T)) (testWave J u)).symm

theorem ac_of_split_tests {U V : Window} {μ ν : Measure (Fld U)} {α β : Measure (Fld V)}
    {f : Fld V → CoordJ → ℝ} {P : Measure (CoordJ → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure P]
    (hα : α ≪ β) (hf : Measurable f) (hμ : SplitTests μ α f P) (hν : SplitTests ν β f P) :
    μ ≪ ν :=
  ac_of_common_reading (P := P) (f := fun p => f p.1 + p.2) hα
    ((hf.comp measurable_fst).add measurable_snd)
    (coord_law_of_split hf hμ) (coord_law_of_split hf hν)

end IGBlueprint.Lib.N4_1

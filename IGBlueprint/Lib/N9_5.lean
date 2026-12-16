import IGBlueprint.Lib.N25_2Markov
import LQGMetric.Field.ZeroBoundaryAffine
import LQGMetric.Field.MarkovAdm

/-!
# Node 9.5, first part: the strip fields are probability laws

`Vstrip = {|Re z| < 1}` is restated here as `strip` (same body; the Lib file cannot import
`S09Tilt`). The strip is zero-boundary admissible (`zbAdmissible_strip`): its translate by `3`
misses the unit circle (Leo's `zbAdmissible_of_disjoint_sphere`), and admissibility transfers
back along the translation (conformal invariance of the dual norm, Leo's `dualNormSq_affine`,
as in `zbAdmissible_of_isBounded`). Hence `gffLaw strip m` is a probability measure for the two
vertical means (`prob_up`, `prob_down`), and so is every image of it under an a.e.-measurable
path map (`prob_map`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N9_5

open IGBlueprint LQGMetric QuantumZipper

/-- `Vstrip` of `S09Tilt` (same body). -/
def strip : Window := win {z : ℂ | |z.re| < 1}

/-- `verticalMean` of `S09Tilt` (same body). -/
def vMean (a b : ℝ) (z : ℂ) : ℝ := (-a) * (1 - z.re) / 2 + b * (1 + z.re) / 2

theorem mem_strip {x : ℂ} (hx : x ∈ points strip) : |x.re| < 1 := by
  have h : x ∈ interior {z : ℂ | |z.re| < 1} := hx
  have h' : x ∈ {z : ℂ | |z.re| < 1} := interior_subset h
  exact h'

theorem disjoint_strip_three :
    Disjoint ((affOpens 1 3 strip : TopologicalSpace.Opens ℂ) : Set ℂ) (Metric.sphere 0 1) := by
  rw [Set.disjoint_left]
  intro x hx hs
  have h1 : |(affMap 1 3 x).re| < 1 := mem_strip hx
  have h2 : (affMap 1 3 x).re = x.re - 3 := by
    simp [affMap, sub_eq_add_neg]
  rw [h2, abs_lt] at h1
  have h3 : ‖x‖ = 1 := by simpa using hs
  have h4 := (le_abs_self x.re).trans (Complex.abs_re_le_norm x)
  linarith [h1.1]

/-- **The strip is zero-boundary admissible.** -/
theorem zbAdmissible_strip : ZBAdmissible strip := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hadm := MarkovAdm.zbAdmissible_of_disjoint_sphere disjoint_strip_three
  intro φ
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  have hKU : tsupport φ ⊆ closure (strip : Set ℂ) := φ.tsupport_subset.trans subset_closure
  have hpos := (K3.isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  have hneg := (K3.isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg).1
  have fin : ∀ {μ' μ : Measure ℂ}, AffRel 1 3 strip μ' μ →
      dualNormSq (affOpens 1 3 strip) (zeroSpace (affOpens 1 3 strip)) μ' < ⊤ →
      dualNormSq strip (zeroSpace strip) μ < ⊤ := fun h hlt => by
    rw [dualNormSq_affine h1 h] at hlt
    simpa using hlt
  exact ⟨⟨hpos, ⟨_, hK, hKU, testMeasPos_compl_tsupport φ⟩,
      fin (affRel_testMeasPos h1 φ) (hadm (zbPull 1 3 h1 φ)).1.2.2⟩,
    ⟨hneg, ⟨_, hK, hKU, testMeasNeg_compl_tsupport φ⟩,
      fin (affRel_testMeasNeg h1 φ) (hadm (zbPull 1 3 h1 φ)).2.2.2⟩⟩

theorem continuous_vMean (a b : ℝ) : Continuous (vMean a b) := by
  unfold vMean
  exact ((continuous_const.mul (continuous_const.sub Complex.continuous_re)).div_const _).add
    ((continuous_const.mul (continuous_const.add Complex.continuous_re)).div_const _)

theorem prob_up (a b : ℝ) : IsProbabilityMeasure (gffLaw strip (vMean a b)) :=
  N25_2.isProbabilityMeasure_gffLaw zbAdmissible_strip
    ((continuous_vMean a b).locallyIntegrable.locallyIntegrableOn _)

theorem prob_down (a b : ℝ) : IsProbabilityMeasure (gffLaw strip fun z => -vMean a b z) :=
  N25_2.isProbabilityMeasure_gffLaw zbAdmissible_strip
    ((continuous_vMean a b).neg.locallyIntegrable.locallyIntegrableOn _)

/-- Every image of a strip field law is a probability measure (Mathlib's `map` of a
probability measure is one, also for a map that is not a.e.-measurable). -/
theorem prob_map {X : Type} [MeasurableSpace X] {m : ℂ → ℝ}
    (hP : IsProbabilityMeasure (gffLaw strip m)) (F : Fld strip → X) :
    IsProbabilityMeasure ((gffLaw strip m).map F) :=
  inferInstance

theorem prob_map_up {X : Type} [MeasurableSpace X] (a b : ℝ) (F : Fld strip → X) :
    IsProbabilityMeasure ((gffLaw strip (vMean a b)).map F) :=
  prob_map (prob_up a b) F

theorem prob_map_down {X : Type} [MeasurableSpace X] (a b : ℝ) (F : Fld strip → X) :
    IsProbabilityMeasure ((gffLaw strip fun z => -vMean a b z).map F) :=
  prob_map (prob_down a b) F

end IGBlueprint.Lib.N9_5

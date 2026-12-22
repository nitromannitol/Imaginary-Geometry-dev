import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3Forward
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N25_2Pin

/-! 25.3: admissible characters determine the pinned measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PinExt {g : Gauge} (hg : g.plane) {W : Window} (hw : (points W).Nonempty)
    {μ ν : Measure (Fld W)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ φ : Test W, g.frequencies φ →
      (∫ F, IGBlueprint.cis (F φ) ∂μ) = ∫ F, IGBlueprint.cis (F φ) ∂ν) :
    μ.map g.pin = ν.map g.pin := by
  set α : Test W := IGBlueprint.unitTest W with hα
  have hα1 : IGBlueprint.mass α = 1 := N25_2Pin.mass_unitTest hw
  cases g with
  | absolute => exact absurd hg id
  | constants =>
    have hpin : Measurable (Gauge.constants.pin : Fld W → Fld W) := N25_2Pin.measurable_pin_constants
    refine fld_measure_ext fun Φ => ?_
    have hm : IGBlueprint.mass (Φ - IGBlueprint.mass Φ • α) = 0 := by
      rw [N21_2.mass_eq_window, map_sub, map_smul, ← N21_2.mass_eq_window,
        ← N21_2.mass_eq_window, hα1, smul_eq_mul, mul_one, sub_self]
    have hmeas : Measurable fun T : Fld W => Complex.exp (Complex.I * (T Φ : ℂ)) :=
      (Complex.measurable_ofReal.comp (measurable_distOn_apply Φ)).const_mul _ |>.cexp
    have e : ∀ T : Fld W, Complex.exp (Complex.I * (Gauge.constants.pin T Φ : ℂ)) =
        IGBlueprint.cis (T (Φ - IGBlueprint.mass Φ • α)) := by
      intro T
      unfold IGBlueprint.cis
      rw [mul_comm, N25_2Pin.pin_constants_apply, map_sub, map_smul, smul_eq_mul,
        mul_comm (IGBlueprint.mass Φ)]
    rw [integral_map hpin.aemeasurable hmeas.aestronglyMeasurable,
      integral_map hpin.aemeasurable hmeas.aestronglyMeasurable]
    simp_rw [e]
    exact he _ hm
  | turns r =>
    have hr : 0 < r := hg
    set red : Fld W → ModField W r := reduceField r with hred
    have hredm : Measurable red := fun s hs => hs
    have huniv : μ univ = ν univ := by
      have h0 : Gauge.frequencies (Gauge.turns r) (0 : Test W) := by
        refine ⟨0, ?_⟩
        have : IGBlueprint.mass (0 : Test W) = 0 := by
          rw [N21_2.mass_eq_window, map_zero]
        rw [this]; simp
      have h1 := he 0 h0
      have e : ∀ T : Fld W, IGBlueprint.cis (T (0 : Test W)) = 1 := fun T => by
        rw [map_zero]; simp [IGBlueprint.cis]
      simp_rw [e] at h1
      rw [integral_const, integral_const, Complex.real_smul, Complex.real_smul, mul_one,
        mul_one, Complex.ofReal_inj] at h1
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1
    by_cases h0 : μ univ = 0
    · have hμ : μ = 0 := Measure.measure_univ_eq_zero.1 h0
      have hν : ν = 0 := Measure.measure_univ_eq_zero.1 (huniv ▸ h0)
      rw [hμ, hν]
    set c : ℝ≥0∞ := (μ univ)⁻¹ with hc
    have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
    have hct : c ≠ ∞ := ENNReal.inv_ne_top.2 h0
    have hprob : ∀ κ : Measure (Fld W), κ univ = μ univ →
        IsProbabilityMeasure (c • κ.map red) := by
      intro κ hκ
      refine ⟨?_⟩
      rw [Measure.smul_apply, Measure.map_apply hredm MeasurableSet.univ, preimage_univ, hκ,
        smul_eq_mul, hc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]
    haveI := hprob μ rfl
    haveI := hprob ν huniv.symm
    have key : c • μ.map red = c • ν.map red := by
      refine N21_2.modField_unique_of_characters hr hα1 fun ψ hψ => ?_
      have hcomp : (fun F : Fld W => (red F).character ψ) = fun F => IGBlueprint.cis (F ψ) :=
        funext fun F => N21_2.character_reduce_window hr hα1 hψ F
      have hchm : Measurable fun x : ModField W r => x.character ψ := by
        intro s hs
        change MeasurableSet ((fun F : Fld W => (red F).character ψ) ⁻¹' s)
        rw [hcomp]
        exact ((continuous_cis'.measurable).comp (measurable_distOn_apply ψ)) hs
      have hint : ∀ κ : Measure (Fld W), (∫ x, x.character ψ ∂(κ.map red)) =
          ∫ F, IGBlueprint.cis (F ψ) ∂κ := by
        intro κ
        rw [integral_map hredm.aemeasurable hchm.aestronglyMeasurable, hcomp]
      rw [integral_smul_measure, integral_smul_measure, hint, hint, he ψ hψ]
    have key' : μ.map red = ν.map red := by
      have h := congrArg (fun κ => c⁻¹ • κ) key
      simpa only [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul] using h
    have hrep : Measurable fun x : ModField W r => x.rep := N21_2.measurable_rep_window hr hα1
    have e : ((Gauge.turns r).pin : Fld W → Fld W) = (fun x : ModField W r => x.rep) ∘ red := rfl
    rw [e, ← Measure.map_map hrep hredm, ← Measure.map_map hrep hredm, key']

end IGBlueprint.Lib.N25_3

import IGBlueprint.Lib.N11_1FinGlue
import IGBlueprint.Rectangles
import IGBlueprint.Lib.N11_4Rdd2Ana
import IGBlueprint.Lib.N36_3NullAnalytic
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Node 11.4: facts on measures for the middle of the redrawn chord

`flip_map`: the law with the density `exp g`, moved by a map with a left inverse, seen from the other side. `ae_map_ana`: an analytic
condition which holds at almost every image holds almost surely for the image law. `cutKer`: the kernel of the tested and read chords. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib.N11_4Rdd2

variable {X Y Z T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]

theorem flip_density {ν μ : Measure X} {g : X → ℝ} (h : logDensity ν μ g) : μ = weight ν fun x => Real.exp (-g x) := by
  obtain ⟨hg, -, e⟩ := h
  have m1 : Measurable fun x => ENNReal.ofReal ((Real.exp ∘ g) x) := (Real.measurable_exp.comp hg).ennreal_ofReal
  have m2 : Measurable fun x => ENNReal.ofReal (Real.exp (-g x)) := (Real.measurable_exp.comp hg.neg).ennreal_ofReal
  rw [e]
  unfold weight
  rw [← withDensity_mul _ m1 m2]
  refine (withDensity_one (μ := μ)).symm.trans (congrArg _ (funext fun x => ?_))
  show 1 = ENNReal.ofReal (Real.exp (g x)) * ENNReal.ofReal (Real.exp (-g x))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

theorem flip_map {ν μ : Measure X} {g : X → ℝ} {f : X → Y} {r : Y → X} (hf : Measurable f) (hr : Measurable r) (h : logDensity ν μ g)
    (hi : ∀ᵐ x ∂ν, r (f x) = x) : μ.map f = weight (ν.map f) fun y => Real.exp (-g (r y)) := by
  have m : Measurable fun y => ENNReal.ofReal (Real.exp (-g (r y))) := (Real.measurable_exp.comp (h.1.comp hr).neg).ennreal_ofReal
  refine Eq.trans ?_ (N11_1FinDefs.map_weight hf m)
  congr 1
  refine (flip_density h).trans (withDensity_congr_ae ?_)
  filter_upwards [hi] with x hx
  show _ = ENNReal.ofReal (Real.exp (-g (r (f x))))
  rw [hx]

theorem ana_null [StandardBorelSpace Y] {S : Set Y} (h : Ana S) (μ : Measure Y) [IsFiniteMeasure μ] : NullMeasurableSet S μ := by
  let _ := upgradeStandardBorel Y
  exact N36_3.nullMeasurableSet_of_analytic μ h.analyticSet

theorem ae_map_ana [StandardBorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} (hf : Measurable f) {S : Set Y} (hS : Ana S)
    (h : ∀ᵐ x ∂μ, f x ∈ S) : ∀ᵐ y ∂μ.map f, y ∈ S := by
  have : NullMeasurableSet Sᶜ (μ.map f) := (ana_null hS _).compl
  refine (Measure.map_apply₀ hf.aemeasurable this).trans ?_
  exact h

/-- The kernel `K`, tested by `Kp` at `σ z` and read by `rd`. -/
theorem cutKer (K : Kernel Z X) [IsFiniteKernel K] {σ : Z → T} (hσ : Measurable σ) {Kp : Set (T × X)} (hK : MeasurableSet Kp)
    {rd : T × X → Y} (hr : Measurable rd) : ∃ K' : Kernel Z Y, IsFiniteKernel K' ∧
      ∀ z, K' z = ((K z).restrict {m | (σ z, m) ∈ Kp}).map fun m => rd (σ z, m) := by
  have ms : Measurable fun y : Z × X => (σ y.1, y.2) := (hσ.comp measurable_fst).prodMk measurable_snd
  have mS : MeasurableSet {y : Z × X | (σ y.1, y.2) ∈ Kp} := ms hK
  have mr : Measurable fun y : Z × X => rd (σ y.1, y.2) := hr.comp ms
  refine ⟨((Kernel.id ×ₖ K).restrict mS).map fun y => rd (σ y.1, y.2), Kernel.IsFiniteKernel.map _ _, fun z => ?_⟩
  ext B hB
  have m1 : Measurable fun m => rd (σ z, m) := hr.comp measurable_prodMk_left
  rw [Kernel.map_apply' _ mr _ hB, Kernel.restrict_apply' _ _ _ (mr hB), Kernel.id_prod_apply' _ _ ((mr hB).inter mS),
    Measure.map_apply m1 hB, Measure.restrict_apply (m1 hB)]
  rfl

end IGBlueprint.Lib.N11_4Rdm2

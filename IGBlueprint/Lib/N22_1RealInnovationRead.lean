import IGBlueprint.Lib.N22_1RealInnovation
import IGBlueprint.Lib.N20_0RandomGap

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 QuantumZipper.RS

/-- The full real innovation reads the stopped future Brownian path
on a fixed interval, extended constantly beyond that interval. -/
theorem measurable_real_innovation_path {Ω : Type} [mΩ : MeasurableSpace Ω]
    (G : Filtration ℝ≥0 mΩ) (B : ℝ≥0→Ω→ℝ) (hB : ∀ x,Continuous (B · x))
    {s t : ℝ≥0} (hst : s≤t) :
    let X (u : ℝ≥0) (x : Ω) := B (min (s+u) t) x-B s x
    let hX (x : Ω) : Continuous (X · x) :=
      ((hB x).comp ((continuous_const.add continuous_id).min continuous_const)).sub continuous_const
    Measurable[allRealInnovation G B s t] (toCPath X hX) := by
  intro X hX
  apply @measurable_toCPath Ω (allRealInnovation G B s t) X ?_ hX
  intro u
  have hu : min (s+u) t∈Icc s t :=
    ⟨le_min (le_add_of_nonneg_right (show 0≤u from u.2)) hst,min_le_right _ _⟩
  exact Measurable.of_comap_le ((le_iSup (fun v : Icc s t=>observed (realIncrement B s v)) ⟨_,hu⟩).trans le_sup_right)

end IGBlueprint.Lib.N22_1

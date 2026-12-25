import MoTWeld.Defs

/-!
# The times at which the curve runs along the banks of a bead

The banks of a bead are measurable and run in the unit interval, so the length read on the time line is carried by the unit interval. A measure
there is determined by its image under an injective change of time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld

/-- The banks of a bead with its geometry run in the open time line. -/
theorem bank_mem {B : QuantumBead} {A : Curve} (g : B.geometry A) (s : Side) (y : ℝ) : B.bank s y ∈ unitInterval := by
  obtain ⟨-, p, a, b, U, F, -, -, -, hab, h⟩ := g
  obtain ⟨u, -, -, hu, hy, -⟩ := h.2.2.2.2.2.2.2 s
  rw [hy y]
  have : u (if s = .left then -y else y) ∈ Ioo (a s) (b s) := hu ▸ mem_range_self _
  exact ⟨((hab s).1.trans this.1).le, (this.2.trans (hab s).2.2).le⟩

/-- The banks of a bead with its geometry are measurable. -/
theorem measurable_bank {B : QuantumBead} {A : Curve} (g : B.geometry A) (s : Side) : Measurable (B.bank s) := by
  obtain ⟨-, p, a, b, U, F, -, -, -, hab, h⟩ := g
  obtain ⟨u, hc, -, -, hy, -⟩ := h.2.2.2.2.2.2.2 s
  have e : B.bank s = fun y => u (if s = .left then -y else y) := funext hy
  rw [e]
  cases s
  · exact (hc.comp continuous_neg).measurable
  · simpa using hc.measurable

/-- The length of a shore, read on the time line, is carried by the unit interval. -/
theorem alongShore_carried {γ : ℝ} {A : Curve} {h : PlaneField} {D : ℕ → QuantumBead} (r : resolvesBeads γ A h D) (s : Side) :
    alongShore γ D s unitIntervalᶜ = 0 := by
  have hm : MeasurableSet (unitInterval : Set ℝ)ᶜ := measurableSet_Icc.compl
  unfold alongShore
  rw [Measure.sum_apply _ hm, ENNReal.tsum_eq_zero]
  intro n
  rw [Measure.map_apply (measurable_bank (r.2.1 n).1.1 s) hm]
  have : (D n).bank s ⁻¹' unitIntervalᶜ = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => hy (bank_mem (r.2.1 n).1.1 s y)
  rw [this, measure_empty]

/-- A measure on the time line is determined by its image under an injective change of time. -/
theorem eq_of_map_eq {θ : ℝ → ℝ} (hθ : Measurable θ) (hi : InjOn θ unitInterval) {μ ν : Measure ℝ} (hμ : μ unitIntervalᶜ = 0)
    (hν : ν unitIntervalᶜ = 0) (h : μ.map θ = ν.map θ) : μ = ν := by
  have key : ∀ (κ : Measure ℝ), κ unitIntervalᶜ = 0 → ∀ S, MeasurableSet S → κ S = κ.map θ (θ '' (S ∩ unitInterval)) := by
    intro κ hκ S hS
    have hT : MeasurableSet (θ '' (S ∩ unitInterval)) :=
      (hS.inter measurableSet_Icc).image_of_measurable_injOn hθ (hi.mono inter_subset_right)
    rw [Measure.map_apply hθ hT]
    have h1 : ∀ T : Set ℝ, κ T = κ (T ∩ unitInterval) := fun T => (measure_inter_conull hκ).symm
    rw [h1 S, h1 (θ ⁻¹' _)]
    congr 1
    ext t
    constructor
    · exact fun ht => ⟨⟨t, ht, rfl⟩, ht.2⟩
    · rintro ⟨⟨t', ht', e⟩, ht⟩
      rwa [← hi ht'.2 ht e]
  ext S hS
  rw [key μ hμ S hS, key ν hν S hS, h]

end MoT.Weld

import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N29_8NameRay

/-! Node 34.4: the two walls of an ordinary sample are rays of the plane flow. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

/-- The ray is the sequence of stopped rays of a generated plane ray with continuous functions whose
curve never passes through the origin. -/
def SampleRay (γ : Ray) : Prop :=
  ∃ e : PlaneRay, γ = e.sequence ∧ e.generated ∧ N29_1.TipProps e ∧ Continuous e.U ∧
    Continuous e.X ∧ ∀ t : ℝ, e.η t ≠ 0

theorem sampleRay_addIndex {γ : Ray} (hγ : SampleRay γ) (j : ℤ) : SampleRay (γ.addIndex j) := by
  obtain ⟨e, rfl, hg, ht, hU, hX, hne⟩ := hγ
  refine ⟨e.addIndex j, ?_, N29_8.generated_addIndex hg j, N29_1.tipProps_addIndex ht j,
    hU.add continuous_const, hX, hne⟩
  exact Lib.PlaneTurn.sequence_addIndex e j

/-- The two walls of two ordinary samples of one point are sample rays. -/
theorem walls_sample (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, SampleRay (wallData L R x).1 ∧ SampleRay (wallData L R x).2 := by
  have hflow : flowing k := ⟨hk, hu⟩
  have hper : (Seed.flow k 0 0).r = period k := by
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
    have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
    change (2 - k + fullTurn * 0 / lam k + 2) * (π / Real.sqrt k) =
      2 * π * (2 / Real.sqrt k - Real.sqrt k / 2)
    rw [mul_zero, zero_div, add_zero]
    field_simp
    rw [hsq]
    ring
  have hgood : (Seed.flow k 0 0).good := Lib.PlaneTurn.flow_good hflow
  have hq : (Seed.flow k 0 0).q < 4 := hu
  have hQ : ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, e.generated ∧ N29_1.TipProps e ∧ Continuous e.U ∧
      Continuous e.X ∧ ∀ t : ℝ, e.η t ≠ 0 := by
    have h1 : ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, e.generated :=
      (N21_3.rayLaw_planeLaw _ hgood).2.1.mono fun _ h => h.1
    have h2 : ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, Continuous e.X :=
      (N21_3.rayLaw_planeLaw _ hgood).2.1.mono fun _ h => h.2.1
    filter_upwards [h1, h2, N29_1.ae_logProps hgood hq, N23_1.ae_nonzero_rayLaw hgood]
      with e he hX hlog hne
    exact ⟨he, hlog.toTipProps, (N20_0.continuous_of_generated he).1, hX, hne⟩
  have key : ∀ (θ : ℝ) (γ : Ω → Ray),
      ordinarySample P (.plane (period k)) k z θ h γ → ∀ᵐ x ∂P, SampleRay (γ x) := by
    intro θ γ hγ
    have hS : RaySample (.plane (Seed.flow k 0 0).r) (Seed.flow k 0 0) P z θ h γ := by
      rw [hper]
      exact hγ.2.2
    filter_upwards [N34_3.ae_sample hgood hS hQ] with x ⟨e, he, i, hi⟩
    rw [hi, ← Lib.PlaneTurn.sequence_addIndex]
    exact sampleRay_addIndex ⟨e, rfl, he⟩ i
  filter_upwards [key _ L hl, key _ R hr] with x hL hR
  exact ⟨sampleRay_addIndex hL _, sampleRay_addIndex hR _⟩

end IGBlueprint.Lib.N34_4

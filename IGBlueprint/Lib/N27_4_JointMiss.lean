import IGBlueprint.Lib.N27_4_StopReader
import IGBlueprint.Lib.N22_1SharedObservationCoupling

/-!
# Node 27.4: the miss property along a joint coupling (card 75)

A selector on the joint source which the stopped observation determines on `E` inherits every
almost sure property that holds for all stopped readers.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace IGBlueprint.Lib.N27_4
open IGBlueprint IGBlueprint.Lib

theorem ae_joint_miss {Ω Ξ Y : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    [MeasurableSpace Y] [MeasurableEq Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Measure (Ω × Ξ)} [IsProbabilityMeasure R] (hf : R.map Prod.fst = P)
    (hm : m ≤ mΩ) {D : Ω → Y} (hD : Measurable[m] D)
    {sel : Ω × Ξ → ℝ} (hs : Measurable sel) {E : Set (Ω × Ξ)} (he : MeasurableSet E)
    (hc : ∀ a ∈ E, ∀ b ∈ E, D a.1 = D b.1 → sel a = sel b)
    {miss : Ω → ℝ → Prop}
    (hp : ∀ x : Ω → ℝ, Measurable[m] x → ∀ᵐ ω ∂P, miss ω (x ω)) :
    ∀ᵐ a ∂R, a ∈ E → miss a.1 (sel a) := by
  haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  haveI : Nonempty (Ω × Ξ) := nonempty_of_isProbabilityMeasure R
  have hDm : Measurable D := hD.mono hm le_rfl
  have hrec : Recovers (R.restrict E) (fun a : Ω × Ξ => D a.1) sel :=
    N22_1.recovers_of_conull_fiber_unique (P := R.restrict E)
      (A := fun a : Ω × Ξ => D a.1) (X := sel) (hDm.comp measurable_fst) hs (ae_restrict_mem he) hc
  obtain ⟨-, f, hf', hae⟩ := hrec
  have hsel : ∀ᵐ a ∂R, a ∈ E → f (D a.1) = sel a := (ae_restrict_iff' he).1 hae
  have hmiss : ∀ᵐ ω ∂R.map Prod.fst, miss ω (f (D ω)) := by
    rw [hf]
    exact hp (fun ω => f (D ω)) (hf'.comp hD)
  filter_upwards [hsel, ae_of_ae_map measurable_fst.aemeasurable hmiss] with a h1 h2 ha
  rw [← h1 ha]
  exact h2

end IGBlueprint.Lib.N27_4

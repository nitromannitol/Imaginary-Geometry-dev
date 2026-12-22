import IGBlueprint.Lib.N34_4CapDefs
import IGBlueprint.Lib.N34_4LateContact

/-! Node 34.4, `landing_accum44` from the chart at a late contact. The construction of the chart
is uniform in the late contact (`LandingLate44`); the late contact itself is `late_contact44`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

/-- The chart at every contact approached from outside which comes late enough before a given
contact. -/
def LandingLate44 (k : ℝ) (e : Side) (a b : Passage) (d : ℝ) : Prop :=
  ∀ (C : GateChart) (O : Window), C.good O → ∀ s t : ℝ, (s,t) ∈ a.gateContacts b →
    a.pos s ∈ points C.cap → ∀ u v r : ℝ, s < u → t < v → a.gateArc u → b.gateArc v → 0 < r →
    ∃ δ > 0, ∀ s₀ t₁ : ℝ, (s₀,t₁) ∈ a.gateContacts b → t₁ ∈ Ioc (t - δ) t → s₀ ≤ s →
      Isolated44 a b u t₁ → ∃ f : ℂ → ℂ, Cap44 C e a b s t u v r s₀ t₁ f

theorem accum_of_late44 {k d : ℝ} {e : Side} {a b : Passage} (hS : Site44 k e a b d)
    (late : LandingLate44 k e a b d) (C : GateChart) (O : Window) (hC : C.good O) {s t : ℝ}
    (hq : (s,t) ∈ a.gateContacts b) (hs : a.pos s ∈ points C.cap) {u v r : ℝ} (hu : s < u)
    (hv : t < v) (hau : a.gateArc u) (hbv : b.gateArc v) (hr : 0 < r) :
    ∃ (s₀ t₁ : ℝ) (f : ℂ → ℂ), Cap44 C e a b s t u v r s₀ t₁ f := by
  obtain ⟨δ, hδ, h⟩ := late C O hC s t hq hs u v r hu hv hau hbv hr
  obtain ⟨s₀, t₁, hc, hs₀, ht₁, hiso⟩ :=
    late_contact44 hS.conta hS.contb hS.inja hS.order hq hu hv hau hbv hδ
  obtain ⟨f, hf⟩ := h s₀ t₁ hc ht₁ hs₀.2 hiso
  exact ⟨s₀, t₁, f, hf⟩

end IGBlueprint.Lib.N34_4

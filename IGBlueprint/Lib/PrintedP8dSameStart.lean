import IGBlueprint.Lib.PrintedP8bRule

/-!
# IG IV, Theorem 1.7: two lines from one regular point
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint

theorem conic_same_start_rule (b : Background) (p : Seed) (u : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) :
    ∀ᵐ h ∂b.law, ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph b p u v h
      let G := offGraph b p u v' h
      let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -v' }
      ∀ s t, A.freshAt B s t → deck m (F.u s) = G.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t) := by
  filter_upwards [conic_off_rule_every_any b p u u v v' hp hk hb h₀ hu hu] with h hh
  obtain ⟨j, hj⟩ := hh
  refine ⟨j, fun m => ?_⟩
  intro F G A B s t hf hc
  exact hj m s t hf.1.2.1.1 hf.2.1.2.1.1 hc

end IGBlueprint.PrintedIV

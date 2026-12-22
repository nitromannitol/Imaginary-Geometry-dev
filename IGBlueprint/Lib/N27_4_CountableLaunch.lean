import IGBlueprint.Lib.N27_4_BetweenCaps
import IGBlueprint.Lib.N27_4_FiniteBasis
import IGBlueprint.Lib.N27_4_MiddleBuffer
import IGBlueprint.Lib.N27_4_MiddleRead
import IGBlueprint.Lib.N27_4_ThinLaunch

/-! Countably many thin launches serve all of them (Node 27.4, card 172). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem countable_launch (n : MushroomNestSpec) (r : ℝ) :
    let N := n.toNest
    ∃ (M : Nest) (C : Set Launch), M.valid ∧ C.Countable ∧
      (∀ Y ∈ C, ThinLaunch M r Y) ∧
      ∀ X, ThinLaunch N r X → ∃ Y ∈ C,
        Disjoint (X.embed '' closure (onSphere N.inner.inside)) (Y.embed '' M.inner.edge.trace) ∧
        localCoord Y.embed '' points M.middle.inside ⊆
          localCoord X.embed '' points N.middle.inside := by
  intro N
  obtain ⟨M, hM, h1, h2, h3⟩ := between_caps n
  have hN : N.valid := n.toNest_valid
  obtain ⟨D, hD⟩ := finite_basis_cover
  let ok : Launch → Finset ℕ × Finset ℕ → Prop := fun X c =>
    capBody X N.inner ⊆ D c.1 ∧ D c.1 ⊆ (capRim X M.inner)ᶜ ∧
      capBody X M.middle ⊆ D c.2 ∧ D c.2 ⊆ middleRoom X N
  have hsub : onSphere M.inner.inside ⊆ onSphere N.outer.inside :=
    (hM.2.2.2.1.2.2.1.trans h2.2.2.1).trans hN.2.2.2.2.2.2.1
  have hex : ∀ X, ThinLaunch N r X → ∃ c, ok X c := fun X hX => by
    obtain ⟨c1, c2, c3⟩ := cap_buffer hX.1 hM.1 h1 hsub
    obtain ⟨i, hi⟩ := hD (capBody X N.inner) (capRim X M.inner)ᶜ c1 fun p hp =>
      ⟨_, c3.isOpen_compl, Set.disjoint_left.1 c2 hp, Subset.rfl⟩
    obtain ⟨m1, m2⟩ := middle_room hN hX.1 h2
    obtain ⟨j, hj⟩ := hD _ _ m1 m2
    exact ⟨(i, j), hi.1, hi.2, hj.1, hj.2⟩
  let I : Set (Finset ℕ × Finset ℕ) := {c | ∃ X, ThinLaunch N r X ∧ ok X c}
  have hI : ∀ c : I, ∃ X, ThinLaunch N r X ∧ ok X c.1 := fun c => c.2
  choose F hF using hI
  refine ⟨M, range F, hM, countable_range F, ?_, fun X hX => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact thin_restrict hN hM h3 (hF c).1
  · obtain ⟨c, hc⟩ := hex X hX
    let c' : I := ⟨c, X, hX, hc⟩
    obtain ⟨g0, g1, g2, g3, g4⟩ := hF c'
    exact ⟨F c', mem_range_self _, Set.disjoint_left.2 fun p hp hq => g2 (hc.1 hp) hq,
      middle_read hN hM hX.1 (thin_restrict hN hM h3 g0).1 (g3.trans hc.2.2.2)⟩

end IGBlueprint.Lib.N27_4

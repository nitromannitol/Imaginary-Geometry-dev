import IGBlueprint.Lib.N79_1RulLauPck
import IGBlueprint.Lib.N79_1RulRaiTop

/-!
# `LaunchStep` from one open statement

`launchStep_of`: `HeightsStep`, one line of the edge and a mean off it, gives `LaunchStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1RulOrd (Graph graph_of graph_trace start_value)

/-- **`LaunchStep` from the heights along the lines of the edge.** -/
theorem launchStep_of (hH : HeightsStep) : Rai.LaunchStep := by
  intro p hp hL I hI hs hm second E hE M hM
  have hprob : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have key : ∀ᵐ h ∂I.gaussian p, ∀ D : Seat, D.ok p I (!second) →
      (Hug I (D.line p I (!second) h) D.c D.ε ∧ (D.line p I (!second) h).run 0 = pt ((D.y I (!second) : ℂ) * Complex.I)) ∧
      ∃ g : ℂ → ℝ, Heights p I (!second) (D.line p I (!second) h) g ∧
        (line p I second h ∈ E → line p I second h ∈ Law.lands I second → ∀ (r : ℝ) (f : ℂ → ℂ), Neat r f →
          Wall I (off I (line p I second h)) r f → Wall I (off I (D.line p I (!second) h)) r f →
            Tendsto (fun w => hvalue (M h) (look I (f w)) - g (look I (f w))) (𝓝[H] (0 : ℂ)) (𝓝 0)) := by
    refine ae_all_iff.2 fun D => ?_
    by_cases hD : D.ok p I (!second)
    · obtain ⟨N, h1, h2⟩ := hH p hp hL I hI hs hm second D hD
      filter_upwards [ae_hug hp hI hD, h2, carry_strip hI hprob hM (Eventually.of_forall fun h => off_le I _) h1] with h h0 h3 h4 _
      exact ⟨h0, _, h3, h4⟩
    · exact Eventually.of_forall fun h h' => absurd h' hD
  have hln : NullMeasurableSet {h | line p I second h ∈ Law.lands I second} (I.gaussian p) :=
    (aemeasurable_line (hL I hI hs)).nullMeasurableSet_preimage (N1_1.measurable_finish (receiveStep I hI (!second)))
  have graph := (ae_restrict_iff'₀ hln).1 (N79_1RulHld.held_graph hI (hL I hI hs) (receiveStep I hI (!second)))
  filter_upwards [key, graph] with h k1 k2 hhE hhl
  have hG := k2 hhl
  have G := graph_of hI.2.2.2.1 hG
  have hW : (value (I.start (!second))).re = 0 := by rw [start_value]; simp
  have hre : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (value ((line p I second h).run x)).re := fun x hx => by
    obtain ⟨z, e, hz⟩ := graph_trace hI.2.2.2.1 hG hx
    show 0 ≤ (value ((held second (I.experiment p h)).run x)).re
    rw [e]; exact hz.1
  -- one time on the inner edge
  have one : ∀ t ∈ Ico (0 : ℝ) 1, (line p I second h).run t ∈ I.base → ∃ (u v : ℝ) (n : ℤ), 0 ≤ u ∧ t < v ∧ v ≤ 1 ∧ (0 < t → u < t) ∧
      (t = 0 → u = 0 ∧ n = 0) ∧ Level p I (!second) (line p I second h) (hvalue (M h)) u v n := by
    intro t ht hb
    obtain ⟨D, hD, u, v, a, b, τ, r1, r2, r3, r4⟩ := pick hG (fun D hD => (k1 D hD).1) ht hb
    obtain ⟨⟨m1, -⟩, g, ⟨S, m3, m4, m5⟩, m6⟩ := k1 D hD
    obtain ⟨k, hk⟩ := one_turn G r1 m3
    refine ⟨u, v, -k, r1.u0, r2, r1.v1, r3, fun h0 => ⟨(r4 h0).1, ?_⟩, level_of_edge hI m1 r1 hk m5 (m6 hhE hhl)⟩
    obtain ⟨rfl, rfl⟩ := r4 h0
    rw [start_zero G hW hre r1 m3 m4 hk, neg_zero]
  constructor
  · have h0 : (line p I second h).run 0 ∈ I.base := by
      have h1 : (line p I second h).run 0 = I.start (!second) := hG.2.1
      rw [h1]; exact ⟨_, by simp, rfl⟩
    obtain ⟨u, v, n, -, h2, h3, -, h4, h5⟩ := one 0 ⟨le_rfl, one_pos⟩ h0
    obtain ⟨rfl, rfl⟩ := h4 rfl
    exact ⟨v, h2, h3, h5⟩
  · intro t ht hb
    obtain ⟨u, v, n, h1, h2, h3, h4, -, h5⟩ := one t ⟨ht.1.le, ht.2⟩ hb
    exact ⟨u, v, n, h1, h4 ht.1, h2, h3, h5⟩

end IGBlueprint.Lib.N79_1Rul.Lau

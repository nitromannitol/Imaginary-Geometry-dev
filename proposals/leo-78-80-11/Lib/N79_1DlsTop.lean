import IGBlueprint.Lib.N79_1DlsBeg
import IGBlueprint.Lib.N79_1DlsDef
import IGBlueprint.Lib.N79_1SndEnd

/-!
# 79.1: `TailSame` for separated cuts

`tailSameSep`: the two tails begin together, for good parameters. Almost surely line 2 of `I` goes on to the outer edge, ordered
with line 1, and meets no rational height of the inner edge; the rest is `tails_begin`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dls

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Root79XCover IGBlueprint.Root79TailDeep MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

theorem stoppedContinues (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : StoppedContinues p :=
  IGBlueprint.Root79StoppedParts.stoppedContinues_of_four p hp hL
    (IGBlueprint.Lib.N79_1RulWtr.thinStep_of_near IGBlueprint.Lib.N79_1RulCal.calNear)
    (IGBlueprint.Lib.N79_1RulNul.copyStep_of_meet IGBlueprint.Lib.N79_1.copyMeetStep)
    IGBlueprint.Lib.N79_1RulMrk.markStep
    (fun _ _ hp' hI s _ hQ => IGBlueprint.Lib.N79_1RulSty.line_off hp' hI s hQ)

/-- **`TailSame` for separated cuts.** -/
theorem tailSameSep (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : TailSameSep p := by
  have hO : IGBlueprint.Root79Transport.OrderedReceived p := IGBlueprint.Lib.N79_1.orderedReceived p hp hL
  intro I good x x₁ x0 xx x1
  have lI := hL I good.1 good.2.1
  have gx : I.grows p x (I.unselectedGrowth p x) := lI.2.2.2.2.2 x ⟨x0, xx.trans x1⟩
  have gx₁ : I.grows p x₁ (I.unselectedGrowth p x₁) := lI.2.2.2.2.2 x₁ ⟨x0.trans xx, x1⟩
  filter_upwards [lI.2.2.1, hO I good, stoppedContinues p hp hL I good, gx.2.1, gx₁.2.1,
    IGBlueprint.Lib.N79_1RulSty.line_off hp good.1 true (countable_range ((↑) : ℚ → ℝ))] with h pre ord con mk mk₁ off
  intro l0 J₁ Φ₁ J Φc Ψ cu₁ cu bt _ sJ₁ sJ B' C C₂ B'' C'' hB' hC hC₂ hB'' hC'' nest b b0 b1
  obtain ⟨eJ₁, -, o₁, -, A₁, T₁, Φ₀, hA₁, hG₁, hR₁, c₁⟩ := cu₁
  obtain ⟨eJ, -, o, -, A, T, Φ, hA, hG, hR, c⟩ := cu
  have mJ₁ : J₁.marked := by rw [eJ₁]; exact mk₁.choose_spec.2.2.1
  have mJ : J.marked := by rw [eJ]; exact mk.choose_spec.2.2.1
  have g₁ : Grown I J₁ A₁ T₁ Φ₀ :=
    ⟨good.1, good.2.1, mJ₁, sJ₁, o₁, ⟨hA₁.1, hA₁.2.1, hA₁.2.2.1, hA₁.2.2.2.1⟩, hG₁.1, hG₁.2.1, hR₁⟩
  have g : Grown I J A T Φ :=
    ⟨good.1, good.2.1, mJ, sJ, o, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hG.1, hG.2.1, hR⟩
  obtain ⟨G0, hG0, hrec⟩ := l0
  have full : ∃ G : Curve, B'.Prefix G ∧ G.Simple ∧ G.start = I.start true ∧ G.finish ∈ I.oneEdge ∧
      G.firstTime I.oneEdge = 1 ∧ G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge ∧ I.ordered (G0, G) := by
    by_cases hD : ∃ D, I.graphAt p h true D
    · obtain ⟨D, hD⟩ := hD
      exact ⟨D, pre true B' D hB' hD, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1,
        ord G0 D hG0 hD (Or.inl hrec)⟩
    · exact con G0 B' hG0 hrec hB' (not_exists.1 hD)
  obtain ⟨G, ⟨σ, hσ, eσ⟩, Gs, Gst, Gf, Gfirst, Gtr, hord⟩ := full
  have p₁ : A₁.Prefix G0 := pre false A₁ G0 hA₁ hG0
  have p' : A.Prefix G0 := pre false A G0 hA hG0
  have run : ∀ t ∈ Icc (0:ℝ) 1, B'.run t = G.run (σ * t) := fun t ht => by
    rw [← eσ, IGBlueprint.Lib.N1_1.part_run G hσ ht]
  have σ0 : 0 < σ := by
    refine lt_of_le_of_ne hσ.1 fun e => zero_ne_one (hB'.1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ?_)
    rw [run 0 (left_mem_Icc.2 zero_le_one), run 1 (right_mem_Icc.2 zero_le_one), ← e, zero_mul, zero_mul]
  exact tails_begin g₁ c₁ g c bt.1 bt.2.1 bt.2.2.1 ⟨Gs, Gst, Gf, Gfirst, Gtr, G0, p₁, hord⟩ p₁ p' hord
    (lineFinite_of hG0.2.2.2.2.1) hB'.1 hB'.2.2.2.1 ⟨σ0, hσ.2⟩ run
    (fun t ht q => off B' hB'.1 hB'.2.2.2.2 t ht q (mem_range_self q)) hC hC₂ hB''.1 hC'' nest b0 b1

end IGBlueprint.Lib.N79_1Dls

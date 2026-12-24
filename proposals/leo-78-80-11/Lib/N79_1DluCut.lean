import IGBlueprint.Lib.N79_1DluGeo
import IGBlueprint.Lib.N79_1HitStepRoot
import IGBlueprint.Lib.N79_1HitRestartGrowGlue
import IGBlueprint.Lib.N79_1DkrEnd
import IGBlueprint.Lib.N79_1DmCross
import IGBlueprint.Lib.N7_4StepCoupling

/-!
# 79.1: `RestartCut`

The cut `J` of level `x` is a cut of the cut `J₁` of level `x₁`, along line 1 of `J₁`; line 1 of `J₁` lands with line 1 of `I`.
For almost every `J₁` and almost every field given `J₁`: line 1 of `J₁` is the rest of line 1 of `I`, stopped (`remainderStep`) or up to
the outer edge (`remainderFull_first`); then `growGrow` and `between_closes`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dlu

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open IGBlueprint.Lib.N79_1Dkf IGBlueprint.Lib.N79_1Dkm MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- **`RestartCut`**, for good parameters. -/
theorem restartCut (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : RestartCut p := by
  intro I good x x₁ x0 xx x1 K hK
  have hsm : x₁ ∈ Ioo 0 I.modulus := ⟨x0.trans xx, x1⟩
  have lI := hL I good.1 good.2.1
  have grows : I.grows p x₁ (I.unselectedGrowth p x₁) := lI.2.2.2.2.2 x₁ hsm
  have : IsProbabilityMeasure (I.gaussian p) := QLines.gaussian_prob p I good.1
  have hF := grows.1
  have hg := grows.2.1
  have hmk : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p x₁), J.marked ∧ J.modulus = x₁ :=
    QMeas.cut_ae_of_law hF (hg.mono fun _ ⟨_, _, hJ⟩ => ⟨hJ.2.1, hJ.2.2.1⟩)
  have hstd : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty AnnularCut := ⟨I⟩
  obtain ⟨Kr, hKr, hr⟩ := restartGrow_proved p hp I good.1 good.2.1 good.2.2 x₁ hsm x ⟨x0, xx⟩
  filter_upwards [hr, IGBlueprint.Lib.N7_4.n7_4_given_ae_eq hKr hK, hmk, fiber p I good x₁ hsm K hK grows, fiber_given hK,
    ae_given hK (order p (nested p hp) (drivenLines p hp) I good),
    remainderStep p hp hL I good x₁ hsm K hK, remainderFull_first p hp hL I good x₁ hsm K hK,
    ae_given hK (lI.2.2.2.2.2 x ⟨x0, xx.trans x1⟩).2.1] with a hlaw hk hm fib feq ord rem full hg2
  rw [hk] at hlaw
  by_cases hsep : a.separated
  swap
  · filter_upwards [feq] with h hf
    intro _ J₁ Φ₁ J Φc Ψ c₁ _ _ sJ
    exact absurd ((c₁.1.trans hf) ▸ sJ) hsep
  filter_upwards [fib, feq, ord, rem hm.1 hm.2 hlaw.1 hsep, full hm.1 hm.2 hlaw.1 hsep, hg2] with h h1 hf h2 hr hfull h6
  intro land J₁ Φ₁ J Φc Ψ c₁ c bt _ _
  have e : J₁ = a := c₁.1.trans hf
  subst e
  rw [← c.1] at h6
  obtain ⟨-, -, o₁, -, A₁, T₁, Φ₀, -, -, -, cl₁⟩ := c₁
  obtain ⟨-, -, o, -, A₂, T₂, Φ₂, -, -, -, cl⟩ := c
  obtain ⟨A, T, T', hA, hTT, g1, g2⟩ := h2 x x₁ x0 xx x1 J₁ J h1 h6
  have mJ : J.marked := h6.choose_spec.2.2.1
  obtain ⟨Φr, hΦr⟩ := (grownAlong_iff _ _ _).1 g1.2.2
  have hT' : T' < 1 := g2.1.2
  obtain ⟨T₃, hT₃, B, hB, hphys, hint⟩ := hr A T hA g1 ((T'+1)/2) ⟨by linarith, by linarith⟩
  obtain ⟨-, hpre, T'', g3⟩ := IGBlueprint.Lib.N79_1Gwg.growGrow I J₁ J A B T T' T₃ good.1 hm.1 mJ o₁ o g1 g2 hTT
    (lt_of_lt_of_le (by linarith) hT₃.1) hT₃.2 hA.1 hA.2.1 hA.2.2.2.1 hB.1 hB.2.1 hB.2.2.2.1 hint hphys
  have sub : J₁.stub.trace ⊆ J.stub.trace := IGBlueprint.Lib.N2_3.trace_prefix hpre.1
  have oo : J.outer = J₁.outer := o.trans o₁.symm
  refine ⟨?_, IGBlueprint.Lib.N28_2Fin.restrict_restrict (window_anti oo sub)
    (window_anti o₁ (IGBlueprint.Lib.N2_3.trace_prefix h1.choose_spec.2.2.2.2.2.1.1)) h, ?_⟩
  · obtain ⟨G, hG, r⟩ := land
    obtain ⟨H, hH, k⟩ := (hfull A T hA g1 Φr hΦr).1 G hG
    exact ⟨H, hH, (receive_iff landingAngle good.1 hm.1 o₁ hΦr hG hH k).2 r⟩
  · obtain ⟨Φ, hΦ⟩ := (grownAlong_iff _ _ _).1 g3.2.2
    exact ⟨B, T'', Φ, hB, g3, hΦ, between_closes hm.1 mJ oo sub cl₁ cl bt hΦ⟩

end IGBlueprint.Lib.N79_1Dlu

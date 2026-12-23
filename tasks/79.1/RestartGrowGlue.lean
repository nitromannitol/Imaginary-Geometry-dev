import IGBlueprint.Lib.N79_1DkmTop
import RestartGrowDef

/-!
# 79.1: `RestartGrow`, over the build of group L

The argument is that of the line 1 half of `Root79Transport.transport` and of `restarts_of`. It does not use the second line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Line2

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Dkf IGBlueprint.Lib.N79_1Dkm

theorem restartGrow_proved (p : PairParameters) (hp : p.good) : RestartGrow p := by
  intro I hI hs hmt s hsm u hu
  have good : Good p I := ⟨hI, hs, hmt⟩
  have hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p := linesGiven hp
  have grows : I.grows p s (I.unselectedGrowth p s) := (hL I hI hs).2.2.2.2.2 s hsm
  obtain ⟨hF, hg, K, hK, hc⟩ := (hL I hI hs).2.2.2.2.2 s hsm
  have : IsProbabilityMeasure (I.gaussian p) := QLines.gaussian_prob p I hI
  have hstd : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have hmk : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked ∧ J.modulus = s :=
    QMeas.cut_ae_of_law hF (hg.mono fun x ⟨A, _, hJ⟩ => ⟨hJ.2.1, hJ.2.2.1⟩)
  have huI : u ∈ Ioo 0 I.modulus := ⟨hu.1, hu.2.trans hsm.2⟩
  refine ⟨K, hK, ?_⟩
  filter_upwards [hc, hmk, fiber p I good s hsm K hK grows, ae_given hK (order p (nested p hp) (drivenLines p hp) I good),
    remainderStep p hp hL I good s hsm K hK, ae_given hK ((hL I hI hs).2.2.2.2.2 u huI).2.1] with J hJ hm fib ord rem hg2
  refine ⟨hJ.1, fun hsep => ?_⟩
  have huJ : u ∈ Ioo 0 J.modulus := by rw [hm.2]; exact hu
  have h3 : ∀ᵐ h' ∂(K J).map (restrictField J.window), J.grownIn p h' u (J.unselectedGrowth p u h') ∧
      ∀ s G G', J.grownIn p h' s G → J.grownIn p h' s G' → G = G' := by
    rw [hJ.1.2]
    exact ((hL J hm.1 hsep).2.2.2.2.2 u huJ).2.1.and (growthCut_same hp hm.1 hsep)
  filter_upwards [fib, ord, rem hm.1 hm.2 hJ.1 hsep, ae_of_ae_map hJ.1.1 h3, hg2] with x h1 h2 hr h5 h6
  have h4 : J.grownIn p (restrictField J.window x) u (I.unselectedGrowth p u x) := by
    have hJ' := h6
    generalize I.unselectedGrowth p u x = J' at hJ' ⊢
    obtain ⟨A, T, T', hA, hTT, g1, g2⟩ := h2 u s hu.1 hu.2 hsm.2 J J' h1 hJ'
    have hT' : T' < 1 := g2.1.2
    obtain ⟨T₂, hT₂, B, hB, hphys, hint⟩ := hr A T hA g1 ((T'+1)/2) ⟨by linarith, by linarith⟩
    obtain ⟨-, -, hJout, -, -, -, -, -⟩ := h1
    obtain ⟨-, -, hJ'out, hJ'm, hJ'mod, -, -, -⟩ := hJ'
    obtain ⟨htime, hpre, T'', g3⟩ := IGBlueprint.Lib.N79_1Gwg.growGrow I J J' A B T T' T₂ hI hm.1 hJ'm hJout hJ'out g1 g2 hTT
      (lt_of_lt_of_le (by linarith) hT₂.1) hT₂.2 hA.1 hA.2.1 hA.2.2.2.1 hB.1 hB.2.1 hB.2.2.2.1 hint hphys
    exact ⟨B, hB, hJ'out.trans hJout.symm, hJ'm, hJ'mod, htime, hpre, T'', g3⟩
  exact h5.2 u _ _ h4 h5.1

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.restartGrow_proved

import IGBlueprint.Lib.N79_1DkmMea
import IGBlueprint.Lib.N79_1DkrEnd

/-!
# Node 79.1 from two statements

`growsExist`, `linesGiven`: as in `N79_1DkfGiv`, with `N79_1Dkm.markov` in place of the Markov property from `DiscMarkov`; no hypotheses but `p.good`.
`n79_1_of_two`: the root, with the proof of `N79_1Dkf.n79_1_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkm

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Dkf hiding growsExist linesGiven markov

variable {p : PairParameters} {I : AnnularCut}

theorem linesTrue : Lines true := lines_true foreGapStep

/-- **The growth of a cut exists**, with the law of the grown cut on its window. -/
theorem growsExist (hp : p.good) (hI : I.marked) (hs : I.separated) {s : ℝ} (hsm : s ∈ Ioo 0 I.modulus) :
    I.grows p s (I.unselectedGrowth p s) := by
  have h : ∃ F, I.grows p s F := by
    obtain ⟨F, hF, hg⟩ := growChoice hp hI hs (levelLines linesTrue hp hI hs) hsm
    obtain ⟨K, hK, hc⟩ := markov p hp I hI hs s hsm F hF hg
    have : IsProbabilityMeasure (I.gaussian p) := QLines.gaussian_prob p I hI
    have hstd : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
    refine ⟨F, hF, hg, K, hK, ?_⟩
    filter_upwards [hc, QMeas.cut_ae_of_law hF (hg.mono fun x ⟨A, _, hJ⟩ => hJ.2.1)] with J hJ hm
    exact ⟨hJ, fun hsep => graphsExist hp hm hsep (levelLines linesTrue hp hm hsep)⟩
  unfold AnnularCut.unselectedGrowth
  exact @Classical.epsilon_spec _ (I.grows p s) h

/-- **`linesGiven`.** -/
theorem linesGiven (hp : p.good) : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p := by
  intro J hJ hs
  refine ⟨graphsExist hp hJ hs (levelLines linesTrue hp hJ hs), fun s n hn => ?_, ?_, ?_, graphsUnique p J hp hJ, fun s hsm => growsExist hp hJ hs hsm⟩
  · obtain ⟨F, -, h⟩ := levelLines linesTrue hp hJ hs s n hn
    exact h.mono fun x hx => ⟨F x, hx⟩
  · filter_upwards [ae_all_iff.2 (nestInput p J hp hJ)] with h hh s A G hA hG
    rcases (follower_of_lineBefore hA).nested (hh s) (follower_of_graphAt hG) with h1 | h1
    · exact h1
    · exact absurd h1 (not_prefix_stopped hJ.2.2.2.1 hG.2.2.1 hA)
  · exact ae_all_iff.2 (linesNested p J hp hJ hs)

/-- **Node 79.1** in its frozen words, from the two statements which are not proved in this tree: `RemainderFull` for the second line, and 78.2. -/
theorem n79_1_of_two (hf : RemainderFullStep true) (h78 : N78_2)
    (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s := by
  have hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p := linesGiven hp
  have hR : ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → I.twoRules p (I.selected p) := N79_1.crossing_rules p hp hL
  have hT : Root79Transport.Transport p := Root79Transport.transport p (fun I hI hs s hsm => ⟨_, (hL I hI hs).2.2.2.2.2 s hsm⟩) (nested p hp) (drivenLines p hp) (remainderStep p hp hL)
    N79_1Gwg.growGrow (Root79Transport.crossCarries_of p hp hL (N79_1.orderedReceived p hp hL) (remainderFull_first p hp hL) (hf p hp hL) Root79Transport.landingAngle)
  exact ⟨(hL I hI hs).1, fun A hA => graphsUniqueAe hp hI hs hA (hL I hI hs).1, N79_1.crossing_positive p hp hL I hI hs hm, hR I hI hs hm,
    fun R h => h78 I p hp hI hs hm R _ h (hR I hI hs hm), given_of hR h78 hp,
    QMeas.growthMeasurable_of p hp (nested p hp) (fun I hI _ => graphsUnique p I hp hI) (drivenLines p hp) fun I hI hs => ⟨(hL I hI hs).1, (hL I hI hs).2.2.2.2.2⟩,
    fun s hsm => ⟨(hL I hI hs).2.2.2.2.2 s hsm, restarts_of hp hL hT hI hs hm hsm, growsAlong_of (hL I hI hs) hI hsm⟩⟩

end IGBlueprint.Lib.N79_1Dkm

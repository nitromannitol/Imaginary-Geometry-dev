import IGBlueprint.Lib.N79_1DkfMkv
import IGBlueprint.Lib.Steps79

/-!
# Node 79.1: `linesGiven`, for every marked and separated cut

`linesGiven`: both lines exist up to every level, lines and graphs are nested and unique, and every growth has the law of a new cut. Open inputs: `Lines true` (the second line,
from `ForeGapStep`) and `DiscMarkov`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkf

open IGBlueprint IGBlueprint.AnnularCut

variable {p : PairParameters} {I : AnnularCut}

/-- A line which lands on the outer edge is not an initial piece of a line stopped inside the strip. -/
theorem not_prefix_stopped {h : Fld I.window} {s : Bool} {A A' : Curve} (hm : 0 < I.modulus) (hf : A.finish ∈ I.oneEdge) (hA' : I.lineBefore p h s A') : ¬ A.Prefix A' := by
  rintro ⟨t, ht, e⟩
  have h1 : A'.run t ∈ I.oneEdge := by
    have h2 : (A'.part 0 t).finish = A'.run t := N31_6.finish_part A' 0 t
    rw [e] at h2
    exact h2 ▸ hf
  have h3 : A'.run t ∈ I.strip ∪ I.base := hA'.2.2.2.1 (mem_image_of_mem _ ht)
  obtain ⟨z, hz, e1⟩ := h1
  rcases h3 with ⟨w, hw, e2⟩ | ⟨w, hw, e2⟩
  · have : w = z := OnePoint.coe_injective (e2.trans e1.symm)
    subst this
    exact hw.2.ne hz
  · have : w = z := OnePoint.coe_injective (e2.trans e1.symm)
    subst this
    exact hm.ne (hw.symm.trans hz)

/-- **The growth of a cut exists**, with the law of the grown cut on its window. -/
theorem growsExist (h1 : Lines true) (hp : p.good) (hdm : QMarkov.DiscMarkov p) (hI : I.marked) (hs : I.separated) {s : ℝ} (hsm : s ∈ Ioo 0 I.modulus) :
    I.grows p s (I.unselectedGrowth p s) := by
  have h : ∃ F, I.grows p s F := by
    obtain ⟨F, hF, hg⟩ := growChoice hp hI hs (levelLines h1 hp hI hs) hsm
    obtain ⟨K, hK, hc⟩ := markov p hp hdm I hI hs s hsm F hF hg
    have : IsProbabilityMeasure (I.gaussian p) := QLines.gaussian_prob p I hI
    have hstd : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
    refine ⟨F, hF, hg, K, hK, ?_⟩
    filter_upwards [hc, QMeas.cut_ae_of_law hF (hg.mono fun x ⟨A, _, hJ⟩ => hJ.2.1)] with J hJ hm
    exact ⟨hJ, fun hsep => graphsExist hp hm hsep (levelLines h1 hp hm hsep)⟩
  unfold AnnularCut.unselectedGrowth
  exact @Classical.epsilon_spec _ (I.grows p s) h

/-- **`linesGiven`.** -/
theorem linesGiven (h1 : Lines true) (hp : p.good) (hdm : QMarkov.DiscMarkov p) : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p := by
  intro J hJ hs
  refine ⟨graphsExist hp hJ hs (levelLines h1 hp hJ hs), fun s n hn => ?_, ?_, ?_, graphsUnique p J hp hJ, fun s hsm => growsExist h1 hp hdm hJ hs hsm⟩
  · obtain ⟨F, -, h⟩ := levelLines h1 hp hJ hs s n hn
    exact h.mono fun x hx => ⟨F x, hx⟩
  · filter_upwards [ae_all_iff.2 (nestInput p J hp hJ)] with h hh s A G hA hG
    rcases (follower_of_lineBefore hA).nested (hh s) (follower_of_graphAt hG) with h1 | h1
    · exact h1
    · exact absurd h1 (not_prefix_stopped hJ.2.2.2.1 hG.2.2.1 hA)
  · exact ae_all_iff.2 (linesNested p J hp hJ hs)

end IGBlueprint.Lib.N79_1Dkf

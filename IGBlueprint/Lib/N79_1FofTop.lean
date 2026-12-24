import IGBlueprint.Lib.N79_1FofMov
import IGBlueprint.Lib.N79_1MkfFin
import IGBlueprint.Lib.N79_1FedSnd

/-!
# Node 79.1: `fore_followed`

`fore_followed_of`: the text of `QLines.fore_followed` of the other group, from `ForeGapStep` and `ForeMoveStep`. That the path never reaches the mark is `N79_1Mkf.tip_ne_mark`. The words are those of `GaLines79`; `foreWord` is copied.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fof

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1FedSnd

/-- the word of the second line: it starts at the force point, and the tip of the stub is a force point of weight 2 -/
def foreWord (p : PairParameters) (I : AnnularCut) : CircleWord :=
  IGBlueprint.Lib.N79_1F.forceWord ((refRay I).w I.time) (refForce I) p.right p.left

/-- **`fore_followed`** from the open parts. -/
theorem fore_followed_of (h1 : ForeGapStep) (h2 : ForeMoveStep) (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0}) (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)) :
    ∀ᵐ y ∂L (foreWord p I), DiskFollowed p ((refWord p I).strength p.q) Ω Z y.1 y.2 := by
  have h4 := (ref_force_mem hI ht).2 hs
  have hw : (refRay I).w I.time - refForce I ∈ Ioo 0 (2 * π) := ⟨by linarith [h4.2], by linarith [h4.1]⟩
  obtain ⟨hr, hl⟩ := weights_gt p hp
  have h6 := fst_ae hL (forceWord_ordered ⟨hw.1.le, hw.2.le⟩) (N79_1Mkf.tip_ne_mark hp.1 hr hl hw)
  have h5 := fore_clause h1 h2 hp hr hl hL hw h6 hΩ hΩD hZ
  have e : (forceWord ((refRay I).w I.time) (refForce I) p.right p.left).strength p.q = (refWord p I).strength p.q := refWordAt_strength p I true
  rw [e] at h5
  exact h5

end IGBlueprint.Lib.N79_1Fof

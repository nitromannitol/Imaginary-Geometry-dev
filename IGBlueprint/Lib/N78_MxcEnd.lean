import IGBlueprint.Lib.N78_MxcBnd
import IGBlueprint.Lib.N78_MuaLst
import IGBlueprint.Lib.N78_MxsLow

/-!
# Node 78.1, `means_exist`: `held_bounded`

The words of `held_bounded` (`IGBlueprint/QScratch/MeansFlowRoot.lean`, commit 8e0a8bb3a3db) with the hypothesis `HeldUnique p` (`heldValue_unique`), or with
`SideLowerStep` (`side_lower` of the other group), which gives it. At the end the exact words, with `N78_Mxs.sideLowerStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mxc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mua

/-- The words of `held_bounded`. -/
def HeldBounded (p : PairParameters) : Prop :=
  p.good → ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second → ∀ (w : ℂ), w.re ∈ Icc 0 I.modulus →
    (∀ n : ℤ, pt (deck n w) ∉ A.trace) → ∃ C : ℝ, ∀ᶠ z in 𝓝[I.openStrip] w, |heldValue p I A second (value (I.logPoint z))| ≤ C

/-- **`held_bounded`**, from `heldValue_unique`. -/
theorem heldBounded_of (p : PairParameters) (hU : HeldUnique p) : HeldBounded p := fun _ I hI A second hA w hw hoff =>
  held_bounded_of (fun x y y' => hU I hI A second hA x y y') hI hA w hw hoff

/-- **`held_bounded`**, from `SideLowerStep`. -/
theorem held_bounded_low (hl : SideLowerStep) (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (w : ℂ) (hw : w.re ∈ Icc 0 I.modulus) (hoff : ∀ n : ℤ, pt (deck n w) ∉ A.trace) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[I.openStrip] w, |heldValue p I A second (value (I.logPoint z))| ≤ C :=
  held_bounded_of (fun x y y' => heldValue_unique_low hl p hp I hI A second hA (fun _ => cleanBank I A) x y y') hI hA w hw hoff

end IGBlueprint.Lib.N78_Mxc

namespace IGBlueprint.E3

open IGBlueprint.Lib

/-- Off the lifts of the held crossing the held mean is bounded near each point `w` of the closed strip (the prime
end): the chambers and pockets there have a straight boundary (bank or outer edge) or none, their charts continue by
reflection, and `edgeExt` is bounded. -/
theorem held_bounded (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (w : ℂ) (hw : w.re ∈ Icc 0 I.modulus) (hoff : ∀ n : ℤ, pt (deck n w) ∉ A.trace) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[I.openStrip] w, |heldValue p I A second (value (I.logPoint z))| ≤ C :=
  N78_Mxc.held_bounded_low N78_Mxs.sideLowerStep p hp I hI A second hA w hw hoff

end IGBlueprint.E3

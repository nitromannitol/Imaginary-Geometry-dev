import FirstTransferRoot
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N79_1DkrEnd
import IGBlueprint.Lib.N79_1DkmTop

/-! # Node 79.1, `FirstTransfer`: given the grown cut, line 1 of it lands

`LandsFibre` of `FirstTransferRoot`, proved from the carrying of line 1 (`remainderFull_first`), the landing angle and the
lines of a good cut. It is the first side of c1's `cross_carries` (`N79_1DmCross`). Compiled over c1's tree, where the
import `HitRoot` of `FirstTransferRoot` is the module `IGBlueprint.Lib.N79_1HitHitRoot`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical

theorem landsFibre (p : PairParameters) (hp : p.good) : LandsFibre p := by
  intro I good x hx K hK
  have hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p := IGBlueprint.Lib.N79_1Dkm.linesGiven hp
  have lI := hL I good.1 good.2.1
  have grows : I.grows p x (I.unselectedGrowth p x) := lI.2.2.2.2.2 x hx
  have : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p x), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1,
    IGBlueprint.Lib.N79_1Dkf.remainderFull_first p hp hL I good x hx K hK] with J hprob feq fgrow rem0
  intro hJm hJs hlaw hsep
  have := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h x J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  have houter : J.outer = I.outer := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact hc.1
  filter_upwards [fib, rem0 hJm hJs hlaw hsep] with h grown hrem0
  rintro ⟨G, hG, r⟩
  obtain ⟨A, hA, -, -, -, -, -, T, hT, hstub, halong⟩ := grown
  obtain ⟨Φ, hΦ⟩ := (grownAlong_iff _ _ _).1 halong
  obtain ⟨H, hH, hc⟩ := (hrem0 A T hA ⟨hT, hstub, halong⟩ Φ hΦ).1 G hG
  exact ⟨H, hH, (receive_iff landingAngle good.1 hJm houter hΦ hG hH hc).2 r⟩

#print axioms landsFibre

end IGBlueprint.Root79Line2

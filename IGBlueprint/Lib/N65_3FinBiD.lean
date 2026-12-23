import IGBlueprint.Lib.N57_2FinDet
import IGBlueprint.Lib.N65_4FinC2
import IGBlueprint.Lib.N65_4FinIDefs

/-!
# Node 65.3: two steps for the crossing at the new birth lift

`BankLater` (deterministic): a piece of a bank which is not on the lift of the past is on the image of the bank of the same colour of the later path.
`BareContact` (almost sure): for the bare word, at each real point of the old part of a bank there is a flow stage around an inner time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (Stp Is Ph Str wp lc liftC)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- **A bank off the past is a bank of the later path** (deterministic). On the times `(a, b)` the bank is not on the lift of the past, and a dense set of
these times is at points of the open half-plane which are on no lift of the past. -/
def BankLater : Prop := ∀ (r r' : Radial) (T : ℝ≥0) (v' : ℂ) (Z Z' : BankPair), N47_2Fin.Whole r → AllGen r.W → Stp r T r' v' Z' → Is Z (liftC r) →
  ∀ (s : Side) (a b : ℝ), 0 ≤ a → b ≤ 1 → (∀ τ ∈ Ioo a b, (Z s).run τ ∉ (fun t => wp (lc r t)) '' Icc 0 T) →
    (∀ a' b', a ≤ a' → a' < b' → b' ≤ b → ∃ τ ∈ Ioo a' b', (Z s).run τ ∈ half ∧ wc ((Z s).run τ) ∉ Str r.W T) →
      ∀ τ ∈ Ioo a b, (Z s).run τ ∈ Ph r.W T '' (Z' s).trace

/-- **The contacts of the old part for the bare word** (almost sure). -/
def BareContact : Prop := ∀ K : ℝ, narrow K → ∀ E : Set (Word × (Stage × HField)), MeasurableSet E →
  (∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) → ∀ v ∈ H, ∀ᵐ h ∂Word.bare.field K,
    let d := fusedAt K .bare h v
    ∀ (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ), N65_4Fin.Split d s p q χ κ ψ → ∀ x ∈ Ioo p 1, ∀ y : ℝ, (N65_4Fin.parentArm d s).run x = realPt y →
      ∃ σ : Side, N65_4Fin.HasStage E (dual K) s σ (centeredOut (dual K) h) (N65_4Fin.parentArm d s) x y

end IGBlueprint.Lib.N65_3Fin

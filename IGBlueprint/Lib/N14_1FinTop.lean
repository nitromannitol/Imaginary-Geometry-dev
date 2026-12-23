import IGBlueprint.Lib.N14_1FinTrcFwdOpn
import IGBlueprint.Lib.N14_1FinTrcAsm
import IGBlueprint.Lib.N14_1FinTrcKer
import IGBlueprint.Lib.N14_1FinTrcBox
import IGBlueprint.Lib.N14_1FinTrcInn
import IGBlueprint.Lib.N14_1FinTrcLfi
import IGBlueprint.Lib.N14_1FinTrcRfi
import IGBlueprint.Lib.N14_1FinTrcRin
import IGBlueprint.Lib.N14_1FinTrdDefs
import IGBlueprint.Lib.N14_1FinTstCov
import IGBlueprint.Lib.N14_1FinOvl
import IGBlueprint.Lib.N14_1FinTopEx

/-!
# Node 14.1 from the chain statement

* `trans_of_chain`: the single transition of node 11.4 for models without returns, from `ChainS`.
* `uniq_of_chain`: two bichordal laws are equal.
* `n14_1_of_chain`: **the statement 14.1**, for all charts, with both marginals. The inputs are `ChainS s` for both sides and the existence
  of a bichordal law with the two marginals at `k = 4`. For `k < 4` the existence is `pairLaw_bichord` (`N14_1FinTopEx.lean`).
* `n14_1_of_chain'`: the same, the existence at `4` is asked for the words which are not raywise only.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace IGBlueprint.Lib.N14_1FinTop
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc

variable {k : ℝ} {w : Word}

/-- **The transition**, from the chain statement. -/
theorem trans_of_chain (hk : ordinary k) (hw : w.legal) (h : ∀ s, ChainS s) : Trans11_4D k w :=
  trans_of_steps (kern hk hw) boxEx N14_1FinTrcInn.leftIn N14_1FinTrcLfi.lFill rFill (N14_1FinTrcFwd.fwd_of_chain hk hw (h .right))
    (N14_1FinTrcFwd.bwd_of_chain hk hw (h .left)) (N14_1FinTrcRin.rightIn hk hw)

/-- **Uniqueness of the bichordal law**, from the chain statement. -/
theorem uniq_of_chain (hk : ordinary k) (hw : w.legal) (h : ∀ s, ChainS s) : Uniq k w :=
  uniq_of_steps_free (trans_of_chain hk hw h) (N14_1FinOvl.overlap hk hw) (N14_1FinTst.coverIn hk hw)

/-- **The statement 14.1**, from the chain statement and the existence at `4`. -/
theorem n14_1_of_chain (hc : ∀ s, ChainS s)
    (h4 : ∀ w : Word, w.legal → ∃ ν, Bichord 4 w ν ∧ ν.map Prod.fst = chordal 4 (w.more 0 2) ∧ ν.map Prod.snd = chordal 4 (w.more 2 0))
    (k : ℝ) (hk : ordinary k) (w : Word) (hw : w.legal) (U : Region) (a b : Sph) (f : SphereMap) (hf : StripChart f U a b) :
    (∃! μ, BichordIn f k w μ) ∧
    ∀ μ, BichordIn f k w μ →
      μ.map Prod.fst = chordIn f k (w.more 0 2) ∧
      μ.map Prod.snd = chordIn f k (w.more 2 0) := by
  have hU := uniq_of_chain hk hw hc
  by_cases h : k = 4
  · subst h
    exact N14_1.n14_1_of hk.1 hw.1 hf.1.1.2 (h4 w hw) hU
  · exact N14_1.n14_1_of_pair hk hw hf.1.1.2 (pairLaw_bichord hk hw fun e => absurd e h) hU

/-- The same; the words with constant readings on both rays need no input at `4`. -/
theorem n14_1_of_chain' (hc : ∀ s, ChainS s)
    (h4 : ∀ w : Word, w.legal → ¬ Raywise w →
      ∃ ν, Bichord 4 w ν ∧ ν.map Prod.fst = chordal 4 (w.more 0 2) ∧ ν.map Prod.snd = chordal 4 (w.more 2 0)) :
    ∀ (k : ℝ) (_ : ordinary k) (w : Word) (_ : w.legal) (U : Region) (a b : Sph) (f : SphereMap) (_ : StripChart f U a b),
      (∃! μ, BichordIn f k w μ) ∧
      ∀ μ, BichordIn f k w μ →
        μ.map Prod.fst = chordIn f k (w.more 0 2) ∧
        μ.map Prod.snd = chordIn f k (w.more 2 0) := by
  intro k hk w hw U a b f hf
  have hU := uniq_of_chain hk hw hc
  by_cases h : k = 4
  · subst h
    by_cases hr : Raywise w
    · exact N14_1.n14_1_of_pair hk hw hf.1.1.2 (pairLaw_bichord hk hw fun _ => ⟨(N14_1.raywise_more_iff w 0 2).2 hr, (N14_1.raywise_more_iff w 2 0).2 hr⟩) hU
    · exact N14_1.n14_1_of hk.1 hw.1 hf.1.1.2 (h4 w hw hr) hU
  · exact N14_1.n14_1_of_pair hk hw hf.1.1.2 (pairLaw_bichord hk hw fun e => absurd e h) hU

end IGBlueprint.Lib.N14_1FinTop

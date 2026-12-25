import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.Anc11Def

/-!
# 13.O, words: what every independent chord gives, without any knowledge of the lengths along the chord

**Why `S13O.n13_O` had to change.** `bankLen γ g s` is read from `qLen γ g`, the vague limit on both open rays at once, and is `0` if there is no
such limit. For a piece `g` one ray is the outer one, the other lies along the chord. A regular chain says nothing about the chord: that the length
exists there is a statement on the law of the field (the text has it from the wedges on the two sides). So the clauses `outer` and `diffuse` of
`OuterMatches`, which are written with `bankLen`, contain the existence of the *inner* length (`OuterReads.outerMatches_iff`), and do not
follow from `RegChain`.

The repair: `OuterReads` holds for every regular chain; it reads the outer length on the outer ray alone. It gives `OuterMatches` as soon as the
inner banks have a length (`InnerLimit`), in particular if the lengths agree along the chord (`SeamOK`), or if the pieces are regular.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint
open scoped ENNReal

namespace MoT.S13O

open MoT.Anc

/-- The bank of the field `g` opposite to `s` has a length: the approximations have a vague limit on the open ray. For a piece on the
side `s` of the chord this is the bank along the chord. -/
def InnerLimit (γ : ℝ) (g : HField) (s : Side) : Prop :=
  ∃ ν, QuantumZipper.IsVagueLimitOnR s.opp.ray (lenSeq γ g) ν

/-- All pieces of a cut have a length along the chord. -/
def InnerLimits (γ : ℝ) (d : Side → CutData) : Prop :=
  ∀ s m l' g, (d s).out m = some (l', g) → InnerLimit γ g s

/-- **What holds for every independent chord in a regular chain**, with the outer lengths read on the outer ray alone: they exist, are diffuse with
full support, and are the ambient ones; contacts have no length; areas are the ambient ones; the curve has no area. -/
structure OuterReads (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop where
  limit : ∀ s m l' g, (d s).out m = some (l', g) →
    QuantumZipper.IsVagueLimitOnR s.ray (lenSeq γ g) (qLenOn γ s.ray g) ∧ diffuseSupport s.ray (qLenOn γ s.ray g)
  outer : ∀ s m l' g, (d s).out m = some (l', g) → ∀ l h c, r ((d s).idx m) = some (l, h, c) →
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      qLenOn γ s.ray g ((fun x => s.sign * x) '' B) = qLen γ h (outerImage ((d s).piece m).F s B)
  contact : ∀ i l h c, r i = some (l, h, c) →
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h) ∧ qLen γ h (c 0).realTrace = 0
  area : ∀ s m l' g, (d s).out m = some (l', g) → ∀ l h c, r ((d s).idx m) = some (l, h, c) →
    ∀ B ⊆ H, MeasurableSet B → qArea γ g B = qArea γ h (localCoord ((d s).piece m).F '' B)
  lost : ∀ i l h c, r i = some (l, h, c) →
    QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧ qArea γ h (c 0).finiteTrace = 0

end MoT.S13O

import IGBlueprint.S76WeldingData
import MoT.Anc15Def
import MoT.S13C0Def
import MoT.Sk15DefA
import MoT.Anc11Def

/-!
# Section 15: words

* `ContactClock`: the local time of the contacts (row D15.T); `contactChart`: the chart `f_v`; `stopStage`: the path stopped at a time;
  `pointWord`: the forces `w-2` at `0+` and `-4` at `x`.
* `armOf`, `contactChain`: the reversed arm in the chart `1 - x/z`, and the beads between it and the interval `(0,x)`.
* `beadLen`, `Chain.trunc`, `record`: the record `B_L` of a chain (row D15.R); `LeftGood`: chains which their records determine.
* `contactLaw`, `tall`, `Reads`: the experiment `𝒫'` 2.1 and "the records tend to those of the law `μ`".
* `labelsBelow`: the beads of a labelled chain with label below `δ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

open MoT.Anc

/-! ## The contact clock (D15.T) -/

/-- The law of the forward chord with one force `w - 2` on the right of `0`. -/
def fwdLaw (γ w : ℝ) : Measure Stage := stageLaw (γ ^ 2) (.one .right 0 (w - 2))

/-- `ℓ` is **the local time of the contacts** (the zeros of `V - U`) of the chord `SLE_k(0; w-2)`, normalized by the count of gaps, of index
`(1-p)/2`, `p = 2w/k`. By `GapClock` it is unique up to a null set. -/
structure ContactClock (γ w : ℝ) (ℓ : Stage → ℝ≥0 → ℝ≥0) : Prop where
  meas : ∀ t, AEMeasurable (fun a => ℓ a t) (fwdLaw γ w)
  clock : ∀ᵐ a ∂fwdLaw γ w,
    Lev.IsClock (contactTimes a) (ℓ a) ∧ Lev.GapClock ((1 - 2 * w / γ ^ 2) / 2) (contactTimes a) (ℓ a)

/-- `T_s`, the right inverse of the clock. -/
def cT (ℓ : Stage → ℝ≥0 → ℝ≥0) (a : Stage) (s : ℝ≥0) : ℝ≥0 := Lev.invR (ℓ a) s

/-- `x_s = η(T_s)`. -/
def cX (ℓ : Stage → ℝ≥0 → ℝ≥0) (a : Stage) (s : ℝ≥0) : ℝ := contactPoint (ℓ a) a s

/-- `f_v = g_{T_v} - U_{T_v}` on the real line to the right of `x_v`. -/
def contactChart (ℓ : Stage → ℝ≥0 → ℝ≥0) (a : Stage) (v : ℝ≥0) (x : ℝ) : ℝ := (a.centered (cT ℓ a v) x).re

/-- The driver, the force points and the trace, stopped at the time `t`. -/
def stopStage (a : Stage) (t : ℝ≥0) : Stage where
  W u := a.W (min t u)
  V s i u := a.V s i (min t u)
  life := a.life
  η u := a.η (min t u)

/-- The forces `w - 2` at `0+` and `-4` at `x`. The path of this word lives until its driver meets the force point of `x`. -/
def pointWord (w x : ℝ) : Word := ⟨[], [(0, w - 2), (x, -4)]⟩

/-- The word of the arm in the chart `z/(x-z)`: the force `w - 2` at `0+` and `k - w` at `-1`. -/
def armWord (γ w : ℝ) : Word := ⟨[(-1, γ ^ 2 - w)], [(0, w - 2)]⟩

/-! ## The arm and the beads between the arm and the interval -/

/-- The inverse of the chart `z ↦ 1 - x/z`. -/
def fromContact (x : ℝ) (z : ℂ) : ℂ := x / (1 - z)

/-- The path `c` from `0` to `x`, reversed and mapped by `z ↦ 1 - x/z` (`Anc.exchange_toContact`): a path from `0` to `∞`. -/
def armOf (x : ℝ) (c : Curve) : Curve := changeEnds (c.map (toContact x))

/-- **The chain of the beads between the path `c` from `0` to `x` and the interval `(0,x)`**, in order from `x` to `0`, for the field `h`:
in the chart `1 - x/z` it is the sector to the left of the reversed arm. The interval is the left bank. -/
def contactChain (γ x : ℝ) (c : Curve) (h : HField) : Chain (Bead γ) :=
  sector γ 0 (RawChain.single (chg γ hWin (fromContact x) h, fun _ : Fin 1 => armOf x c))

/-- What is needed of a chord to read its left sector near `0`. (Deterministic; almost sure for all chords here by `S12G`.) -/
structure ArmGood (c : Curve) : Prop where
  simple : c.Simple
  chord : halfChord c
  order : ∀ s, S13C0.Outwards c s

/-! ## Records of a chain (D15.R) -/

/-- **The record `B_L`** (text §15, "Two readings of the same complete beads"): all beads whose left prefix is below `L`, complete and in their
order, as a chain. Difference from the text: no default if the whole left length is at most `L` (then the record is the whole chain). -/
def record (γ L : ℝ) : Chain (Bead γ) → Chain (Bead γ) := Chain.trunc (beadLen γ .left) (ENNReal.ofReal L)

theorem record_record (γ : ℝ) {L M : ℝ} (h : L ≤ M) (C : Chain (Bead γ)) : record γ L (record γ M C) = record γ L C :=
  Chain.trunc_trunc _ (ENNReal.ofReal_le_ofReal h) C

/-- A labelled chain which its records determine: different labels, positive finite left lengths, the same in all dilated charts, finite left
prefixes. -/
structure LeftGood (γ : ℝ) (r : RawChain HField) : Prop where
  labels : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j
  length : ∀ i, (r i).isSome → 0 < bankTotal γ (fieldAt r i) .left ∧ bankTotal γ (fieldAt r i) .left < ⊤
  charts : ∀ i, (r i).isSome → ∀ a : ℝ, 0 < a →
    bankTotal γ (chg γ hWin (mulChart a) (fieldAt r i)) .left = bankTotal γ (fieldAt r i) .left
  pre : ∀ i, (r i).isSome →
    (∑' j, if (r j).isSome ∧ lab r j < lab r i then bankTotal γ (fieldAt r j) .left else 0) < ⊤

/-! ## The experiment -/

/-- The measure `1{x_s < 1} ds ⊗ P` on labels and chords. -/
def contactLaw (γ w : ℝ) (ℓ : Stage → ℝ≥0 → ℝ≥0) : Measure (ℝ≥0 × Stage) :=
  (Lev.leb.prod (fwdLaw γ w)).restrict {q | cX ℓ q.2 q.1 < 1}

/-- The record of the chain at the contact `x_s`, for the field `h + b`; `q = (((s, a), h), b)`. -/
def tall (γ : ℝ) (ℓ : Stage → ℝ≥0 → ℝ≥0) (L : ℝ) (q : ((ℝ≥0 × Stage) × HField) × ℝ) : Chain (Bead γ) :=
  record γ L (contactChain γ (cX ℓ q.1.1.2 q.1.1.1) (q.1.1.2.segment (cT ℓ q.1.1.2 q.1.1.1)) (shift q.1.2 q.2))

/-- **"The records of the chain at the contact tend to those of `μ`."** The contact is chosen by `ds ⊗ P` on `x_s < 1`, the field is
`G - (w/γ) log|z|`, independent, and the height `b` is uniform on `[N, 2N]`, independent. The laws converge on every fixed bounded Borel
function of the record. -/
def Reads (γ w : ℝ) (ℓ : Stage → ℝ≥0 → ℝ≥0) (μ : Measure (Chain (Bead γ))) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ f : Chain (Bead γ) → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
    Tendsto (fun N : ℝ => ∫ q, f (tall γ ℓ L q) ∂((contactLaw γ w ℓ).prod (modelH (w / γ))).prod (heightLaw N)) atTop
      (𝓝 ((contactLaw γ w ℓ).real univ * ∫ C, f (record γ L C) ∂μ))

/-- The entries with label below `δ`. -/
def labelsBelow (δ : ℝ) (r : RawChain HField) : RawChain HField := fun n => if lab r n < δ then r n else none

end MoT.Sk15

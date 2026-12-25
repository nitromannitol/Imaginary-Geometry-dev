import MoT.SrfCut
import MoT.SrfFan

/-!
# Words for the numbered statements of Section 13 (text §13, "Independent sectors for arbitrary positive weights")

* `auxLaw γ w`: the law `P_w` of the text, on ordered chains of beads.
* `decorate ρ μ`: independent curves in the beads of a chain with any law `ρ`.
* `flip`: the reflection `z ↦ -z̄` of a field.
* `ThinChain`: the last sentence of 13.1.
* `seamStart`, `seamLen`, `openSeam`: the length coordinate on the concatenated chord (13.3, 13.4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **The law `P_w`** of the text, for all `w > 0`: the part to the right of an independent `SLE_k(0; w-2)` in a
wedge of weight `2 + w`. The text takes `P_w = W_w` for `w ≥ k/2`, and for `w < k/2` the law of the middle one
of three pieces, which is read "as the right part" of exactly this cut (proof of 13.1). That both agree is part of
13.1. Clause 1 of 13.1 leaves no other choice (`auxLaw_unique`). -/
def auxLaw (γ w : ℝ) : Measure (Chain (Bead γ)) := (cutWedge γ 2 w).map (sector γ 1)

/-- Give each bead of a chain of law `ρ` an independent `n`-tuple of curves of law `μ`. -/
def decorate {n : ℕ} (ρ : Measure (RawChain HField)) (μ : Measure (Fin n → Curve)) :
    Measure (RawChain (Dec hWin n)) :=
  (ρ.prod (Measure.infinitePi fun _ : ℕ => asProb μ)).map attach

/-- `ρ` is a law of labelled fields whose chain of surfaces has law `P_w`. -/
def Represents (γ w : ℝ) (ρ : Measure (RawChain HField)) : Prop :=
  HasLawOn ρ (plainBeads γ) (auxLaw γ w)

/-- The beads of `P_{a+b}`, each with an independent `SLE_k(a-2; b-2)` from the opening to the closing point:
"On a chain the kernel is the product on its marked beads from opening to closing". -/
def cutAux (γ a b : ℝ) (ρ : Measure (RawChain HField)) : Measure (RawChain (Dec hWin 1)) :=
  decorate ρ (oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2)))

/-- The field seen in the mirror `z ↦ -z̄`; the marks `0`, `∞` stay, the banks are exchanged. -/
def flip (h : HField) : HField :=
  Classical.epsilon fun k => ∀ φ : Test hWin, k φ = h (asTest hWin fun z => φ (-star z))

/-- The last sentence of 13.1: "a chain of finite marked disks with positive finite area and lengths on each,
finite prefixes and both total lengths infinite". There are infinitely many beads, all with different labels. -/
structure ThinChain (γ : ℝ) (r : RawChain HField) : Prop where
  infinite : {i | (r i).isSome}.Infinite
  labels : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j
  area : ∀ i, (r i).isSome → 0 < qArea γ (fieldAt r i) univ ∧ qArea γ (fieldAt r i) univ < ⊤
  length : ∀ i s, (r i).isSome → 0 < bankTotal γ (fieldAt r i) s ∧ bankTotal γ (fieldAt r i) s < ⊤
  prefix_area : ∀ i, (r i).isSome →
    (∑' j, if (r j).isSome ∧ lab r j < lab r i then qArea γ (fieldAt r j) univ else 0) < ⊤
  prefix_length : ∀ i s, (r i).isSome →
    (∑' j, if (r j).isSome ∧ lab r j < lab r i then bankTotal γ (fieldAt r j) s else 0) < ⊤
  total : ∀ s, (∑' j, if (r j).isSome then bankTotal γ (fieldAt r j) s else 0) = ⊤

/-! ## The length coordinate on the concatenated chord -/

/-- Length of the chord in the bead `i`, from the pieces on the left. -/
def seamLen (γ : ℝ) (d : Side → CutData) (i : ℕ) : ℝ≥0∞ :=
  ∑' m, if ((d .left).out m).isSome ∧ (d .left).idx m = i then
    bankTotal γ (fieldAt (d .left).out m) .right else 0

/-- Length of the chord in all beads before the bead `i`. -/
def seamStart (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) (i : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r i then seamLen γ d j else 0

/-- The open interval from `a` to `a + l` on the line of lengths. -/
def lenIoo (a l : ℝ≥0∞) : Set ℝ := {x | a < ENNReal.ofReal x ∧ ENNReal.ofReal x < a + l}

/-- The open interval of the chord inside the ambient bead `i`. -/
def beadInterval (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) (i : ℕ) : Set ℝ :=
  lenIoo (seamStart γ r d i) (seamLen γ d i)

/-- `O_L` (`s = left`), `O_R` (`s = right`): the union of the open length intervals of the output beads on the
inner bank of the side `s`. The beads of one output chain are read in their own order, so this is a function
of that chain alone. -/
def openSeam (γ : ℝ) (e : RawChain HField) (s : Side) : Set ℝ :=
  ⋃ m ∈ {m | (e m).isSome}, lenIoo
    (∑' j, if (e j).isSome ∧ lab e j < lab e m then bankTotal γ (fieldAt e j) s.opp else 0)
    (bankTotal γ (fieldAt e m) s.opp)

/-! ## Several curves -/

/-- Keep the curve `j` only. -/
def keep {n : ℕ} (j : Fin n) (r : RawChain (Dec hWin n)) : RawChain (Dec hWin 1) :=
  r.map fun p => (p.1, fun _ => p.2 j)

/-- The common length of each curve from its two sides, with null contacts: the right bank of the sector left of
the curve `j` and the left bank of the sector right of it are matched. Lengths on the two banks are added over
the pieces of the two sectors only, so an arc of positive length on which the curve `j` touches a
neighbouring curve would destroy the matching. -/
def FanMatches (γ : ℝ) {n : ℕ} (d : Fin (n + 1) → CutData) : Prop :=
  ∀ j : Fin n, Matched γ (d j.castSucc) .right (d j.succ) .left

/-! ## Tests -/

theorem rawDecorated_eq (γ W : ℝ) {n : ℕ} (μ : Measure (Fin n → Curve)) :
    rawDecorated γ W μ = decorate (rawWedge γ W) μ := rfl

/-- A bead with label `0` alone: its interval of lengths begins at `0`. -/
theorem lenIoo_zero_top : lenIoo 0 ⊤ = Ioi 0 := by
  ext x; simp [lenIoo]

theorem lenIoo_zero_right (a : ℝ≥0∞) : lenIoo a 0 = ∅ := by
  ext x
  simp only [lenIoo, add_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  exact fun h h' => absurd h' (not_lt.2 h.le)

/-- `P_w` is the only law which satisfies the first clause of 13.1. -/
theorem auxLaw_unique {γ w : ℝ} {μ ν : Measure (Chain (Bead γ))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : HasLawOn (cutWedge γ 2 w) (fun r => (sector γ 0 r, sector γ 1 r)) (μ.prod ν)) : ν = auxLaw γ w := by
  have h2 : AEMeasurable Prod.snd ((cutWedge γ 2 w).map fun r => (sector γ 0 r, sector γ 1 r)) :=
    measurable_snd.aemeasurable
  have h3 := AEMeasurable.map_map_of_aemeasurable h2 h.1
  rw [h.2, Measure.map_snd_prod, measure_univ, one_smul] at h3
  exact h3

end MoT.Anc

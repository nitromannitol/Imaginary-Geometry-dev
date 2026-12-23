import IGBlueprint.Lib.N79_1FedPsdPts
import IGBlueprint.Lib.N79_1FedEvt

/-!
# `PathDoor` of node 79.1: the texts with a late time

In `N79_1FedPsd.PathDoor` the contact with the wall comes at any time after `s`. Another turn of the path may go through the same point between `s` and the contact. In the domain
after the time `s` this is again a repeated contact with the edge, so the part would contain the whole problem again. Repair: the contact comes shortly after `s`,
while the driver has moved by at most `κ` (`short`, `soon`). Then no other turn comes between, and the path is up to the contact in one cap at its tip.
`RootDoor` can choose such a time, because the earlier turns through one point are at times away from the contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N24_2Fin (pc pd)

attribute [local instance] N22_1Fin.fldStd

/-- `PathGood` for contacts in the time `b` after `s`, if the driver moves little. -/
def LateGood (p : PairParameters) (I : AnnularCut) (x : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (c ε : ℚ) (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℝ) (d : Door)
    (z : Cod) : Prop :=
  d.On (pastWall I x (pd z).1 s k o ρ) o ρ → Free I x (pd z).1 s d → Short κ s b (pd z).1 → ∀ A : Curve, RefLine I x (pd z).1 A → ∀ t ∈ Ioo (0:ℝ) 1,
    A.run t ∉ Past I x (pd z).1 s → A.run t ∈ Past I x (pd z).1 ((s : ℝ≥0) + (b : ℝ≥0)) → d.At rot A t →
      let g := d.read (chi p.q) (readHalf p I c ε (pd z).2)
      ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y →
        (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
          ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g

/-- **Part (law of the path given its past), for contacts shortly after the time `s`.** -/
def LateDoor (κ : ℝ) : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ V, Reader V → ∀ c ε : ℚ, 0 < ε →
    2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → ∀ (s b : ℚ≥0), (2 * b : ℝ) ≤ κ^2 → ∀ (k : ℤ) (o ρ : ℚ), 0 < ρ → |(o : ℝ) + c| + ρ < ε →
      ∀ D : (ℕ → ℝ) → Door, ∀ [IsFiniteMeasure ((L (refWord p I)).map pc)],
        Wallwise ((L (refWord p I)).map pc) (fun z => code (pastWall I x (pd z).1 s k o ρ)) fun w z => LateGood p I x V c ε κ s b k o ρ (D w) z

variable (p : PairParameters) (I : AnnularCut) (x : ℝ) (c ε : ℚ) (κ : ℝ)

/-- `Meets`, with the contact in the time `b` after `i.s`. -/
structure MeetsLate (i : Idx) (b : ℚ≥0) (ω : Cod × HField) (A : Curve) (d : Door) (t τ : ℝ) : Prop extends Meets p I x c ε i ω A d t τ where
  short : Short κ i.s b (pd ω.1).1
  soon : A.run t ∈ Past I x (pd ω.1).1 ((i.s : ℝ≥0) + (b : ℝ≥0))

/-- The path leaves the line `L` at a common contact with the wall, in the time `b` after `i.s`. -/
def BadLate (i : Idx) (b : ℚ≥0) : Set (Cod × HField) :=
  {ω | ∃ (A : Curve) (d : Door) (t τ : ℝ), MeetsLate p I x c ε κ i b ω A d t τ ∧
    ¬ ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' (i.lin p I c ε ω.2).trace}

/-- **`RootDoor` with a late time.** -/
def RootLate : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), Coupled p I L c ε P →
    ∀ᵐ ω ∂P, ∀ A : Curve, RefLine I x (pd ω.1).1 A → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (pd ω.1).2 →
      ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ → τ < 1 ∧ ∃ i : Idx, i.Ok p I c ε ∧ ∃ (b : ℚ≥0) (d : Door) (τ' : ℝ), (2 * b : ℝ) ≤ κ^2 ∧
        MeetsLate p I x c ε κ i b ω A d t τ' ∧ ∃ O ∈ 𝓝 (A.run t), rot '' (i.lin p I c ε ω.2).trace ∩ O ⊆ (I.edgeLine p false c ε y h).trace

/-- **`BadEvent` with a late time.** -/
def LateEvent : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), Coupled p I L c ε P →
    ∀ i : Idx, i.Ok p I c ε → ∀ b : ℚ≥0, NullMeasurableSet (BadLate p I x c ε κ i b) P

/-- The old text contains the new one. -/
theorem lateDoor_of (h : PathDoor) (κ : ℝ) : LateDoor κ := by
  intro p I hp hI hs ht x hx L hL V hV c ε h0 hε hm s b _ k o ρ hρ hb D _
  obtain ⟨h1, h2⟩ := h p I hp hI hs ht x hx L hL V hV c ε h0 hε hm s k o ρ hρ hb D
  exact ⟨h1, h2.mono fun w hw => hw.mono fun z hz a1 a2 _ A hA t htt a3 _ a4 => hz a1 a2 A hA t htt a3 a4⟩

theorem rootDoor_of_late {κ : ℝ} (h : RootLate κ) : RootDoor := by
  intro p I hp hI hs ht x hx L hL c ε P hP
  filter_upwards [h p I hp hI hs ht x hx L hL c ε P hP] with ω k A hA h hh y a t τ hR
  obtain ⟨hτ, i, hi, b, d, τ', -, M, hO⟩ := k A hA h hh y a t τ hR
  exact ⟨hτ, i, hi, d, τ', M.toMeets, hO⟩

end IGBlueprint.Lib.N79_1FedPtd

import IGBlueprint.Lib.N11_4TrimGateStmt
import IGBlueprint.Lib.N11_4TrimHang
import IGBlueprint.Lib.N11_4TrimFar
import IGBlueprint.Lib.N7_4ActiveFresh

/-! # Node 11.4: the alternative chord of the trimmed comparison, cut into statements

The alternative chord is `farAlt J₀ J₁ κ ρ r₀ r₁ N Φ`: a normal chart `Φ` of the region cut out by the trimmed flanks, the crossing with a completion `R`
of it, and the closings taken from one fixed chord `x₀` (each flank of it from the gate to the level `10L` beyond its label, and then the ray to the end point); the weights (those of the two ends in their windows, the readings of the flanks between) are
written as a word of at most `N` marks per side.  The completion `R` is
chosen from the gate pictures, out of countably many curves.

`trimAltStmt_of_parts` derives `TrimAltStmt` from six statements, none of which is proved here:

* `TrimAltChoiceStep`: the completions, off the gates, with a region that has a chart, on a Borel set of records;
* `TrimAltRegionStep`: the region and the gates (`same`, the sides, `ClearPic`, the two neighbourhoods);
* `TrimAltWordStep`: the weights are a word;
* `TrimAltAgreeStep`: the locality clause;
* `TrimAltOrderStep`: the order of the accesses;
* `TrimAltReadStep`: the readings on the rails and seen from the first part.

The last four do not use one another's proofs.  What the root proves itself: Borel measurability of the chord, that it is good, the bound, the tip,
start and goal, and that no mark lies in the window of the far end. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

/-- The completion with its piece of `v`, in the coordinates of the path. -/
def completionSet (J₀ J₁ : Junction) (κ : Shape) (R : MidRec → Curve) (x : MidChord) : Set Sph :=
  dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
    ((R (trim J₀ J₁ κ x)).trace ∪ vSeg (J₀.box κ).F.box
      (vHeight (J₀.box κ).F.box (R (trim J₀ J₁ κ x)).finish)
      (vHeight (J₀.box κ).F.box (x.cross J₀ κ).start))

/-- The rays of the closings of the first end, moved to the height of the record. -/
def closingRays (J₀ : Junction) (κ : Shape) (x₀ : MidChord) (z : MidRec) : Set Sph :=
  ⋃ t : Side, ⋃ P ∈ J₀.flank κ t, dilation (Real.exp (J₀.e.sign * (z.1.1 - x₀.D₀))) ''
    endRay J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish

/-- What the completion does at one chord. -/
structure TrimCompleted (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph)
    (x₀ : MidChord) (R : MidRec → Curve) (x : MidChord) : Prop where
  fit : TrimFit J₀ J₁ κ x₀ (R (trim J₀ J₁ κ x)) (trim J₀ J₁ κ x)
  geom : TrimGeom J₀ J₁ κ x₀ (R (trim J₀ J₁ κ x)) (trim J₀ J₁ κ x)
  /-- the completion misses the gates -/
  free : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails) (completionSet J₀ J₁ κ R x)
  /-- and it stays away from the first part, which it would otherwise cut -/
  off : Disjoint (closure (firstPart J₀ J₁ κ phys x)) (completionSet J₀ J₁ κ R x)
  /-- the curve from which it is made stays near the first end: far out it could touch the flank of one chord and not that of another with
  the same key -/
  near : (R (trim J₀ J₁ κ x)).trace ⊆ J₀.e.near (-(5 * J₀.L))
  /-- in the half plane it lies in the window of the first end -/
  inWin : completionSet J₀ J₁ κ R x ∩ half ⊆ nearWin J₀ κ (trim J₀ J₁ κ x)
  /-- and does not meet the trimmed flanks -/
  offFlanks : Disjoint (completionSet J₀ J₁ κ R x ∩ half) (⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace)
  /-- it crosses the closings at most once, -/
  once : (completionSet J₀ J₁ κ R x ∩ closings J₀ J₁ κ x₀ (trim J₀ J₁ κ x) ∩ half).Subsingleton
  /-- on one of the fixed rays -/
  onRay : completionSet J₀ J₁ κ R x ∩ closings J₀ J₁ κ x₀ (trim J₀ J₁ κ x) ∩ half ⊆
    closingRays J₀ κ x₀ (trim J₀ J₁ κ x)
  /-- and it meets the crossing only at its start -/
  cross : ((R (trim J₀ J₁ κ x)).trace ∪ vSeg (J₀.box κ).F.box
      (vHeight (J₀.box κ).F.box (R (trim J₀ J₁ κ x)).finish)
      (vHeight (J₀.box κ).F.box (x.cross J₀ κ).start)) ∩ (x.cross J₀ κ).trace ⊆
    {(x.cross J₀ κ).start}
  /-- the curve is simple -/
  simple : (R (trim J₀ J₁ κ x)).Simple
  /-- and meets its piece of `v` only at its end -/
  joint : (R (trim J₀ J₁ κ x)).trace ∩ vSeg (J₀.box κ).F.box
      (vHeight (J₀.box κ).F.box (R (trim J₀ J₁ κ x)).finish)
      (vHeight (J₀.box κ).F.box (x.cross J₀ κ).start) ⊆ {(R (trim J₀ J₁ κ x)).finish}

/-- The choices from which the alternative chord is built. -/
structure TrimAltSetup (J₀ J₁ : Junction) (κ : Shape) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph)
    (x₀ : MidChord) (R : MidRec → Curve) (Φ : MidRec → SphereMap) : Prop where
  base : x₀.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀
  simple : HalfFlanks x₀
  gates : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimGateAt J₀ J₁ κ phys W x
  meas : Measurable R
  countable : (range R).Countable
  chart : Measurable fun p : MidRec × Sph => Φ p.1 p.2
  key : ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
    HalfFlanks x → HalfFlanks y → x.key J₀ J₁ κ = y.key J₀ J₁ κ → R (trim J₀ J₁ κ x) = R (trim J₀ J₁ κ y)
  done : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimCompleted J₀ J₁ κ phys x₀ R x
  normal : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    Normal (trimU J₀ J₁ κ x₀ (R (trim J₀ J₁ κ x)) (trim J₀ J₁ κ x)) (midTip J₀ J₁ κ (trim J₀ J₁ κ x))
      (J₀.e.turn (pt 0)) (J₁.e.turn (pt 0)) (Φ (trim J₀ J₁ κ x))

/-- The weights at the record `z` are a word of at most `N` marks per side, bounded by `B`. -/
structure TrimWordAt (J₀ J₁ : Junction) (κ : Shape) (ρ : Side → Sph → ℝ) (r₀ r₁ : Side → ℝ) (N : ℕ) (B : ℝ)
    (Φ : MidRec → SphereMap) (z : MidRec) : Prop where
  ready : (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ z).w.ready
  word : ∃ w : Word, (∃ F : Finset ℝ, ∀ s r, 0 ≤ r → r ∉ F → farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = w.cum s r) ∧
    (∀ s, (w.atSide s).length ≤ N) ∧ ∀ s r, 0 ≤ r → |w.cum s r| ≤ B

/-- The region of the alternative chord and the gates. -/
structure TrimRegionAt (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph)
    (a : ChordData) (x : MidChord) : Prop where
  clearAlt : ∀ i, ClearPic a (phys (x.key J₀ J₁ κ) i)
  sidesAlt : ∀ i, ∀ w ∈ rect, (phys (x.key J₀ J₁ κ) i w ∈
    connectedComponentIn (a.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
      (basePt J₀ J₁ κ phys x) ↔ w.re < 0)
  same : connectedComponentIn (a.region \ firstCut J₀ J₁ κ phys x) (basePt J₀ J₁ κ phys x)
    = firstPart J₀ J₁ κ phys x
  near₁ : ∀ᶠ w in 𝓝[half] (pt 0), a.f w ∈ firstPart J₀ J₁ κ phys x
  far₁ : ∀ᶠ w in 𝓝[half] pole, a.f w ∈
    connectedComponentIn (a.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (basePt J₀ J₁ κ phys x)

/-- **The completions.**  For gates as in `TrimGateStmt` and any fixed chord, completions of the crossing from countably many curves, chosen from
the gate pictures, the same for chords with the same key; and a Borel set of records, containing those of the chords, on which the region cut out
has its three marked points. -/
def TrimAltChoiceStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∀ (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) →
    (∃ S : Set MidRec, MeasurableSet S ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ S) ∧
      ∀ z ∈ S, ∀ i, ContinuousOn (W z i) withRails) →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimGateAt J₀ J₁ κ phys W x) →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GatesClosed J₀ J₁ κ phys x) →
    ∀ x₀ : MidChord, x₀.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x₀ →
      ∃ R : MidRec → Curve, Measurable R ∧ (range R).Countable ∧
        (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
          HalfFlanks x → HalfFlanks y → x.key J₀ J₁ κ = y.key J₀ J₁ κ →
          R (trim J₀ J₁ κ x) = R (trim J₀ J₁ κ y)) ∧
        (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimCompleted J₀ J₁ κ phys x₀ R x) ∧
        ∃ G : Set MidRec, MeasurableSet G ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ G) ∧
          ∀ z ∈ G, TrimGeom J₀ J₁ κ x₀ (R z) z

/-- **The weights are a word**, with uniform bounds. -/
def TrimAltWordStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => J₀.LabelRoom κ →
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∀ phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x)

/-- **The region and the gates.** -/
def TrimAltRegionStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => J₀.LabelRoom κ →
  ∀ (N : ℕ) (B : ℝ) phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x) →
      TrimRegionAt J₀ J₁ κ phys (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x

/-- **The locality clause**, for open sets. Without the room of the junctions the path may touch a flank and cut off a pocket which the alternative chord does not lose. -/
def TrimAltAgreeStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∀ (N : ℕ) (B : ℝ) phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x) ∧
      TrimRegionAt J₀ J₁ κ phys (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x) →
    ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y → x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, IsOpen Z → x.d.agrees y.d Z →
        (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)).agrees (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ y)) Z

/-- **The order of the accesses.** -/
def TrimAltOrderStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ (N : ℕ) (B : ℝ) phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x) ∧
      TrimRegionAt J₀ J₁ κ phys (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x) →
    ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y → x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
        (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
        InOrder (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ y)) (J.e.near a)

/-- **The readings**: on the rails of the gates, and along any way through the first part. The room of the first junction keeps the flanks off the crossing. -/
def TrimAltReadStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => J₀.LabelRoom κ →
  ∀ (N : ℕ) (B : ℝ) phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x) →
      TrimRegionAt J₀ J₁ κ phys (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x →
      let a := farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)
      (∀ i, ∀ z ∈ withRails \ rect, ∀ u v : Sph,
        Tendsto (fun n => InverseOn x.d.f half (phys (x.key J₀ J₁ κ) i (inner n z))) atTop (𝓝 u) →
        Tendsto (fun n => InverseOn a.f half (phys (x.key J₀ J₁ κ) i (inner n z))) atTop (𝓝 v) →
        x.d.sameReading a u v) ∧
      ∀ (l : Filter Sph) [NeBot l], l ≤ 𝓟 (firstPart J₀ J₁ κ phys x) →
        ∀ u ∈ closure half \ half, ∀ v ∈ closure half \ half, ∀ p ∉ hull J₁ κ x.D₁,
        Tendsto id l (𝓝 p) → Tendsto (InverseOn x.d.f half) l (𝓝 u) →
          Tendsto (InverseOn a.f half) l (𝓝 v) → x.d.sameReading a u v

/-- **`TrimAltStmt` from the six statements.** -/
theorem trimAltStmt_of_parts {κ : Shape} (hC : TrimAltChoiceStep κ) (hG : TrimAltRegionStep κ)
    (hW : TrimAltWordStep κ) (hA : TrimAltAgreeStep κ) (hO : TrimAltOrderStep κ) (hR : TrimAltReadStep κ) :
    TrimAltStmt κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁ phys W hWm hWc hat hcl
  obtain ⟨N, B, hB, hword⟩ := hW J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀
  by_cases h0 : ∃ x₀ : MidChord, x₀.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ ∧ HalfFlanks x₀
  swap
  · have no : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → False :=
      fun x ok hs => h0 ⟨x, ok, hs⟩
    exact ⟨N, B, hB, fun _ => default, measurable_const, measurable_const,
      ⟨∅, MeasurableSet.empty, fun x ok hs => (no x ok hs).elim, fun z hz => hz.elim⟩,
      fun x _ ok _ hs => (no x ok hs).elim, fun x _ ok _ hs => (no x ok hs).elim,
      fun x ok hs => (no x ok hs).elim⟩
  obtain ⟨x₀, ok₀, hs₀⟩ := h0
  obtain ⟨R, hRm, hRc, hkey, hdone, G₀, hG₀, hmem, hgeom⟩ :=
    hC J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁ phys W hWm hWc hat hcl x₀ ok₀ hs₀
  have hF₀ := flankBoxes hE.ok₀ κ
  have hF₁ := flankBoxes hE.ok₁ κ
  have hbox : (J₀.box κ).F.box.valid := (box_data hE.ok₀ hκ₀).1.valid.1
  choose Φc hΦm hΦ using fun r : Curve => exists_trimNormal hF₀ hF₁ hbox x₀ r
  set Φ : MidRec → SphereMap := fun z => Φc (R z) z with hΦdef
  have hchart : Measurable fun p : MidRec × Sph => Φ p.1 p.2 := by
    have : Countable (range R) := hRc.to_subtype
    have h1 : Measurable fun q : (MidRec × Sph) × range R => Φc q.2.1 q.1.1 q.1.2 :=
      measurable_from_prod_countable_left fun r => hΦm r.1
    have h2 : Measurable fun p : MidRec × Sph => (⟨R p.1, mem_range_self _⟩ : range R) :=
      (hRm.comp measurable_fst).subtype_mk
    exact h1.comp (measurable_id.prodMk h2)
  have setup : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ :=
    ⟨ok₀, hs₀, hat, hRm, hRc, hchart, hkey, hdone, fun x ok hs => hΦ _ _ (hdone x ok hs).geom⟩
  set alt := farAlt J₀ J₁ κ ρ r₀ r₁ N Φ with halt
  have hm : Measurable alt := measurable_farAlt hρ hchart
  have hmf : Measurable fun p : MidRec × Sph => (alt p.1).f p.2 := measurable_midF hchart
  have hw := hword phys W x₀ R Φ setup
  have hreg := fun x ok hs => hG J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ N B phys W x₀ R Φ setup x ok hs
    (hw x ok hs)
  have both := fun x ok hs => And.intro (hw x ok hs) (hreg x ok hs)
  -- the Borel set of good records
  set G : Set MidRec := G₀ ∩ {z | (alt z).w.ready} with hGdef
  have hGm : MeasurableSet G := by
    have hword' : Measurable fun z => (alt z).w :=
      measurable_fst.comp (comap_measurable (fun d : ChordData => (d.w, d.f)) |>.comp hm)
    have e' : {z | (alt z).w.ready} =
        (fun z => (alt z).w) ⁻¹' ({w : Word | w.ordered} ∩ {w | N42_1EventRead.ready w}) := by
      ext z
      exact ⟨fun h => ⟨h.1, (N42_1EventRead.ready_eq h.1).2 h⟩, fun h => (N42_1EventRead.ready_eq h.1).1 h.2⟩
    rw [hGdef, e']
    exact hG₀.inter (hword' (N7_4.measurableSet_ordered_word.inter N42_1EventRead.measurableSet_ready))
  have hgood : ∀ z ∈ G, (alt z).good := by
    rintro z ⟨hz, hr⟩
    have hn := hΦ (R z) z (hgeom z hz)
    exact (farAlt_good (J₀ := J₀) (x₀ := x₀) (R := R z) hn
      (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1) hr).1
  refine ⟨N, B, hB, alt, hm, hmf, ⟨G, hGm, fun x ok hs => ⟨hmem x ok hs, (hw x ok hs).ready⟩, hgood⟩,
    fun x y okx oky hx hy e Z hZ h => hA J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁ N B phys W x₀ R Φ setup both
      x y okx oky hx hy e Z hZ h,
    fun x y okx oky hx hy e J hJ a h => hO J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B phys W x₀ R Φ setup
      both x y okx oky hx hy e J hJ a h,
    fun x ok hs => ?_⟩
  obtain ⟨w, ⟨F, hF⟩, hlen, hbd⟩ := (hw x ok hs).word
  have hn := setup.normal x ok hs
  have hrd := hR J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ N B phys W x₀ R Φ setup x ok hs (hw x ok hs)
    (hreg x ok hs)
  have g := hreg x ok hs
  have hsg := farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) (x₀ := x₀)
    (R := R (trim J₀ J₁ κ x)) ok hn
  have hcont : ContinuousOn (midF J₁ κ Φ (trim J₀ J₁ κ x)) (closure half) :=
    (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp_continuousOn hn.1.2
  refine
    { bounded₁ := fun s => ⟨N11_4W.length_stepWord N _ s, fun r hr => ?_⟩
      clearAlt := g.clearAlt
      rails := hrd.1
      sidesAlt := g.sidesAlt
      same := g.same
      start₁ := hsg.1
      tip₁ := fun u hu h => ?_
      near₁ := g.near₁
      goal₁ := hsg.2
      far₁ := g.far₁
      reads := hrd.2
      clean := farAlt_clean (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (r₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) _ w hlen F hF hcont }
  · rw [farAlt_cum (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (r₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ) _ w hlen F hF s hr]
    exact hbd s r hr
  · have htip := launch_trim (J₀ := J₀) (J₁ := J₁) (κ := κ) ok
    have e : Φ (trim J₀ J₁ κ x) u = midTip J₀ J₁ κ (trim J₀ J₁ κ x) := by
      have h' : dilation (Real.exp (-midS J₁ κ (trim J₀ J₁ κ x))) (Φ (trim J₀ J₁ κ x) u) =
          dilation (Real.exp (-midS J₁ κ (trim J₀ J₁ κ x))) (midTip J₀ J₁ κ (trim J₀ J₁ κ x)) :=
        (show _ = x.d.launch from h).trans htip.symm
      have h'' := congrArg (dilation (Real.exp (midS J₁ κ (trim J₀ J₁ κ x)))) h'
      have one : ∀ p : Sph, dilation 1 p = p := fun p => by
        induction p using OnePoint.rec with
        | infty => rfl
        | coe v =>
          show ((((1 : ℝ) : ℂ) * v : ℂ) : Sph) = (v : Sph)
          rw [Complex.ofReal_one, one_mul]
      rw [dilation_dilation, dilation_dilation, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one, one] at h''
      exact h''
    exact fibre_unique_of_local hn.1 (trimU_subset J₀ J₁ κ x₀ _ _) (setup.done x ok hs).geom.tip hu
      zero_mem_closure_half e hn.2.1

end IGBlueprint.Lib.N11_4

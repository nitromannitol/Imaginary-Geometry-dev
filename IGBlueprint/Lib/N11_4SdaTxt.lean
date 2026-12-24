import IGBlueprint.Lib.N11_4SdaDefs

/-! # Node 11.4, the walk side: corrected words of the parts 1 and 4

`N11_4SdaDefs.Reads.flank` asks the reading on a flank to be a function `ρ` of the point. For the second walk (`i = false`) this is too much: `PlacedW` does not say that the first
walk `y` stays on the wall in the window, so `y` may run along the wall for one point of `PlacedW` and only touch it at the same place for another one; the readings there
are the value of the wall and nothing. `ReadsX` has two weights: `a` off the wall, `b` where the chart runs along the wall near the point (this is how `Beside.wall` reads);
at a place where `y` only touches or leaves the wall nothing is asked. `TidyX` adds: after its start the path does not pass through the pole (for `i = false` it starts there).

`OkStepX`, `MatchStepX` replace `OkStepW`, `MatchStepW`; `PlacedW`, `StayStep`, `GoodStepW`, `CarryStepW` stay. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sda
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open Strand (Based)

variable {A : Scheme}

/-- The readings in `Z`: off the path `a` off the wall, `b` along the wall; at the points of the path which are not on the wall nothing. -/
structure ReadsX (Z : Set Sph) (s : Side) (a b : Side → ℝ) (x : ArrChord) : Prop where
  off : ∀ t : Side, ∀ v ∈ t.ray, x.d.f (realPt v) ∈ Z → x.d.f (realPt v) ∉ x.P.trace → x.d.f (realPt v) ∉ closure s.physicalRay → x.d.w.cum t |v| = a t
  wall : ∀ t : Side, ∀ v ∈ t.ray, x.d.f (realPt v) ∈ Z → x.d.f (realPt v) ∉ x.P.trace →
    (∀ᶠ u : ℝ in 𝓝 v, x.d.f (realPt u) ∈ closure s.physicalRay) → x.d.w.cum t |v| = b t
  path : ∀ t : Side, ∀ v ∈ t.ray, x.d.f (realPt v) ∈ Z → x.d.f (realPt v) ∈ x.P.trace → x.d.f (realPt v) ∉ closure s.physicalRay → x.d.w.cum t |v| = 0

/-- `Tidy`, and after its start the path does not pass through the pole. -/
structure TidyX (J : Junction) (x : ArrChord) : Prop where
  tidy : Tidy J x
  start : ∀ u ∈ Ioc (0 : ℝ) 1, x.P.run u ≠ pole

/-- What the arrival needs of a point: `FineW` with the new words. -/
structure FineX (Φ : Strand A) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (a b : Side → ℝ) (x y : Curve) (u : Curve × Curve) (m : Curve) (d : ChordData) : Prop where
  ok : OKW Φ.J₁ (.walk Φ.s) (chd Φ x y u m d) r N₀ B₀
  tidy : TidyX Φ.J₁ (chd Φ x y u m d)
  reads : ∀ R : ℝ, 0 ≤ R → Φ.p.clearEnds (Φ.D - 2*R) → ReadsX (Φ.J₁.e.near (ht Φ - R)) Φ.s a b (chd Φ x y u m d)
  slit : Φ.J₁.nearSlit (ht Φ) (way u m) = Φ.J₁.nearSlit (ht Φ) m
  ray : Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ x y Φ.s) = Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (alongRay Φ.s)

/-- **Part 1** (geometry), in place of `OkStepW`. -/
def OkStepX (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    Boxed i (endB i) (p.wall s) → ∃ (Dm : ℝ) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (a b : Side → ℝ), (∀ t, -2 < r t) ∧
      ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ∀ x y u m d, PlacedW Φ x y u m d → FineX Φ r N₀ B₀ a b x y u m d

/-- Two chords with the same weights, whose flanks and paths match in `Z`. -/
structure MeetX (Z : Set Sph) (s : Side) (a b : Side → ℝ) (x y : ArrChord) : Prop where
  reads : ReadsX Z s a b x
  reads' : ReadsX Z s a b y
  thin : Thin Z s x
  thin' : Thin Z s y
  flanks : ∀ t, OrderedMatch Z (x.c t) (y.c t)
  paths : OrderedMatch Z x.P y.P

/-- **Part 4** (geometry), in place of `MatchStepW`. -/
def MatchStepX : Prop :=
  ∀ (J : Junction) (s : Side), J.OK → J.allows (.walk s) → (∃ c, Uses (J.box (.walk s)).X J.e c) → ∀ (r : Side → ℝ), (∀ t, -2 < r t) →
    ∀ (a b : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ), 0 < B → 0 < δ → 0 < H → ∀ R : ℝ, 0 < R → ∃ R' : ℝ, 0 < R' ∧
      ∀ x y : ArrChord, OKW J (.walk s) x r N₀ B₀ → OKW J (.walk s) y r N₀ B₀ → TidyX J x → TidyX J y →
      MeetX (J.e.near (x.height J (.walk s) - R')) s a b x y → x.D = y.D →
      ∀ A D : Comparison 2, arrivalW (J.box (.walk s)).F A r N B δ H → arrivalW (J.box (.walk s)).F D r N B δ H →
        A.before.d = x.zoomed J (.walk s) → D.before.d = y.zoomed J (.walk s) → A.alt.d = D.alt.d →
        (∀ i, EqOn (A.before.place i) (D.before.place i) withRails) → N11_4Rdr.NearAt A D R

end IGBlueprint.Lib.N11_4Sda

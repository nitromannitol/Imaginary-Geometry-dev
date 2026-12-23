import IGBlueprint.Lib.N11_4SdaTxt

/-! # Node 11.4, the walk side: the words of the parts 1, 2 and 4, second correction

Three clauses of `OkStepX` ask too much (arguments on paper):

* `OKW.clean`: a central arc of a shield label may touch its own wall within the level `15L`; the last touching point carries a mark. `OKV` has in place of it `jump` (every mark is a jump of
  the readings) and `thin` (no interval of the line lies on the path and on a flank at once). For `jump` the marks without weight are taken out of the word of the domain (`tid`); the law is
  the same.
* `OKW.bounded`: `PlacedW` allows words of any length. The bound is a hypothesis of part 1 (`OkStepV`) and a conclusion of part 2 (`GoodStepV`), with constants chosen before the copy.
* `ReadsX.path`: where the path only touches the first walk off the wall the reading is that of the first walk. `ReadsV.path` asks it where the chart runs along the path.

`PlacedW`, `StayStep`, `CarryStepW` stay. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open Strand (Based)

variable {A : Scheme}

/-- `OKW` with `jump` and `thin` in place of `clean`. -/
structure OKV (J : Junction) (κ : Shape) (x : ArrChord) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop where
  good : (x.zoomed J κ).good
  bounded : (x.zoomed J κ).bounded N₀ B₀
  tip : x.d.launch = x.P.finish
  launch : (x.zoomed J κ).launch ∈ (J.box κ).F.box.v
  goal : (x.zoomed J κ).goal = J.e.turn (pt 0)
  central : startIn (J.box κ).K J.e (20 * J.L) (15 * J.L) (x.back J κ)
  crossing : (x.back J κ).through (J.box κ).F.box.w ∈ (J.box κ).F.K
  first : (x.back J κ).trace ∩ (J.box κ).F.box.v ⊆ {(x.back J κ).start}
  flanks : ∀ t, J.flankOK (J.flank κ t) t x.D (x.height J κ) (x.c t)
  region : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region
  banks : ∀ s, bank x.d.f s ⊆ (x.c (arriveSide J.e s)).trace ∪ x.P.trace
  meets : ((x.zoomed J κ).region ∩ (J.box κ).F.box.area).Nonempty
  readings : ∀ s, ∀ u ∈ s.ray, (x.zoomed J κ).f (realPt u) ∈ J.e.near (-(20 * J.L)) →
    (x.d.f (realPt u) ∉ x.P.trace → x.d.w.cum s |u| = r s) ∧
    (x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0)
  jump : ∀ u ∈ x.d.w.marks, u ≠ 0 → ∃ t : Side, u ∈ t.ray ∧ ¬ ∀ᶠ z in 𝓝[<] |u|, x.d.w.cum t z = x.d.w.cum t |u|
  thin : ∀ a b : ℝ, a < b → (∀ v ∈ Ioo a b, (x.zoomed J κ).f (realPt v) ∈ Wn J) →
    ∃ v ∈ Ioo a b, x.d.f (realPt v) ∉ x.P.trace ∨ x.d.f (realPt v) ∉ ⋃ t, (x.c t).trace
  path_simple : x.P.Simple
  path_base : x.P.start ∉ half
  tip_off : ∀ t, x.P.finish ∉ (x.c t).trace
  far_off : x.d.f pole ∉ x.P.trace
  center : Disjoint ((J.box κ).F.box.fromW (x.back J κ)).trace
    ((J.box κ).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})

/-- The readings in `Z`: off the path `a` off the wall, `b` along the wall; along the path off the wall nothing. -/
structure ReadsV (Z : Set Sph) (s : Side) (a b : Side → ℝ) (x : ArrChord) : Prop where
  off : ∀ t : Side, ∀ v ∈ t.ray, x.d.f (realPt v) ∈ Z → x.d.f (realPt v) ∉ x.P.trace → x.d.f (realPt v) ∉ closure s.physicalRay → x.d.w.cum t |v| = a t
  wall : ∀ t : Side, ∀ v ∈ t.ray, x.d.f (realPt v) ∈ Z → x.d.f (realPt v) ∉ x.P.trace →
    (∀ᶠ u : ℝ in 𝓝 v, x.d.f (realPt u) ∈ closure s.physicalRay) → x.d.w.cum t |v| = b t
  path : ∀ t : Side, ∀ v ∈ t.ray, x.d.f (realPt v) ∈ Z → (∀ᶠ u : ℝ in 𝓝 v, x.d.f (realPt u) ∈ x.P.trace) →
    x.d.f (realPt v) ∉ closure s.physicalRay → x.d.w.cum t |v| = 0

/-- The domain with the word without the marks of no weight. -/
def tid (d : ChordData) : ChordData := ⟨tidy d.w, d.f⟩

/-- What the arrival needs of a point: `FineX` with the new words. -/
structure FineV (Φ : Strand A) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (a b : Side → ℝ) (x y : Curve) (u : Curve × Curve) (m : Curve) (d : ChordData) : Prop where
  ok : OKV Φ.J₁ (.walk Φ.s) (chd Φ x y u m d) r N₀ B₀
  tidy : TidyX Φ.J₁ (chd Φ x y u m d)
  reads : ∀ R : ℝ, 0 ≤ R → Φ.p.clearEnds (Φ.D - 2*R) → ReadsV (Φ.J₁.e.near (ht Φ - R)) Φ.s a b (chd Φ x y u m d)
  slit : Φ.J₁.nearSlit (ht Φ) (way u m) = Φ.J₁.nearSlit (ht Φ) m
  ray : Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ x y Φ.s) = Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (alongRay Φ.s)

/-- **Part 1** (geometry), in place of `OkStepX`. -/
def OkStepV (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    Boxed i (endB i) (p.wall s) → ∃ (Dm : ℝ) (r a b : Side → ℝ), (∀ t, -2 < r t) ∧
      ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ∀ (N₀ : ℕ) (B₀ : ℝ) (x y : Curve) (u : Curve × Curve) (m : Curve) (d : ChordData), PlacedW Φ x y u m d → d.bounded N₀ B₀ →
          FineV Φ r N₀ B₀ a b x y u m (tid d)

/-- **Part 2** (measure), in place of `GoodStepW`: the words of the domains are bounded. -/
def GoodStepV (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    Boxed i (endB i) (p.wall s) → ∃ (Dm : ℝ) (N₀ : ℕ) (B₀ : ℝ), ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∃ (κ : Kernel ((View × (Curve × Curve)) × Curve) Curve) (G : Set ((View × (Curve × Curve)) × Curve)), IsFiniteKernel κ ∧ N11_4Rdd2.Ana G ∧
        (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (∀ᵐ z ∂Φ.law₁ x y, ((Φ.view x y, z.1), z.2) ∈ G) ∧
          Φ.law₂ x y = Φ.law₁ x y ⊗ₘ ((κ.map (zoomEnd J₁.e (-(ht Φ)))).comap (fun z : (Curve × Curve) × Curve => ((Φ.view x y, z.1), z.2)) (by fun_prop))) ∧
        ∀ q ∈ G, ∃ x y d, PlacedW Φ x y q.1.2 q.2 d ∧ d.bounded N₀ B₀ ∧ q.1.1 = Φ.view x y ∧ κ q = awl Φ d

/-- Two chords with the same weights, whose flanks and paths match in `Z`. -/
structure MeetV (Z : Set Sph) (s : Side) (a b : Side → ℝ) (x y : ArrChord) : Prop where
  reads : ReadsV Z s a b x
  reads' : ReadsV Z s a b y
  thin : Thin Z s x
  thin' : Thin Z s y
  flanks : ∀ t, OrderedMatch Z (x.c t) (y.c t)
  paths : OrderedMatch Z x.P y.P

/-- **Part 4** (geometry), in place of `MatchStepX`. -/
def MatchStepV : Prop :=
  ∀ (J : Junction) (s : Side), J.OK → J.allows (.walk s) → (∃ c, Uses (J.box (.walk s)).X J.e c) → ∀ (r : Side → ℝ), (∀ t, -2 < r t) →
    ∀ (a b : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ), 0 < B → 0 < δ → 0 < H → ∀ R : ℝ, 0 < R → ∃ R' : ℝ, 0 < R' ∧
      ∀ x y : ArrChord, OKV J (.walk s) x r N₀ B₀ → OKV J (.walk s) y r N₀ B₀ → TidyX J x → TidyX J y →
      MeetV (J.e.near (x.height J (.walk s) - R')) s a b x y → x.D = y.D →
      ∀ A D : Comparison 2, arrivalW (J.box (.walk s)).F A r N B δ H → arrivalW (J.box (.walk s)).F D r N B δ H →
        A.before.d = x.zoomed J (.walk s) → D.before.d = y.zoomed J (.walk s) → A.alt.d = D.alt.d →
        (∀ i, EqOn (A.before.place i) (D.before.place i) withRails) → N11_4Rdr.NearAt A D R

/-- The parts of the arrival of one walk. -/
structure StepsV (i : Bool) (k : ℝ) (p : Profile) : Prop where
  stay : StayStep i k p
  ok : OkStepV i k p
  good : GoodStepV i k p
  carry : CarryStepW i k p

variable {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- **The geometry of the chord.** -/
theorem OKV.bare (ok : OKV J κ x r N₀ B₀) : (bare x).OK J κ 0 N₀ B₀ where
  good := ⟨N4_6.ready_bare, ok.good.2⟩
  bounded := fun s => ⟨by cases s <;> exact Nat.zero_le _, fun y hy => by
    show |Word.bare.cum s y| ≤ B₀
    rw [bare_cum, abs_zero]
    exact (abs_nonneg _).trans ((ok.bounded s).2 y hy)⟩
  tip := ok.tip
  launch := ok.launch
  goal := ok.goal
  central := ok.central
  crossing := ok.crossing
  first := ok.first
  flanks := ok.flanks
  region := ok.region
  banks := ok.banks
  meets := ok.meets
  readings := fun s u _ _ => ⟨fun _ => bare_cum s _, fun _ => bare_cum s _⟩
  clean := fun u hu => by
    have h : u ∈ Word.bare.marks := hu
    rcases h with h | ⟨i, -⟩ | ⟨i, -⟩
    · exact fun h0 => absurd h h0
    · exact i.elim0
    · exact i.elim0
  path_simple := ok.path_simple
  path_base := ok.path_base
  tip_off := ok.tip_off
  far_off := ok.far_off
  center := ok.center

end IGBlueprint.Lib.N11_4Sdo

import IGBlueprint.Lib.N11_4SsnTxt

/-! # Node 11.4, the middle of a walk: the parts of `SeenPartW`

`Posed Φ Z z`: the chord `z.d` after the path `z.P` between the flank and the middle, with its readings in `Z`. A state is posed, and so is the state after a stroke.
* `PoseStep`: a ready state is posed.
* `AfterStep` (Loewner, one time): after a stroke there is a posed chord.
* `RimStep` (plane topology, no probability, no label): two posed chords whose flanks and paths agree in a band look the same from a point.
* `RecStep` (paths): records which match, with the same missing ends, give the same middle, matching first walks and paths, and the same key.
* `PocketStep` (plane topology): what the first strokes shut off beside the gate `0`.
The assembly is in `N11_4Ssn`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open Strand (Based)

variable {A : Scheme}

/-- The chord of `z` is the domain after the path `z.P`; its readings are known in `Z`. The word may be over (`ordered`, not `ready`): the last stroke may
have come to its end. -/
structure Posed (Φ : Strand A) (Z : Set Sph) (z : Pt) : Prop where
  chart : Extended z.d.f half z.d.region
  sub : z.d.region ⊆ half
  ordered : z.d.w.ordered
  lane : ∃ φ V, N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V ∧ z.P.trace ⊆ closure V ∧ z.d.region ⊆ V
  simple : z.P.Simple
  start : z.P.start = Φ.a.turn (pt 0)
  tip : z.d.launch = z.P.finish
  off : Disjoint z.P.trace z.x.openTrace
  goal : z.d.goal = Φ.b.turn (pt 0)
  aim : Φ.b.turn (pt 0) ∉ z.P.trace
  region : IsComp (half \ ((⋃ t, (flk Φ z.x z.y t).trace) ∪ z.P.trace)) z.d.region
  banks : ∀ t, bank z.d.f t ⊆ (flk Φ z.x z.y (departSide Φ.a t)).trace ∪ z.P.trace
  readings : Readings Φ Z z

/-- The state after the stroke `σ`, with the chord `g`. -/
def tot (z : Pt) (σ : Curve) (g : ChordData) : Pt := ⟨z.x, z.y, z.μ, z.u, z.m.join σ, g⟩

/-- `p` comes before `q` on the path `c`. -/
def Before (c : Curve) (p q : Sph) : Prop := ∃ s ∈ unitInterval, ∃ t ∈ unitInterval, s < t ∧ c.run s = p ∧ c.run t = q

/-- Off `W` the paths `c`, `c'` have the same points in `Z`, in the same order. -/
structure OffSame (W Z : Set Sph) (c c' : Curve) : Prop where
  set : (c.trace \ W) ∩ Z = (c'.trace \ W) ∩ Z
  order : ∀ p ∈ (c.trace \ W) ∩ Z, ∀ q ∈ (c.trace \ W) ∩ Z, (Before c p q ↔ Before c' p q)

/-- The flanks and the paths of two states agree in `Z`. -/
structure Alike (Φ : Strand A) (Z : Set Sph) (z z' : Pt) : Prop where
  mid : z.x = z'.x
  wall : wal Φ z.y ∩ Z = wal Φ z'.y ∩ Z
  path : OffSame (wal Φ z.y) Z z.P z'.P

/-- A point of `B` on the boundary, inside the band, is seen from `O` in the chord `g`. -/
def Sees (g : ChordData) (O : Region) (c : Sph) (r : ℝ) (B : Set Sph) : Prop :=
  ∃ v : ℝ, (𝓝[half ∩ g.f ⁻¹' O] realPt v).NeBot ∧ g.f (realPt v) ∈ interior (band (level c) r) ∧ g.f (realPt v) ∈ B

/-- What is seen from `O` in the chord `g` has a place on the line of `g'`. -/
def Places (g g' : ChordData) (O : Region) (c : Sph) (r : ℝ) : Prop :=
  ∀ v : ℝ, (𝓝[half ∩ g.f ⁻¹' O] realPt v).NeBot → g.f (realPt v) ∈ interior (band (level c) r) →
    ∃ v' : ℝ, Tendsto (InverseOn g'.f half ∘ g.f) (𝓝[half ∩ g.f ⁻¹' O] realPt v) (𝓝 (realPt v'))

/-- **A ready state is posed.** -/
def PoseStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ N₀ B₀ z, Ready Φ N₀ B₀ z → Posed Φ (zone Φ z) z

/-- The pieces of the path of a state which is about to draw follow one another. -/
structure Linked (z : Pt) : Prop where
  first : z.u.2.finish = z.u.1.start
  second : z.u.1.finish = z.m.start
  last : z.m.finish = z.d.launch
  path : z.P = way z.u z.m

/-- **After a stroke there is a posed chord.** Loewner evolution at one time `t ≤ life`. -/
def AfterStep : Prop := ∀ (A : Scheme) (Φ : Strand A) (z : Pt) (σ : Curve), Posed Φ univ z → Linked z → Stroke Φ z σ →
  ∃ g, AfterPart z.d σ g ∧ Posed Φ univ (tot z σ g) ∧ (tot z σ g).P = z.P.join σ ∧ g.region ⊆ z.d.region

/-- **Two posed chords which agree in a band look the same.** Either the middle and something else are in sight, or the paths are the same and both the path and the
free part of the flank are in sight. -/
def RimStep : Prop := ∀ (A : Scheme) (Φ : Strand A) (Z : Set Sph) (z z' : Pt) (c : Sph) (r : ℝ), Posed Φ Z z → Posed Φ Z z' → Alike Φ Z z z' →
  0 < r → band (level c) r ⊆ Z → c ∈ z.d.region → c ∈ z'.d.region → seenOf z.d.region c r = seenOf z'.d.region c r →
  ((Sees z.d (seenOf z.d.region c r) c r z.x.openTrace ∧ Sees z.d (seenOf z.d.region c r) c r z.x.openTraceᶜ) ∨
    (z.P = z'.P ∧ Sees z.d (seenOf z.d.region c r) c r (wal Φ z.y \ z.P.trace) ∧ Sees z.d (seenOf z.d.region c r) c r z.P.trace)) →
  Places z.d z'.d (seenOf z.d.region c r) c r ∧ SameRim Φ.k c r (seenOf z.d.region c r) z.d z'.d ∧
    (z.P = z'.P → SameSide c r (seenOf z.d.region c r) z.d z'.d)

/-- **Records which match.** The windows reach `R` levels in from the shields at both ends. -/
def RecStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∃ Dm Rc : ℝ, 0 ≤ Rc ∧ ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ R : ℝ, 0 ≤ R → p.clearEnds (D - 2*(R + Rc)) → ∀ x x' y y' u m m', Around Φ x y → Around Φ x' y' → Over Φ y u m → Over Φ y' u m' →
        (way u m).Simple → (way u m').Simple →
        (Φ.view x y).2 = (Φ.view x' y').2 → Φ.Match (R + Rc) (Φ.view x y).1 (Φ.view x' y').1 (u.1.join m) (u.1.join m') →
        x = x' ∧ (∀ e : End, OrderedMatch (e.near (Φ.h e - R)) (flk Φ x y Φ.s) (flk Φ x' y' Φ.s) ∧
          OrderedMatch (e.near (Φ.h e - R)) (way u m) (way u m')) ∧
        (∀ t, Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (flk Φ x y t) = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (flk Φ x' y' t)) ∧
        ∀ t, Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ x y t) = Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ x' y' t)

/-- **What the first strokes shut off beside the gate `0`** is the same for two walks which match in the window: the later parts of the walks lie outside. -/
def PocketStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ H : ℝ), ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ z z' m m', Ready Φ N₀ B₀ z → Ready Φ N₀ B₀ z' → Over Φ z.y z.u m → Over Φ z'.y z'.u m' →
        (way z.u m).Simple → (way z'.u m').Simple → z.u = z'.u → z.x = z'.x → z.μ = .fresh → z'.μ = .fresh → ∀ R : ℝ, 0 ≤ R → p.clearEnds (D - 2*R) →
        OrderedMatch (Φ.a.near (Φ.h Φ.a - R)) (flk Φ z.x z.y Φ.s) (flk Φ z'.x z'.y Φ.s) →
        OrderedMatch (Φ.a.near (Φ.h Φ.a - R)) (way z.u m) (way z'.u m') →
        ∀ σ σ', Stroke Φ z σ → Stroke Φ z' σ' → (z.m.join σ).Prefix m → (z'.m.join σ').Prefix m' →
        ∀ g, Seat Φ H z 0 g → Seat Φ H z' 0 g → ∀ r : ℝ, 0 < r → band (level (g rCenter)) r ⊆ Φ.a.near (Φ.h Φ.a - R) →
          seenOf (z.d.region \ σ.trace) (g rCenter) r = seenOf (z'.d.region \ σ'.trace) (g rCenter) r ∧
          OrderedMatch (closure (seenOf (z.d.region \ σ.trace) (g rCenter) r)) σ σ'

end IGBlueprint.Lib.N11_4Ssn

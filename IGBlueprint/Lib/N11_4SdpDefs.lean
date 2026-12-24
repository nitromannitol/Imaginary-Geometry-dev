import IGBlueprint.Lib.N11_4SdeDefs
import IGBlueprint.Lib.N11_4StrokesUp
import IGBlueprint.Lib.N11_4RomDef
import IGBlueprint.Lib.N11_3RmuDef
import IGBlueprint.Lib.N11_4Exterior

/-!
# Node 11.4, the departure of a walk: the cut

Both walks of a side are one pass along a wall, seen in a chart: the first in the pocket beside the middle, the second between the first
walk and the middle, read from the top. `Lane` is the domain of such a pass, `Carry` the pass with its wall. The open steps:

* `CarryStep i`: the law of the walk `i` is that of a pass in a lane, with a Borel kernel and a Borel set of good middles and first walks.
* `FrontStep`, `LineStep`: two facts on one pass. A pass whose wall is positive at its start has the fronts of its first chord; a pass whose
  wall is not positive up to the first visit of a closed set runs along the wall up to there.
* `CompareStep`: the comparison of 11.3 at the shape `walk s` with the alternative chord named, and the lower bound of the crossing beside a
  middle which follows its longer tube.
* `MeetStep`: beside such a middle the domain of the walk meets the box of the shield label.
* `LaneStep`: two lanes with one middle whose walls match near the end agree there.

`N11_4SdpRoot` is the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Ext IGBlueprint.Lib.N11_4Strokes

/-! ### Lanes and passes -/

/-- The domain between the curve `η` on the side `s` and the middle `x`, with a chart whose launch point is the end `a`; `t` is the side of
the chart on which `η` lies. -/
structure Lane (a : End) (s : Side) (η x : Curve) (t : Side) (φ : SphereMap) (V : Region) : Prop where
  side : departSide a t = s
  simple : η.Simple
  chord : halfChord η
  mid : Middle x
  apart : Disjoint η.trace x.openTrace
  chart : Extended φ half V
  inj : InjOn φ (closure half)
  sub : V ⊆ half
  comp : IsComp (half \ (η.trace ∪ x.trace)) V
  launch : φ (pt 0) = a.turn (pt 0)
  goal : φ pole = a.turn pole
  wall : (alongRay t).map φ = a.outward η
  bank_wall : bank φ t = η.openTrace
  bank_mid : bank φ t.opp = x.openTrace

/-- The curve on the side of the walk: the wall for the first walk, the first walk for the second. -/
def eta (i : Bool) (s : Side) (y : Curve) : Curve := if i then alongRay s else y

/-- The side of the chart on which the wall lies. -/
def chartSide (i : Bool) (s : Side) : Side := if i then s else s.opp

/-- The wall of the pass near its first end. -/
def wv (i : Bool) (e : End) (u : Wall) : ℝ := if i then e.wallValue u else max 0 (-e.wallValue u)

variable {A : Scheme}

/-- The walk beside `x` (and `y`) is a pass along the wall `w`, seen in the chart `φ` of the lane `V`; `μ` is its law. -/
structure Carry (Φ : Strand A) (n : ℕ) (B : ℝ) (μ : Measure Curve) (x y : Curve) (w : Wall) (φ : SphereMap) (V : Region) : Prop where
  lane : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (chartSide Φ.i Φ.s) φ V
  test : Φ.i = false → y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s
  valid : w.valid
  aem : AEMeasurable (fun c : Curve => c.map φ) (upLaw Φ.k (chartSide Φ.i Φ.s) w)
  law : μ = (upLaw Φ.k (chartSide Φ.i Φ.s) w).map fun c => c.map φ
  bdd : w.bounded n B
  start : w.bottom = wv Φ.i Φ.a Φ.u
  -- as far as the marks are clear, and the first walk is flat if the second is not, the wall is constant and without marks
  val : ∀ ρ : ℝ, Φ.p.clearEnds ρ → (Boxed Φ.i Φ.a Φ.u → (eta Φ.i Φ.s y).trace ∩ Φ.a.near ρ ⊆ closure Φ.s.physicalRay) →
    (∀ r : ℝ, 0 < r → φ (realPt ((chartSide Φ.i Φ.s).sign * r)) ∈ Φ.a.near ρ → w.val r = wv Φ.i Φ.a Φ.u) ∧
      ∀ j, φ (realPt ((chartSide Φ.i Φ.s).sign * w.pos j)) ∉ Φ.a.near ρ
  -- in the whole window without marks: along the wall the value of the wall, off the wall nothing
  read : ∀ ρ : ℝ, Φ.p.clearEnds ρ → ∀ r : ℝ, 0 < r → φ (realPt ((chartSide Φ.i Φ.s).sign * r)) ∈ Φ.a.near ρ →
    ((∀ᶠ u : ℝ in 𝓝 ((chartSide Φ.i Φ.s).sign * r), φ (realPt u) ∈ closure Φ.s.physicalRay) → w.val r = wv Φ.i Φ.a Φ.u) ∧
      (φ (realPt ((chartSide Φ.i Φ.s).sign * r)) ∉ closure Φ.s.physicalRay → w.val r = 0)

/-- **The walk is a pass in a lane.** `R` is a kernel for the law of the walk given the middle and the first walk, `G` the good pairs. -/
def CarryStep (i : Bool) : Prop := ∀ k : ℝ, ordinary k → ∀ p : Profile, p.valid → p.one = none → ∀ s : Side,
  ∃ (n : ℕ) (B : ℝ) (R : Kernel (Curve × Curve) Curve), IsMarkovKernel R ∧
    ∀ (A : Scheme) (L D : ℝ) (C : Copy A) (J₀ J₁ : Junction) (D₀ D₁ : ℝ), 0 < L → (∀ e, (A e).valid p e L) → 40 * L < D →
      p.clearEnds (D - 40 * L) → let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        ∃ G : Set (Curve × Curve), MeasurableSet G ∧ (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (x, y) ∈ G ∧ Φ.run x y = R (x, y)) ∧
          ∀ q ∈ G, q.1 ∈ Φ.mids false → ∃ w φ V, Carry Φ n B (R q) q.1 q.2 w φ V

/-! ### Two facts on one pass -/

/-- **A pass whose wall is positive at its start has the fronts of its first chord.** `O` holds the fronts; where the first chord may
stop, the chart is not in `O`. -/
def FrontStep : Prop := ∀ k : ℝ, ordinary k → ∀ (t : Side) (w : Wall), w.valid → 0 < w.bottom →
  ∀ ψ : SphereMap, ContinuousOn ψ (closure half) → MapsTo ψ (closure half) (closure half) → ∀ (F : BoxData) (N : ℕ) (H : ℝ), F.valid N H →
    ∀ O : Set Sph, (∀ c : Curve, c.trace ⊆ closure half → F.front c → c.trace ⊆ O) → ψ pole ∉ O → (∀ r : ℝ, 0 < r → w.val r ≤ 0 → ψ (realPt (t.sign * r)) ∉ O) →
      (((upLaw k t w).map fun c => c.map ψ).restrict F.startEvent).map F.box.toW = frontLaw F k ⟨passWord k t w, ψ⟩

/-- **A pass whose wall is not positive before the first visit of `Z` runs along the wall up to there.** -/
def LineStep : Prop := ∀ k : ℝ, ordinary k → ∀ (t : Side) (w : Wall), w.valid →
  ∀ ψ : SphereMap, ContinuousOn ψ (closure half) → InjOn ψ (closure half) → ∀ Z : Set Sph, IsClosed Z →
    (∃ r : ℝ, 0 ≤ r ∧ ψ (realPt (t.sign * r)) ∈ Z) →
    (∀ r : ℝ, 0 ≤ r → 0 < w.val r → ∃ r' : ℝ, 0 ≤ r' ∧ r' ≤ r ∧ ψ (realPt (t.sign * r')) ∈ Z) →
      ∀ᵐ c ∂upLaw k t w, (c.map ψ).through Z = ((alongRay t).map ψ).through Z

/-! ### The comparison at the box -/

/-- The middle beside the walk follows its longer tube. -/
def LongSide (J : Junction) (s : Side) (x : DepChord) : Prop :=
  J.midPiece.X.uses J.e true (zoomEnd J.e (x.D + J.midPiece.off) (x.c s.opp))

/-- **The comparison at the box of a walk**, with the alternative chord named. The crossing of its fronts has a lower bound beside a
middle which follows its longer tube. -/
def CompareStep : Prop := ∀ (J : Junction) (s : Side), 64 ≤ J.L → R11w.Rom.Site J (.walk s) → ∀ k : ℝ, ordinary k →
  ∀ r : Side → ℝ, (∀ s, -2 < r s) → ∀ (N₀ : ℕ) (B₀ : ℝ),
    ∃ (N : ℕ) (B δ H c : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧ 0 < c ∧ N11_4R.boxValid (J.box (.walk s)).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 1 → ℂ → Sph), Measurable alt ∧
        ∀ x : DepChord, x.OK J (.walk s) r N₀ B₀ →
          ∃ A : Comparison 1, departureW (J.box (.walk s)).F A r N B δ H ∧
            A.before.d = x.zoomed J (.walk s) ∧ A.alt.d = alt (x.key J) ∧
            A.alt.d.launch = (J.box (.walk s)).F.point ∧ A.alt.d.good ∧
            (∀ i, EqOn (A.before.place i) (place (x.key J) i) withRails) ∧
            (LongSide J s x → ENNReal.ofReal c • (J.box (.walk s)).F.base k ≤
              (frontLaw (J.box (.walk s)).F k A.alt.d).map (J.box (.walk s)).F.box.crossing)

/-! ### Geometry of the lanes -/

/-- **Beside a long middle the lane meets the box.** -/
def MeetStep : Prop := ∀ (J : Junction) (s : Side), 64 ≤ J.L → R11w.Rom.Site J (.walk s) →
  ∀ (D : ℝ) (η x : Curve) (t : Side) (φ : SphereMap) (V : Region), Lane J.e s η x t φ V →
    J.flankOK none s D (J.deep D) η → J.flankOK (some J.midPiece) s.opp D (J.deep D) x →
    J.midPiece.X.uses J.e true (zoomEnd J.e (D + J.midPiece.off) x) →
      ((dilation (Real.exp (-(J.e.sign * J.deep D))) '' V) ∩ (J.box (.walk s)).F.box.area).Nonempty

/-- The readings of the word `W` in the window `Z`: `b` where the chart runs along the wall `s`, `c` off the wall. -/
structure ReadsD (Z : Set Sph) (s : Side) (b c : Side → ℝ) (W : Word) (φ : SphereMap) : Prop where
  wall : ∀ t : Side, ∀ u ∈ t.ray, φ (realPt u) ∈ Z → (∀ᶠ v : ℝ in 𝓝 u, φ (realPt v) ∈ closure s.physicalRay) → W.cum t |u| = b t
  off : ∀ t : Side, ∀ u ∈ t.ray, φ (realPt u) ∈ Z → φ (realPt u) ∉ closure s.physicalRay → W.cum t |u| = c t

/-- **Lanes with one middle whose walls match near the end agree there**, whatever the words, if these have the same readings. -/
def LaneStep : Prop := ∀ (a : End) (s t : Side) (x η η' : Curve) (φ φ' : SphereMap) (V V' : Region), Lane a s η x t φ V →
  Lane a s η' x t φ' V' → ∀ ρ : ℝ, OrderedMatch (a.near ρ) η η' → ∀ (W W' : Word) (b c : Side → ℝ),
    ReadsD (a.near ρ) s b c W φ → ReadsD (a.near ρ) s b c W' φ' → (⟨W, φ⟩ : ChordData).agrees ⟨W', φ'⟩ (a.near ρ)

end IGBlueprint.Lib.N11_4Sdp

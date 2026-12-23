import IGBlueprint.Lib.N11_4Rdd2Mid
import IGBlueprint.Lib.N11_4RdlDefs
import IGBlueprint.Lib.N11_4RdmRoot
import IGBlueprint.Lib.S2_N11_4ProtectedArr
import IGBlueprint.Lib.N11_4GekTop
import IGBlueprint.Lib.N11_4ArvPcs
import IGBlueprint.Lib.N11_3FinVer

/-! # Node 11.4: `ArrPart`, the arrival of the redrawn chord, cut into parts

`N11_4RdrRoot` proves `ArrPartS AdmUsedK k p` (`N11_4RdlDefs`), hence `ArrPart AdmUsedK k p`, from the arrival comparison at `.redraw`, the room lemma and the parts below.

* `NearStep` (11.3 alone, no labels): two arrivals with the same alternative chord have close laws if the two chords agree on the
  PIECE of the band which is seen from the gate. `arrivalsW` asks for agreement in the whole band. Where the two shields touch this is too much:
  a part of the band between the shields may belong to the region of one chord and be cut off, far below, from the region of the other one.
* `MatchStep` (geometry): two chords of `ArrChord.OK` whose flanks and paths match to a great depth agree on that piece.
* `OkStep` (geometry): the domain after the departure and the middle arc is a chord of `ArrChord.OK` at the top box.
* `GoodStep` (measure): the points at which `OkStep` applies hold an ANALYTIC set of full measure, on which the law of the arrival is a Borel kernel.
* `CarryStep` (paths): records which match, with the same missing ends, give shields and paths which match, and the same key. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Geo

/-! ### Agreement on the piece of a band which is seen from a point -/

/-- The part of the region in `Z` which is joined to `q` inside `Z`. -/
def piece (a : ChordData) (Z : Region) (q : Sph) : Set Sph := connectedComponentIn (a.region ∩ Z) q

/-- The two chords agree on the piece: it is the same, and their accesses from it match (`ChordData.agrees` with `piece` for `region ∩ Z`). -/
structure AgreeAt (a b : ChordData) (Z : Region) (q : Sph) : Prop where
  same : piece a Z q = piece b Z q
  left : ∀ u ∈ closure half \ half, a.f u ∈ Z → (∀ᶠ z in 𝓝[half] u, a.f z ∈ piece a Z q) → a.matchesAt b u
  right : ∀ u ∈ closure half \ half, b.f u ∈ Z → (∀ᶠ z in 𝓝[half] u, b.f z ∈ piece b Z q) → b.matchesAt a u

/-- `Comparison.agrees` for the two chords in front, near each gate on its piece only. -/
def NearAt (A D : Comparison 2) (R : ℝ) : Prop :=
  ∀ i, AgreeAt A.before.d D.before.d (band (level (A.before.place i rCenter)) R) (A.before.place i rCenter)

/-- **Part 1** (11.3): arrivals with the same alternative chord and the same gates, which agree on the pieces at the gates, have close laws. -/
def NearStep : Prop :=
  ∀ (k δ B H : ℝ), ordinary k → 0 < δ → 0 < B → 0 < H → ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) → ∀ F : BoxData, F.valid N H →
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ A D : Comparison 2, arrivalW F A r N B δ H → arrivalW F D r N B δ H → A.alt.d = D.alt.d →
      (∀ i, EqOn (A.before.place i) (D.before.place i) withRails) → NearAt A D R →
      N11_3Fin.Near ε (F.outer.complete A.before.d k) (F.outer.complete D.before.d k)

/-! ### The redrawn chord at the top box -/

/-- The weights of the redrawn chord. -/
def wt (k : ℝ) (p : Profile) : Side → ℝ := fun s => s.select (p.redrawWeight k .left) (p.redrawWeight k .right)

/-- The bound of the word of the redrawn chord. -/
def wB (k : ℝ) (p : Profile) : ℝ := |p.redrawWeight k .left| + |p.redrawWeight k .right|

/-- The redrawn chord after the path `u` and the arc `m`, with the shields and the whole path so far. -/
def chd (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks) (u m : Curve) : ArrChord :=
  ya k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ u m

/-- The readings all along the flanks and the path (`ArrChord.OK` has them near the end only), and: no interval of the boundary lies on the
path and on a flank at once. -/
structure Whole (x : ArrChord) (r : Side → ℝ) : Prop where
  flank : ∀ s, ∀ u ∈ s.ray, x.d.f (realPt u) ∉ x.P.trace → x.d.w.cum s |u| = r s
  path : ∀ s, ∀ u ∈ s.ray, x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0
  thin : ∀ a b : ℝ, a < b → ∃ u ∈ Ioo a b, x.d.f (realPt u) ∉ x.P.trace ∨ x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace

/-- **Part 2** (geometry): flanks and paths which match to a great depth give chords which agree on the pieces at the gates. -/
def MatchStep : Prop :=
  ∀ J : Junction, J.OK → (∃ c, Uses (J.box .redraw).X J.e c) → ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ), 0 < B → 0 < δ → 0 < H →
    ∀ R : ℝ, 0 < R → ∃ R' : ℝ, 0 < R' ∧ ∀ x y : ArrChord, x.OK J .redraw r N₀ B₀ → y.OK J .redraw r N₀ B₀ → Whole x r → Whole y r →
      x.D = y.D → (∀ t, OrderedMatch (J.e.near (x.height J .redraw - R')) (x.c t) (y.c t)) →
      OrderedMatch (J.e.near (x.height J .redraw - R')) x.P y.P →
      ∀ A D : Comparison 2, arrivalW (J.box .redraw).F A r N B δ H → arrivalW (J.box .redraw).F D r N B δ H →
        A.before.d = x.zoomed J .redraw → D.before.d = y.zoomed J .redraw → A.alt.d = D.alt.d →
        (∀ i, EqOn (A.before.place i) (D.before.place i) withRails) → NearAt A D R

/-! ### Where the redrawn chord arrives -/

/-- The path `u` is a departure of the redrawn chord, `m` is an arc of the middle, and the first hit of `v` is a gate. -/
structure Placed {A : Scheme} (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks) (u m : Curve) : Prop where
  test : w ∈ C.wTest p L D
  dep : Rdm.Departed J₀ (redrawData k p (shields w)) D₀ u (sd k J₀ (redrawData k p (shields w)) D₀ u)
  arc : (mch k p J₀ D₀ D₁ w u).Arc J₀ J₁ .redraw m
  gate : IGBlueprint.Lib.N11_4ProtectedStroke.Gate k (zoomData J₁.e (h₁ J₁ D₁) (sd k J₀ (redrawData k p (shields w)) D₀ u)) (box₁ J₁).box.v (zoomEnd J₁.e (h₁ J₁ D₁) m)
  thin : ∀ a b : ℝ, a < b → ∃ v ∈ Ioo a b, (chd k p J₀ J₁ D₀ D₁ w u m).d.f (realPt v) ∉ (chd k p J₀ J₁ D₀ D₁ w u m).P.trace ∨
    (chd k p J₀ J₁ D₀ D₁ w u m).d.f (realPt v) ∉ ⋃ t, (flanks w t).trace

/-- What the arrival needs of a point. -/
structure Fine (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks) (u m : Curve) : Prop where
  ok : (chd k p J₀ J₁ D₀ D₁ w u m).OK J₁ .redraw (wt k p) 1 (wB k p)
  whole : Whole (chd k p J₀ J₁ D₀ D₁ w u m) (wt k p)
  slit : J₁.nearSlit (h₁ J₁ D₁) (chd k p J₀ J₁ D₀ D₁ w u m).P = J₁.nearSlit (h₁ J₁ D₁) m

/-- **Part 3** (geometry): the domain after the departure and the arc is an admissible chord at the top box. -/
def OkStep (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ∀ (w : Walks) (u m : Curve),
      Placed C p k L D J₀ J₁ D₀ D₁ w u m → Fine k p J₀ J₁ D₀ D₁ w u m

/-- **Part 4** (measure): almost every point is `Placed`, inside an analytic set, and there the law of the arrival is a Borel kernel.
The walks are those of `liveS` (the test and the record of a live walk), so that `ArrPartS` comes out, which gives `LivePart` too. -/
def GoodStep (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
      ∃ (κ : Kernel ((Rec × Curve) × Curve) Curve) (G : Set ((Rec × Curve) × Curve)), IsFiniteKernel κ ∧ Ana G ∧
        (∀ w ∈ N11_4Rdl.liveS C p k L D, ∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂midLaw k p J₀ J₁ D₀ D₁ w u, ((recEnds C p L D w, u), m) ∈ G) ∧
        ∀ w u m, ((recEnds C p L D w, u), m) ∈ G → w ∈ C.wTest p L D →
          Placed C p k L D J₀ J₁ D₀ D₁ w u m ∧ κ ((recEnds C p L D w, u), m) = arrLaw k p J₀ J₁ D₀ D₁ w u m

/-! ### Matching records -/

/-- The key of the arrival, read from the walks and the arc. -/
def keyOf (J₁ : Junction) (D₁ : ℝ) (w : Walks) (m : Curve) : Key :=
  (fun s => J₁.nearArc (J₁.deep D₁) (flanks w s), J₁.nearSlit (h₁ J₁ D₁) m)

/-- **Part 5** (paths): two points with the same missing ends and the same path `u` whose labels match to the depth `R + Rc`: the
shields and the whole paths match to the depth `R`, and the keys are equal. -/
def CarryStep (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ Dm Rc : ℝ, 0 < Rc ∧ ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ∀ R : ℝ, 0 ≤ R →
      p.clearEnds (D - 2*(R + Rc)) → ∀ (w w' : Walks) (u m m' : Curve),
      Placed C p k L D J₀ J₁ D₀ D₁ w u m → Placed C p k L D J₀ J₁ D₀ D₁ w' u m' → (recEnds C p L D w).2 = (recEnds C p L D w').2 →
      C.matchEnds p L D (R + Rc) ((recEnds C p L D w).1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m))
        ((recEnds C p L D w').1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m')) →
      (∀ t, OrderedMatch (J₁.e.near (h₁ J₁ D₁ - R)) (flanks w t) (flanks w' t)) ∧
      OrderedMatch (J₁.e.near (h₁ J₁ D₁ - R)) (chd k p J₀ J₁ D₀ D₁ w u m).P (chd k p J₀ J₁ D₀ D₁ w' u m').P ∧
      keyOf J₁ D₁ w m = keyOf J₁ D₁ w' m'

end IGBlueprint.Lib.N11_4Rdr

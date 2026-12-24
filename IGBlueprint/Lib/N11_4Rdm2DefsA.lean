import IGBlueprint.Lib.N11_4Rdm2Defs
import IGBlueprint.Lib.N11_4RgdDefs

/-! # Node 11.4: the middle of the redrawn chord, the two parts of the geometry (text change)

`mch` reads the domain after `u` through `gateBack`, an unspecified choice for each chord which is right for almost every path only
(`F114Ar4`), and through `betweenChart`, a choice up to a scale of the half plane. So no analytic set of states has the properties of
`States` (`N11_4Rdm2Defs`) at each of its points. Here the domain is a variable (`mcd` of `N11_4RgdDefs`):
* `OkPartA`: the states carry the data `X z` of a chord, a Borel function of the state; for each walk and almost every path it has the tip,
  the region and the law of the redrawn chord. Not `X z = sd ..`: a Borel `X` can only be `sd ..` in another scale.
* `TwinPartA`: for any two admissible domains.
`N11_4Rdm2Top` has the assembly. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl
open IGBlueprint.Lib.N11_4Rgd (mcd)

variable (k : ℝ) (p : Profile)

/-- The middle chord with the domain `d` after the path `u` is admissible, with the constants of `redrawPiecesC`. -/
def OkAtA (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks) (d : ChordData) (u : Curve) : Prop :=
  (mcd J₀ D₀ D₁ w u d).OK J₀ J₁ .redraw (rdW k p) (rdW k p) (fun s _ => rdW k p s) 1
    (|p.redrawWeight k .left| + |p.redrawWeight k .right|)

/-- The states: an analytic set `V` of records, missing ends and paths; the walks `W` read back from their record; the data `X z` of a
chord after the path, as a Borel function of the state, its arcs, and its law as a kernel. For each walk in `liveS` and almost every path
the chord `X z` has the tip, the region and the law of the redrawn chord `mch`. (`mch` itself is not a Borel function of the state: the
chart between two shields and the way back `gateBack` are chosen for each pair of shields, up to a scale and up to a null set.) -/
structure StatesA {A : Scheme} (C : Copy A) (L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (V : Set (Rec × Curve)) (W : Rec → Walks)
    (X : Rec × Curve → ChordData) : Prop where
  ana : Ana V
  back : ∀ z ∈ V, W z.1 ∈ C.wTest p L D ∧ recEnds C p L D (W z.1) = z.1
  ok : ∀ z ∈ V, OkAtA k p J₀ J₁ D₀ D₁ (W z.1) (X z) z.2
  full : ∀ w ∈ liveS C p k L D, W (recEnds C p L D w) = w ∧ ∀ᵐ u ∂frLaw k p J₀ D₀ w, (recEnds C p L D w, u) ∈ V ∧
    (X (recEnds C p L D w, u)).launch = (mch k p J₀ D₀ D₁ w u).d.launch ∧
    (X (recEnds C p L D w, u)).region = (mch k p J₀ D₀ D₁ w u).d.region ∧
    (X (recEnds C p L D w, u)).law k = (mch k p J₀ D₀ D₁ w u).d.law k
  word : ∃ v : Rec × Curve → Word, Measurable v ∧ ∀ z ∈ V, (X z).w = v z
  chart : ∃ f : (Rec × Curve) × Sph → Sph, Measurable f ∧ ∀ z ∈ V, EqOn (X z).f (fun q => f (z, q)) (closure half)
  arc : Ana {y : (Rec × Curve) × Curve | y.1 ∈ V ∧ (mcd J₀ D₀ D₁ (W y.1.1) y.1.2 (X y.1)).Arc J₀ J₁ .redraw y.2}
  law : ∃ K : Kernel (Rec × Curve) Curve, IsFiniteKernel K ∧ ∀ z ∈ V, (X z).law k = K z

/-- **P3. The states of the walks on `liveS`.** -/
def OkPartA (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ → ∃ Dm : ℝ,
    ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
      ∃ (V : Set (Rec × Curve)) (W : Rec → Walks) (X : Rec × Curve → ChordData), StatesA k p C L D J₀ J₁ D₀ D₁ V W X

/-- Two walks of the test with the same missing ends, two admissible chords (with any data `d`, `d'`) after the same path, and their
arcs, whose labels match to the depth `R`: the keys of the chords are the same, and up to the depth `a` below the heights of the junctions
the chords and the arcs agree. -/
def TwinsA {A : Scheme} (C : Copy A) (L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ a R : ℝ) : Prop :=
  ∀ w ∈ C.wTest p L D, ∀ w' ∈ C.wTest p L D, (recEnds C p L D w).2 = (recEnds C p L D w').2 →
    ∀ (d d' : ChordData) (u m m' : Curve), OkAtA k p J₀ J₁ D₀ D₁ w d u → OkAtA k p J₀ J₁ D₀ D₁ w' d' u →
    (mcd J₀ D₀ D₁ w u d).Arc J₀ J₁ .redraw m → (mcd J₀ D₀ D₁ w' u d').Arc J₀ J₁ .redraw m' →
    C.matchEnds p L D R ((recEnds C p L D w).1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m))
      ((recEnds C p L D w').1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m')) →
    (mcd J₀ D₀ D₁ w u d).key J₀ J₁ .redraw = (mcd J₀ D₀ D₁ w' u d').key J₀ J₁ .redraw ∧
    SameNear J₀ (D₀ - a) (mcd J₀ D₀ D₁ w u d) (mcd J₀ D₀ D₁ w' u d') m m' ∧
    SameNear J₁ (D₁ - a) (mcd J₀ D₀ D₁ w u d) (mcd J₀ D₀ D₁ w' u d') m m'

/-- **P4. Two admissible chords with the same missing ends and the same path whose labels match near the ends.** Deterministic. -/
def TwinPartA (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ → ∃ Dm : ℝ, ∀ a : ℝ, ∀ᶠ R : ℝ in atTop,
    ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → p.clearEnds (D - 2*R) → TwinsA k p C L D J₀ J₁ D₀ D₁ a R


end IGBlueprint.Lib.N11_4Rdm2

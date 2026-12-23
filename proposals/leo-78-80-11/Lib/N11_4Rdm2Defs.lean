import IGBlueprint.Lib.N11_4Rdm2Wish
import IGBlueprint.Lib.N11_4RdlDefs
import IGBlueprint.Lib.N11_4GekTop
import IGBlueprint.Lib.N11_1Wid

/-! # Node 11.4: the middle of the redrawn chord, the cut into parts

The middle comparison with a trimmed reference (`MiddleTrimAt .redraw`) gives for every state `z` (the record of the walks, their missing
ends, the path `u` up to the first box) a comparison `C z` of 11.1. The log density of 11.1 for `C z` is the log factor of `MidPartS`.

Two parts of 11.1 (no labels):
* `NearOrd`: two partitions which agree near their gates, and two records with the same arcs there IN THE SAME ORDER OF ACCESSES, give close
  laws in the gates. This is `Near` with order in place of means which match (`Bank`); each gate has its own window.
* `FacFull`: in a Borel family of comparisons the good records may be taken in an ANALYTIC set of the total space.

Two parts of the geometry of 11.4:
* `OkPart`: the states of the walks on `liveS` lie in an analytic set of states, each with an admissible chord which depends on the state
  in a Borel way and is almost surely the middle chord, up to the choice of the chart.
* `TwinPart`: two chords with the same missing ends and the same path, whose labels match near the ends, agree near the ends.

The words of the last two are REPLACED by `OkPartA`, `TwinPartA` (`N11_4Rdm2DefsA`). `N11_4Rdm2Top` proves `MidPartS` from the four parts and `MiddleTrimAt .redraw`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl
open IGBlueprint.Lib.N11_1FinAff (af)

/-! ### The two parts of 11.1 -/

/-- The window of the gate `i`. -/
def win {n : ℕ} (P : Partition n) (i : Fin n) (R : ℝ) : Region := band (level (P.place i rCenter)) R

/-- Two partitions and two records which cannot be told apart near the gates. -/
structure TwinAt {n : ℕ} (R : ℝ) (P P' : Partition n) (e e' : Curve) : Prop where
  place : ∀ i, EqOn (P.place i) (P'.place i) withRails
  agree : P.d.agrees P'.d (P.nearby R)
  order : ∀ i, InOrder P.d P'.d (win P i R)
  arc : ∀ i, OrderedMatch (win P i R) (P.physical e) (P'.physical e')

/-- `TwinAt` for the partitions with tall gates. -/
structure TwinTall [Wid.Tall] {n : ℕ} (R : ℝ) (P P' : Wid.Partition n) (e e' : Curve) : Prop where
  place : ∀ i, EqOn (P.place i) (P'.place i) Wid.withRails
  agree : P.d.agrees P'.d (P.nearby R)
  order : ∀ i, InOrder P.d P'.d (band (level (P.place i Wid.rCenter)) R)
  arc : ∀ i, OrderedMatch (band (level (P.place i Wid.rCenter)) R) (P.physical e) (P'.physical e')

/-- **P1. Matching records near the gates, with the same order of accesses, give close laws in the gates.** Deterministic. It is
`Wid.N11_1Rep.Near` with `TwinTall` for the places, `agrees` and `Bank`. -/
def NearOrd : Prop := ∀ [Wid.Tall] (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → 0 < B → ∀ ε : ℝ, 0 < ε →
  ∃ R : ℝ, 0 < R ∧ ∀ P P' : Wid.Partition n, P.valid N B δ → P'.valid N B δ → ∀ e e' : Curve, TwinTall R P P' e e' →
    ∀ K K' m m', Wid.N11_1Rep.Law k P e K m → Wid.N11_1Rep.Law k P' e' K' m' →
      1 - ε ≤ af (K.map (Wid.N11_1FinDefs.obs k P)) (K'.map (Wid.N11_1FinDefs.obs k P'))

/-- A family of comparisons which is Borel on `V`: the words, the charts, the common chart and the pictures of the gates. -/
structure Fam {Z : Type} [MeasurableSpace Z] {n : ℕ} (V : Set Z) (C : Z → Comparison n) : Prop where
  words : ∃ w : Bool → Z → Word, (∀ t, Measurable (w t)) ∧ ∀ z ∈ V, ∀ t, ((C z).A t).d.w = w t z
  charts : ∃ f : Bool → Z × Sph → Sph, (∀ t, Measurable (f t)) ∧
    ∀ z ∈ V, ∀ t, EqOn ((C z).A t).d.f (fun p => f t (z, p)) (closure half)
  common : ∃ φ : Z × Sph → Sph, Measurable φ ∧
    ∀ z ∈ V, ∀ t, EqOn (((C z).A t).d.f ∘ ((C z).A t).core) (fun p => φ (z, p)) (closure half)
  gates : ∃ pic : Fin n → Z × ℂ → Sph, (∀ i, Measurable (pic i)) ∧
    ∀ z ∈ V, ∀ t i, EqOn (((C z).A t).place i) (fun p => pic i (z, p)) withRails

/-- **P2. The good records of a Borel family.** For each `z` almost every record has laws of the field in the gates with the density `g`
(`Wid.N11_1Rep.exists_ratio`); for a Borel family these records may be taken in one analytic set. -/
def FacFull : Prop := ∀ [Wid.Tall] (k δ B : ℝ) (n N : ℕ), ordinary k → 0 < δ → 0 < B → Wid.Hh * min δ 1 = 1 →
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (V : Set Z) (C : Z → Comparison n), Ana V →
    (∀ z ∈ V, Comparison.validW (C z) N B δ) → Fam V C → ∀ g : Z × Curve → ℝ, Measurable g →
    (∀ z ∈ V, logDensity ((C z).law k true) ((C z).law k false) fun e => g (z, e)) →
    ∃ G : Set (Z × Curve), Ana G ∧
      (∀ y ∈ G, y.1 ∈ V ∧ ∃ K m, Wid.N11_1Rep.Fac k (N11_1Wid.tallC (C y.1) δ) y.2 (g y) K m) ∧
      ∀ z ∈ V, ∀ᵐ e ∂(C z).law k false, (z, e) ∈ G

/-! ### The two parts of the geometry -/

section
variable (k : ℝ) (p : Profile)

/-- The weights of the redrawn chord. -/
def rdW (s : Side) : ℝ := s.select (p.redrawWeight k .left) (p.redrawWeight k .right)

/-- The middle chord of the redrawn chord after the path `u` is admissible, with the constants of `redrawPiecesC`. -/
def OkAt (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks) (u : Curve) : Prop :=
  (mch k p J₀ D₀ D₁ w u).OK J₀ J₁ .redraw (rdW k p) (rdW k p) (fun s _ => rdW k p s) 1
    (|p.redrawWeight k .left| + |p.redrawWeight k .right|)

/-- The states: an analytic set `V` of records, missing ends and paths; the walks `W` read back from their record; the chord after the
path, as a Borel function of the state, its arcs, and its law as a kernel. REPLACED by `StatesA` in `N11_4Rdm2DefsA`: these words ask too
much, since `mch` is right for almost every path only. -/
structure States {A : Scheme} (C : Copy A) (L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (V : Set (Rec × Curve)) (W : Rec → Walks) :
    Prop where
  ana : Ana V
  back : ∀ z ∈ V, W z.1 ∈ C.wTest p L D ∧ recEnds C p L D (W z.1) = z.1
  ok : ∀ z ∈ V, OkAt k p J₀ J₁ D₀ D₁ (W z.1) z.2
  full : ∀ w ∈ liveS C p k L D, W (recEnds C p L D w) = w ∧ ∀ᵐ u ∂frLaw k p J₀ D₀ w, (recEnds C p L D w, u) ∈ V
  word : ∃ v : Rec × Curve → Word, Measurable v ∧ ∀ z ∈ V, (mch k p J₀ D₀ D₁ (W z.1) z.2).d.w = v z
  chart : ∃ f : (Rec × Curve) × Sph → Sph, Measurable f ∧
    ∀ z ∈ V, EqOn (mch k p J₀ D₀ D₁ (W z.1) z.2).d.f (fun q => f (z, q)) (closure half)
  arc : Ana {y : (Rec × Curve) × Curve | y.1 ∈ V ∧ (mch k p J₀ D₀ D₁ (W y.1.1) y.1.2).Arc J₀ J₁ .redraw y.2}
  law : ∃ K : Kernel (Rec × Curve) Curve, IsFiniteKernel K ∧ ∀ z ∈ V, (mch k p J₀ D₀ D₁ (W z.1) z.2).d.law k = K z

/-- **P3. The states of the walks on `liveS`.** REPLACED by `OkPartA` in `N11_4Rdm2DefsA`. -/
def OkPart (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ → ∃ Dm : ℝ,
    ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
      ∃ (V : Set (Rec × Curve)) (W : Rec → Walks), States k p C L D J₀ J₁ D₀ D₁ V W

/-- Two chords with their flanks and two arcs agree near the end of `J`, up to the height `h`. -/
structure SameNear (J : Junction) (h : ℝ) (x y : MidChord) (m m' : Curve) : Prop where
  agree : x.d.agrees y.d (J.e.near h)
  order : InOrder x.d y.d (J.e.near h)
  flank : ∀ s, OrderedMatch (J.e.near h) (x.c s) (y.c s)
  arc : OrderedMatch (J.e.near h) m m'

/-- Two walks of the test with the same missing ends, and arcs after the same path, whose labels match to the depth `R`: the keys of the
middle chords are the same, and up to the depth `a` below the heights of the junctions the chords and the arcs agree. -/
def Twins {A : Scheme} (C : Copy A) (L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ a R : ℝ) : Prop :=
  ∀ w ∈ C.wTest p L D, ∀ w' ∈ C.wTest p L D, (recEnds C p L D w).2 = (recEnds C p L D w').2 → ∀ u m m' : Curve,
    OkAt k p J₀ J₁ D₀ D₁ w u → OkAt k p J₀ J₁ D₀ D₁ w' u →
    (mch k p J₀ D₀ D₁ w u).Arc J₀ J₁ .redraw m → (mch k p J₀ D₀ D₁ w' u).Arc J₀ J₁ .redraw m' →
    C.matchEnds p L D R ((recEnds C p L D w).1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m))
      ((recEnds C p L D w').1, glue J₀ D₀ ((box₀ J₀).box.crossing u, m')) →
    (mch k p J₀ D₀ D₁ w u).key J₀ J₁ .redraw = (mch k p J₀ D₀ D₁ w' u).key J₀ J₁ .redraw ∧
    SameNear J₀ (D₀ - a) (mch k p J₀ D₀ D₁ w u) (mch k p J₀ D₀ D₁ w' u) m m' ∧
    SameNear J₁ (D₁ - a) (mch k p J₀ D₀ D₁ w u) (mch k p J₀ D₀ D₁ w' u) m m'

/-- **P4. Two chords with the same missing ends and the same path whose labels match near the ends.** Deterministic. REPLACED by
`TwinPartA` in `N11_4Rdm2DefsA`. -/
def TwinPart (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ → ∃ Dm : ℝ, ∀ a : ℝ, ∀ᶠ R : ℝ in atTop,
    ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → p.clearEnds (D - 2*R) → Twins k p C L D J₀ J₁ D₀ D₁ a R

end

end IGBlueprint.Lib.N11_4Rdm2

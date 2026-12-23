import IGBlueprint.Lib.N11_4SdeWord

/-!
# Node 11.4, the walk side: the two walks of a side, cut into parts

One text for both walks: `i = true` is the first walk (from the bottom to the top, beside the middle `x`), `i = false` the
second one (from the top to the bottom, given the first walk `y`). At an end a walk is in one of three states:
* boxed: it crosses the box of the shield label (first walk: wall value `> 0`; second walk: `< 0`);
* flat: it runs along the wall (first walk: `≤ 0`; second walk: `= 0`);
* twin: the second walk repeats the first (`> 0`).

A walk `c`, in the order in which it is drawn, is read in four pieces: the crossing `q` of the gates at its first end, the part `o`
before it, the arc `m` from there to the first point of the gate at the other end, and the rest `t`. At a flat end both gates are the
level of the shields. The environment is `(x, y)` (`y` is a dummy for the first walk); what is seen of it is
`v = ((record of x, record of y), (ends of x, ends of y))`, and `v.1` is the part without ends.

* `DepPart`: the law of `(q, o)` is `exp g · β ⊗ E`; `β` sees `v.1`, `E` sees `v` and `q`.
* `MidPart`: the law of `m` given `(q, o)` is `exp g · R`; `R` sees `v.1` and `q` only.
* `ArrPart`: the law of `t` given the rest is `exp g · E`; `E` sees `v`, `q` and `m`.
* `JoinPart`: the test of the walk and its record are read in the four pieces.

The first three say also that the log factors agree up to `ε` for records which match to the depth `R`; the first and the third say
that `E` has mass at least `1/M` when the middle passes the test with the longer tubes. `N11_4SdeRoot` proves `FirstSideFor Adm` and
`SecondSideFor Adm` from the parts. `Adm` is the condition on the labels: `AdmUsed`, or anything stronger for which there are labels
(the lower bounds need the clause `Kept` of `N11_4RomDef`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sde

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo

/-- The end at which the walk begins, and the end at which it stops. -/
def endA (i : Bool) : End := if i then .bottom else .top
def endB (i : Bool) : End := if i then .top else .bottom

/-- The state of a walk at an end. -/
def Boxed (i : Bool) (e : End) (u : Wall) : Prop := if i then 0 < e.wallValue u else e.wallValue u < 0
def Flat (i : Bool) (e : End) (u : Wall) : Prop := if i then e.wallValue u ≤ 0 else e.wallValue u = 0
def Twin (i : Bool) (e : End) (u : Wall) : Prop := i = false ∧ 0 < e.wallValue u

/-- What is seen of the environment: the records, and the missing ends. -/
abbrev View := (Curve × Curve) × (Ends × Ends)

/-- One walk of one side of one copy, with a junction and its base height at each end. -/
structure Strand (A : Scheme) where
  k : ℝ
  p : Profile
  L : ℝ
  i : Bool
  s : Side
  C : Copy A
  D : ℝ
  J₀ : Junction
  J₁ : Junction
  D₀ : ℝ
  D₁ : ℝ

namespace Strand

variable {A : Scheme} (Φ : Strand A)

def u : Wall := Φ.p.wall Φ.s
def a : End := endA Φ.i
def b : End := endB Φ.i

/-- The height of the shields at an end. -/
def h (e : End) : ℝ := Φ.C.shieldHeight Φ.L Φ.D e

/-- The two gates at an end: the cut of the record, and the second gate of the box. -/
def V (e : End) : Set Sph := Φ.C.wCut Φ.p Φ.L Φ.D Φ.s Φ.i e
def W (e : End) : Set Sph :=
  if e.activePart Φ.u Φ.i then dilation (Real.exp (e.sign * Φ.h e)) '' (Φ.C.edges e Φ.s).B.w
  else extendedLevel e (Φ.h e)

/-- The boxes of the shield label at the two ends, with their central arcs. -/
def F₀ : Piece := Φ.J₀.edgePiece Φ.s
def F₁ : Piece := Φ.J₁.edgePiece Φ.s

/-! ### The pieces of a walk -/

def path (c : Curve) : Curve := c.through (Φ.W Φ.a)
def cross (c : Curve) : Curve := ((Φ.path c).rev.through (Φ.V Φ.a)).rev
def out (c : Curve) : Curve := ((Φ.path c).rev.after ((Φ.path c).rev.through (Φ.V Φ.a))).rev
def arc (c : Curve) : Curve := (c.after (Φ.path c)).through (Φ.V Φ.b)
def tail (c : Curve) : Curve := (c.after (Φ.path c)).after (Φ.arc c)

/-- The crossing and the part before it; the arc; the rest. -/
def front (c : Curve) : Curve × Curve := (Φ.cross c, Φ.out c)
def pieces (c : Curve) : ((Curve × Curve) × Curve) × Curve := ((Φ.front c, Φ.arc c), Φ.tail c)

/-- The missing ends of the walk from its pieces, both stored pointing into the record. -/
def ends (t : Curve × Curve) : Ends := fun e => if e = Φ.a then t.1 else t.2.rev

/-- The record of a walk and its missing ends. -/
def read (c : Curve) : Curve × Ends :=
  if Φ.i then read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) c else read₂ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s false) c

/-! ### The environment and the law -/

/-- The law of the first walk `y`; a dummy if the walk is itself the first. -/
def pre (x : Curve) : Measure Curve := if Φ.i then Measure.dirac default else firstLaw Φ.C Φ.p Φ.k Φ.L Φ.D Φ.s x

/-- The law of the walk given `x` and `y`. -/
def run (x y : Curve) : Measure Curve :=
  if Φ.i then (Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst else (Φ.p.sideKernel Φ.k Φ.s x).condKernel y

/-- The test of the walk given `y`. -/
def test (y : Curve) : Set Curve :=
  if Φ.i then FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s else {c | (y, c) ∈ SideTest Φ.C Φ.p Φ.L Φ.D Φ.s}

/-- The first walk as it is seen. -/
def seen (y : Curve) : Curve × Ends := if Φ.i then default else read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y

def view (x y : Curve) : View :=
  ((Φ.C.middle Φ.L Φ.D false x, (Φ.seen y).1), (Φ.C.missing Φ.L Φ.D false x, (Φ.seen y).2))

/-- The middles which pass the test, with the broad or with the longer tubes. -/
def mids (extra : Bool) : Set Curve := Φ.C.mTest Φ.L Φ.D false extra

/-! ### The three events -/

/-- The walk has crossed the gates at its first end. -/
structure Dep (y c : Curve) : Prop where
  hit : (Φ.path c).finish ∈ Φ.W Φ.a
  boxed : Boxed Φ.i Φ.a Φ.u → Φ.F₀.F.front (zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c))
  flat : Flat Φ.i Φ.a Φ.u → (Φ.path c).trace ⊆ closure Φ.s.physicalRay
  twin : Twin Φ.i Φ.a Φ.u → Φ.path c = Φ.path (Φ.a.outward y)

/-- The walk has gone on to the gate at the other end, with central parts as the labels ask. -/
structure Mid (y c : Curve) : Prop where
  dep : Φ.Dep y c
  simple : (Φ.arc c).Simple
  hit : (Φ.arc c).finish ∈ Φ.V Φ.b
  boxed₀ : Boxed Φ.i Φ.a Φ.u →
    startIn Φ.F₀.K Φ.a (20 * Φ.L) (15 * Φ.L)
        ((zoomEnd Φ.a (Φ.h Φ.a) (Φ.cross c)).join (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c))) ∧
      Disjoint (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c)).trace
        (interior (Φ.F₀.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))
  free₀ : ¬Boxed Φ.i Φ.a Φ.u → ∃ d, d.Prefix (Φ.arc c) ∧
    Disjoint ((Φ.arc c).after d).trace (Φ.a.near (Φ.h Φ.a - 40 * Φ.L)) ∧
    (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
    (Twin Φ.i Φ.a Φ.u → d.Prefix ((Φ.a.outward y).after (Φ.path (Φ.a.outward y))))
  boxed₁ : Boxed Φ.i Φ.b Φ.u →
    let r := zoomEnd Φ.b (Φ.h Φ.b) (Φ.arc c).rev
    startIn Φ.F₁.K Φ.b (20 * Φ.L) (15 * Φ.L) r ∧ r.through Φ.F₁.F.box.w ∈ Φ.F₁.F.K ∧
      Disjoint (Φ.F₁.F.box.fromW r).trace (Φ.F₁.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})
  free₁ : ¬Boxed Φ.i Φ.b Φ.u → ∃ d, d.Prefix (Φ.arc c).rev ∧
    Disjoint ((Φ.arc c).rev.after d).trace (Φ.b.near (Φ.h Φ.b - 40 * Φ.L)) ∧
    (Flat Φ.i Φ.b Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
    (Twin Φ.i Φ.b Φ.u → d.Prefix ((Φ.b.outward y).after (N14_1.cutToRead Φ.b (Φ.V Φ.b) y)))

/-- The walk has gone on to the other end inside the tube of the label. -/
structure Arr (y c : Curve) : Prop where
  mid : Φ.Mid y c
  boxed : Boxed Φ.i Φ.b Φ.u → Φ.F₁.F.outer.follows (zoomEnd Φ.b (Φ.h Φ.b) (Φ.tail c))
  flat : Flat Φ.i Φ.b Φ.u → (Φ.tail c).trace ⊆ closure Φ.s.physicalRay
  twin : Twin Φ.i Φ.b Φ.u → (Φ.tail c).rev = N14_1.cutToRead Φ.b (Φ.V Φ.b) y

/-! ### The laws of the pieces -/

def law₀ (x y : Curve) : Measure (Curve × Curve) := ((Φ.run x y).restrict {c | Φ.Dep y c}).map Φ.front
def law₁ (x y : Curve) : Measure ((Curve × Curve) × Curve) :=
  ((Φ.run x y).restrict {c | Φ.Mid y c}).map fun c => (Φ.front c, Φ.arc c)
def law₂ (x y : Curve) : Measure (((Curve × Curve) × Curve) × Curve) :=
  ((Φ.run x y).restrict {c | Φ.Arr y c}).map Φ.pieces

/-- The records `r`, `r'` of the walk in the environments with records `w`, `w'` match to the depth `R` at both ends (the first
clause of the locality: the middle is one and the same). -/
def Match (R : ℝ) (w w' : Curve × Curve) (r r' : Curve) : Prop :=
  w.1 = w'.1 ∧ ∃ z t : Output, Φ.C.matchEnds Φ.p Φ.L Φ.D R z t ∧
    if Φ.i then w.2 = w'.2 ∧ r = (WalkSide Φ.s z.1).1 ∧ r' = (WalkSide Φ.s t.1).1
    else w.2 = (WalkSide Φ.s z.1).1 ∧ r = (WalkSide Φ.s z.1).2 ∧ w'.2 = (WalkSide Φ.s t.1).1 ∧ r' = (WalkSide Φ.s t.1).2

/-- A junction made of the labels of the scheme at the end `e`; its labels are used. -/
structure Based (p : Profile) (L : ℝ) (A : Scheme) (e : End) (J : Junction) : Prop where
  ok : J.OK
  at_ : J.e = e
  prof : J.p = p
  len : J.L = L
  lab : J.A = A e
  mid : ∃ c, Uses (J.A.mid J.i) J.e c
  edge : ∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c

/-- The labels and the heights of the copy at the end `e` are those of the junction over its base height. -/
structure Tied (C : Copy A) (L D : ℝ) (e : End) (J : Junction) (D' : ℝ) : Prop where
  low : D ≤ D'
  label : C.label false e = J.A.mid J.i
  edges : ∀ s, C.edges e s = J.A.edge J.h s
  height : C.height L D false e = D' + J.a * J.L
  deep : C.shieldHeight L D e = J.deep D'
  mid : (C.i e : ℕ) = J.i
  edge : (C.h e : ℕ) = J.h

/-- What the parts may use of a strand. -/
structure OK (Dm : ℝ) : Prop where
  deep : Dm ≤ Φ.D
  compat : Φ.C.compatible
  clear : Φ.p.clearEnds (Φ.D - 40 * Φ.L)
  ne : (Φ.mids false).Nonempty
  tied₀ : Tied Φ.C Φ.L Φ.D Φ.a Φ.J₀ Φ.D₀
  tied₁ : Tied Φ.C Φ.L Φ.D Φ.b Φ.J₁ Φ.D₁

end Strand

open Strand (Based)

/-! ### The departure -/

structure DepData where
  β : Kernel (Curve × Curve) Curve
  E : Kernel (View × Curve) Curve
  g : View × (Curve × Curve) → ℝ
  T : Set View
  finβ : IsFiniteKernel β
  finE : IsFiniteKernel E
  meas : Measurable g
  measT : MeasurableSet T

attribute [instance] DepData.finβ DepData.finE

/-- The reference law of the crossing and of the part before it. -/
def DepData.ref (Q : DepData) (v : View) : Measure (Curve × Curve) :=
  Q.β v.1 ⊗ₘ Q.E.comap (Prod.mk v) measurable_prodMk_left

variable {A : Scheme}

structure DepHolds (Q : DepData) (Φ : Strand A) (M : ℝ) : Prop where
  bdd : ∀ z, |Q.g z| ≤ M
  mass : ∀ z, Q.E z univ ≤ 1
  mem : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Φ.view x y ∈ Q.T
  law : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x,
    Φ.law₀ x y = weight (Q.ref (Φ.view x y)) fun u => Real.exp (Q.g (Φ.view x y, u))
  low : ∀ x ∈ Φ.mids true, ∀ᵐ y ∂Φ.pre x, ∀ᵐ q ∂Q.β (Φ.view x y).1, 1/M ≤ (Q.E (Φ.view x y, q)).real univ

/-- Environments with the same missing ends: the same references, and log factors within `ε`. -/
def DepNear (Q : DepData) (Φ : Strand A) (R ε : ℝ) : Prop :=
  ∀ v ∈ Q.T, ∀ v' ∈ Q.T, v.2 = v'.2 → (∃ r r', Φ.Match R v.1 v'.1 r r') →
    Q.β v.1 = Q.β v'.1 ∧ (∀ q, Q.E (v, q) = Q.E (v', q)) ∧ ∀ᵐ u ∂Q.ref v, |Q.g (v, u) - Q.g (v', u)| ≤ ε

/-- **The departure.** -/
def DepPart (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → DepData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → DepHolds (Q C D) Φ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → p.clearEnds (D - 2*R) → DepNear (Q C D) Φ R ε

/-! ### The middle -/

structure MidData where
  R : Kernel ((Curve × Curve) × Curve) Curve
  g : (View × (Curve × Curve)) × Curve → ℝ
  T : Set ((View × (Curve × Curve)) × Curve)
  fin : IsFiniteKernel R
  meas : Measurable g
  measT : MeasurableSet T

attribute [instance] MidData.fin

/-- The law of the arc: the density `exp g` to the reference, which sees the records and the crossing. -/
def MidData.ker (Q : MidData) (v : View) : Kernel (Curve × Curve) Curve :=
  (Q.R.comap (fun u : Curve × Curve => (v.1, u.1)) (by fun_prop)).withDensity
    fun u m => ENNReal.ofReal (Real.exp (Q.g ((v, u), m)))

structure MidHolds (Q : MidData) (Φ : Strand A) (M : ℝ) : Prop where
  bdd : ∀ z, |Q.g z| ≤ M
  law : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Φ.law₁ x y = Φ.law₀ x y ⊗ₘ Q.ker (Φ.view x y)
  full : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ z ∂Φ.law₁ x y, ((Φ.view x y, z.1), z.2) ∈ Q.T

/-- Two good points with the same missing ends and the same way up to the end of the crossing. -/
def MidNear (Q : MidData) (Φ : Strand A) (R ε : ℝ) : Prop :=
  ∀ (v v' : View) (u : Curve × Curve) (m m' : Curve), ((v, u), m) ∈ Q.T → ((v', u), m') ∈ Q.T → v.2 = v'.2 →
    Φ.Match R v.1 v'.1 (u.1.join m) (u.1.join m') → |Q.g ((v, u), m) - Q.g ((v', u), m')| ≤ ε

/-- **The middle.** -/
def MidPart (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → MidData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → MidHolds (Q C D) Φ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → p.clearEnds (D - 2*R) → MidNear (Q C D) Φ R ε

/-! ### The arrival -/

structure ArrData where
  E : Kernel (View × (Curve × Curve)) Curve
  g : ((View × (Curve × Curve)) × Curve) × Curve → ℝ
  T : Set ((View × (Curve × Curve)) × Curve)
  fin : IsFiniteKernel E
  meas : Measurable g
  measT : MeasurableSet T

attribute [instance] ArrData.fin

/-- The law of the rest: the density `exp g` to the reference, which sees the environment, the crossing and the arc. -/
def ArrData.ker (Q : ArrData) (v : View) : Kernel ((Curve × Curve) × Curve) Curve :=
  (Q.E.comap (fun z : (Curve × Curve) × Curve => (v, (z.1.1, z.2))) (by fun_prop)).withDensity
    fun z t => ENNReal.ofReal (Real.exp (Q.g (((v, z.1), z.2), t)))

structure ArrHolds (Q : ArrData) (Φ : Strand A) (M : ℝ) : Prop where
  bdd : ∀ z, |Q.g z| ≤ M
  mass : ∀ z, Q.E z univ ≤ 1
  law : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Φ.law₂ x y = Φ.law₁ x y ⊗ₘ Q.ker (Φ.view x y)
  full : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ z ∂Φ.law₁ x y, ((Φ.view x y, z.1), z.2) ∈ Q.T
  low : ∀ x ∈ Φ.mids true, ∀ᵐ y ∂Φ.pre x, ∀ᵐ z ∂Φ.law₁ x y, 1/M ≤ (Q.E (Φ.view x y, (z.1.1, z.2))).real univ

/-- As `MidNear`; the references agree. -/
def ArrNear (Q : ArrData) (Φ : Strand A) (R ε : ℝ) : Prop :=
  ∀ (v v' : View) (u : Curve × Curve) (m m' : Curve), ((v, u), m) ∈ Q.T → ((v', u), m') ∈ Q.T → v.2 = v'.2 →
    Φ.Match R v.1 v'.1 (u.1.join m) (u.1.join m') →
    Q.E (v, (u.1, m)) = Q.E (v', (u.1, m')) ∧
      ∀ᵐ t ∂Q.E (v, (u.1, m)), |Q.g (((v, u), m), t) - Q.g (((v', u), m'), t)| ≤ ε

/-- **The arrival.** -/
def ArrPart (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → ArrData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ArrHolds (Q C D) Φ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → p.clearEnds (D - 2*R) → ArrNear (Q C D) Φ R ε

/-! ### The join -/

/-- How a record is read back as crossing and arc, and which of them the test lets pass, given the records of the environment. -/
structure JoinData where
  ps : Curve → Curve × Curve
  Ch : Set ((Curve × Curve) × (Curve × Curve))
  meas : Measurable ps
  measCh : MeasurableSet Ch

structure JoinHolds (Q : JoinData) (Φ : Strand A) : Prop where
  inv : ∀ w q m, (w, (q, m)) ∈ Q.Ch → Q.ps (q.join m) = (q, m)
  meas : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, AEMeasurable Φ.pieces (Φ.run x y)
  test : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ c ∂Φ.run x y,
    (c ∈ Φ.test y ↔ Φ.Arr y c ∧ ((Φ.view x y).1, (Φ.cross c, Φ.arc c)) ∈ Q.Ch)
  read : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ c ∂Φ.run x y, c ∈ Φ.test y →
    Φ.read c = ((Φ.cross c).join (Φ.arc c), Φ.ends (Φ.out c, Φ.tail c))

/-- Records which match to the depth `R` begin with the same crossing. -/
def JoinNear (Q : JoinData) (Φ : Strand A) (R : ℝ) : Prop :=
  ∀ (w w' : Curve × Curve) (r r' : Curve), (w, Q.ps r) ∈ Q.Ch → (w', Q.ps r') ∈ Q.Ch → Φ.Match R w w' r r' →
    (Q.ps r).1 = (Q.ps r').1

/-- **The join.** -/
def JoinPart (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∃ (Dm R₀ : ℝ) (Q : Copy A → ℝ → JoinData), ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → JoinHolds (Q C D) Φ ∧ ∀ R : ℝ, R₀ ≤ R → JoinNear (Q C D) Φ R

end IGBlueprint.Lib.N11_4Sde

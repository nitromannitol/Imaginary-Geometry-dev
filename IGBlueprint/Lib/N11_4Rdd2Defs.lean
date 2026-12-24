import IGBlueprint.Lib.N11_4JnTie
import IGBlueprint.Lib.N11_4GeoTop
import IGBlueprint.Lib.N11_3RmuFree

/-! # Node 11.4: `RedrawFor AdmUsed`, the cut into parts

The redrawn chord between the shields of `w` is read in three pieces at the boxes of the two middles: the path `u` up to the
first `w` of the bottom box (law `fr`), the arc `m` from there to the first `v` of the top box (law `midLaw`), and the
arrival `c` (law `arrLaw`). `s = recEnds C p L D w` is the record of the walks with their missing ends.

* `DepPart`: the law of `u` is `exp g · base ⊗ E` with the outside `E` a function of the ends near the bottom.
* `MidPart`: the law of `m` is `exp g · R`, and `R` sees the RECORD of the walks and the crossing only, not the ends.
* `ArrPart`: the law of `c` is `exp g · E` with `E` a function of the ends and of the arc near the top.
* `JoinPart`: the test of the redrawn middle and its label, read in the three pieces.
* `RecPart`: the set of records of the walks of the test is measurable. `LivePart`: whether the redrawn chord charges the test
  is seen in the record alone.

Each of the first three says also: the log factors agree up to `ε` for records which match to the depth `R`. `N11_4Rdd2Top` proves
`RedrawFor AdmUsed` from the parts.

`Adm` is the condition on the labels. It is `AdmUsed`, or anything stronger for which there are labels. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Geo

/-- The walks as they are recorded: the record and the missing ends. -/
abbrev Rec := Walks × WalkEnds

/-! ### The two junctions of a copy -/

/-- Two junctions made of the labels of the scheme at the two ends. -/
structure Based (p : Profile) (L : ℝ) (A : Scheme) (J₀ J₁ : Junction) : Prop where
  ends : MidChord.Ends J₀ J₁
  bot : J₀.e = .bottom
  top : J₁.e = .top
  prof : J₀.p = p
  len : J₀.L = L
  lab₀ : J₀.A = A .bottom
  lab₁ : J₁.A = A .top
  used₀ : ∃ c, Uses (J₀.A.mid J₀.i) J₀.e c
  used₁ : ∃ c, Uses (J₁.A.mid J₁.i) J₁.e c

/-- The copy `C` at the height `D`, read in the junctions with its second middle as their first: the ties of `RedrawPiecesT`
with `out = true`. -/
structure Tied {A : Scheme} (p : Profile) (L : ℝ) (J₀ J₁ : Junction) (C : Copy A) (D D₀ D₁ : ℝ) : Prop where
  compat : C.compatible
  clear : p.clearEnds (D - 40*L)
  low₀ : D ≤ D₀
  low₁ : D ≤ D₁
  lab₀ : C.label true .bottom = J₀.A.mid J₀.i
  lab₁ : C.label true .top = J₁.A.mid J₁.i
  hgt₀ : C.height L D true .bottom = h₀ J₀ D₀
  hgt₁ : C.height L D true .top = h₁ J₁ D₁
  ne : (C.mTest L D true false).Nonempty
  mid₀ : (Crl.midIndex C true .bottom : ℕ) = J₀.i
  mid₁ : (Crl.midIndex C true .top : ℕ) = J₁.i
  edge₀ : (C.h .bottom : ℕ) = J₀.h
  edge₁ : (C.h .top : ℕ) = J₁.h
  deep₀ : C.shieldHeight L D .bottom = J₀.deep D₀
  deep₁ : C.shieldHeight L D .top = J₁.deep D₁

/-! ### The three laws -/

section
variable (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (w : Walks)

/-- The law of the path up to the first `w` of the bottom box, in the coordinates of that box. -/
def frLaw : Measure Curve := fr k J₀ (redrawData k p (shields w)) D₀

/-- The middle chord after the path `u`. -/
def mch (u : Curve) : MidChord := xm k J₀ (redrawData k p (shields w)) (flanks w) D₀ D₁ u

/-- A chord up to the first `v` of the top box. -/
def arm (c : Curve) : Curve :=
  zoomEnd J₁.e (-(h₁ J₁ D₁)) ((zoomEnd J₁.e (h₁ J₁ D₁) c).through (box₁ J₁).box.v)

/-- The law of the middle arc after the path `u`, on the event that there is one. -/
def midLaw (u : Curve) : Measure Curve :=
  (((mch k p J₀ D₀ D₁ w u).d.law k).restrict
    {c | ∃ m, (mch k p J₀ D₀ D₁ w u).Arc J₀ J₁ .redraw m ∧ m.Prefix c}).map (arm J₁ D₁)

/-- The law of the arrival after `u` and `m`, in the coordinates of the top box, through its outer tube. -/
def arrLaw (u m : Curve) : Measure Curve :=
  (box₁ J₁).outer.complete
    (zoomData J₁.e (h₁ J₁ D₁) (dA k J₀ J₁ (redrawData k p (shields w)) D₀ D₁ u m)) k

/-- The label of the middle: the crossing `q` of the bottom box and the arc `m`. -/
def glue (t : Curve × Curve) : Curve := (zoomEnd J₀.e (-(h₀ J₀ D₀)) t.1).join t.2

/-- The missing ends of the middle, both stored pointing into the record. -/
def outs (t : Curve × Curve) : Ends
  | .bottom => zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.toV t.1)
  | .top => (zoomEnd J₁.e (-(h₁ J₁ D₁)) t.2).rev

end

/-- `matchEnds` for the walks alone. -/
def matchWalks {A : Scheme} (C : Copy A) (p : Profile) (L D R : ℝ) (S T : Walks) : Prop :=
  ∀ e, let u := C.shieldHeight L D e - R
       S.agree (e.near u) T ∧ S.uninterrupted p e u ∧ T.uninterrupted p e u

/-- The walks of the test between whose shields the redrawn chord charges the test of the middle. For the others there is
nothing to say; that there are none is not known (`N11_4RdmRoot`: `needs_box`), and not needed. -/
def live {A : Scheme} (C : Copy A) (p : Profile) (k L D : ℝ) : Set Walks :=
  {w | w ∈ C.wTest p L D ∧ p.redraw k (shields w) (C.mTest L D true false) ≠ 0}

/-! ### The departure -/

/-- The outside of the bottom crossing given the walks and the crossing, and the log factor. -/
structure DepData where
  E : Kernel (Rec × Curve) OutsideAux
  g : Rec × BoxRecord → ℝ
  fin : IsFiniteKernel E
  meas : Measurable g

attribute [instance] DepData.fin

structure DepHolds {A : Scheme} (Q : DepData) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ : Junction) (D₀ M : ℝ) : Prop where
  finBase : IsFiniteMeasure ((box₀ J₀).base k)
  bdd : ∀ z, |Q.g z| ≤ M
  mass : ∀ z, Q.E z univ ≤ 1
  low : ∀ w ∈ live C p k L D, ∀ᵐ q ∂(box₀ J₀).base k, 1/M ≤ (Q.E (recEnds C p L D w, q)).real univ
  adm : ∀ w ∈ live C p k L D, ∀ᵐ x ∂(box₀ J₀).base k ⊗ₘ Q.E.comap (Prod.mk (recEnds C p L D w)) measurable_prodMk_left,
    (box₀ J₀).box.crossing (BoxData.frontOf x) = x.1 ∧ (box₀ J₀).box.toV (BoxData.frontOf x) = x.2.1.rev
  law : ∀ w ∈ live C p k L D, frLaw k p J₀ D₀ w =
    (weight ((box₀ J₀).base k ⊗ₘ Q.E.comap (Prod.mk (recEnds C p L D w)) measurable_prodMk_left)
      fun x => Real.exp (Q.g (recEnds C p L D w, x))).map BoxData.frontOf

/-- Walks with the same missing ends which match to the depth `R`: the same outside, and log factors within `ε`. -/
def DepNear {A : Scheme} (Q : DepData) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ : Junction) (R ε : ℝ) : Prop :=
  ∀ w ∈ live C p k L D, ∀ w' ∈ live C p k L D, (recEnds C p L D w).2 = (recEnds C p L D w').2 →
    matchWalks C p L D R (recEnds C p L D w).1 (recEnds C p L D w').1 →
    (∀ q, Q.E (recEnds C p L D w, q) = Q.E (recEnds C p L D w', q)) ∧
    ∀ᵐ x ∂(box₀ J₀).base k ⊗ₘ Q.E.comap (Prod.mk (recEnds C p L D w)) measurable_prodMk_left,
      |Q.g (recEnds C p L D w, x) - Q.g (recEnds C p L D w', x)| ≤ ε

/-- The departure of the redrawn chord. -/
def DepPart (Adm : Profile → ℝ → Scheme → Prop) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → DepData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → DepHolds (Q C D) C p k L D J₀ D₀ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        p.clearEnds (D - 2*R) → DepNear (Q C D) C p k L D J₀ R ε

/-! ### The middle -/

/-- The reference law of the arc given the RECORD of the walks and the crossing, the log factor given the whole walks, the
path so far and the arc, and the good set. -/
structure MidData where
  R : Kernel (Walks × Curve) Curve
  g : (Rec × Curve) × Curve → ℝ
  T : Set ((Rec × Curve) × Curve)
  fin : IsFiniteKernel R
  meas : Measurable g
  measT : MeasurableSet T

attribute [instance] MidData.fin

structure MidHolds {A : Scheme} (Q : MidData) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ M : ℝ) :
    Prop where
  bdd : ∀ z, |Q.g z| ≤ M
  law : ∀ w ∈ live C p k L D, ∀ᵐ u ∂frLaw k p J₀ D₀ w,
    midLaw k p J₀ J₁ D₀ D₁ w u = weight (Q.R ((recEnds C p L D w).1, (box₀ J₀).box.crossing u))
      fun m => Real.exp (Q.g ((recEnds C p L D w, u), m))
  full : ∀ w ∈ live C p k L D, ∀ᵐ u ∂frLaw k p J₀ D₀ w,
    ∀ᵐ m ∂Q.R ((recEnds C p L D w).1, (box₀ J₀).box.crossing u), ((recEnds C p L D w, u), m) ∈ Q.T

/-- Two good points with the same missing ends of the walks and the same path up to the first `w`, whose labels match to the
depth `R`. The walks and the arcs may differ in between. -/
def MidNear {A : Scheme} (Q : MidData) (C : Copy A) (p : Profile) (L D : ℝ) (J₀ : Junction) (D₀ R ε : ℝ) : Prop :=
  ∀ (S S' : Walks) (b : WalkEnds) (u m m' : Curve), (((S, b), u), m) ∈ Q.T → (((S', b), u), m') ∈ Q.T →
    C.matchEnds p L D R (S, glue J₀ D₀ ((box₀ J₀).box.crossing u, m)) (S', glue J₀ D₀ ((box₀ J₀).box.crossing u, m')) →
    |Q.g (((S, b), u), m) - Q.g (((S', b), u), m')| ≤ ε

/-- The middle of the redrawn chord. -/
def MidPart (Adm : Profile → ℝ → Scheme → Prop) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → MidData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → MidHolds (Q C D) C p k L D J₀ J₁ D₀ D₁ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        p.clearEnds (D - 2*R) → MidNear (Q C D) C p L D J₀ D₀ R ε

/-! ### The arrival -/

/-- The reference law of the arrival given the walks, the crossing and the arc; the log factor may see the path before the
crossing. -/
structure ArrData where
  E : Kernel (Rec × (Curve × Curve)) Curve
  g : ((Rec × Curve) × Curve) × Curve → ℝ
  T : Set ((Rec × Curve) × Curve)
  fin : IsFiniteKernel E
  meas : Measurable g
  measT : MeasurableSet T

attribute [instance] ArrData.fin

structure ArrHolds {A : Scheme} (Q : ArrData) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ M : ℝ) :
    Prop where
  bdd : ∀ z, |Q.g z| ≤ M
  mass : ∀ z, Q.E z univ ≤ 1
  law : ∀ w ∈ live C p k L D, ∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂midLaw k p J₀ J₁ D₀ D₁ w u,
    ((recEnds C p L D w, u), m) ∈ Q.T ∧
    1/M ≤ (Q.E (recEnds C p L D w, ((box₀ J₀).box.crossing u, m))).real univ ∧
    arrLaw k p J₀ J₁ D₀ D₁ w u m = weight (Q.E (recEnds C p L D w, ((box₀ J₀).box.crossing u, m)))
      fun c => Real.exp (Q.g (((recEnds C p L D w, u), m), c))

def ArrNear {A : Scheme} (Q : ArrData) (C : Copy A) (p : Profile) (L D : ℝ) (J₀ : Junction) (D₀ R ε : ℝ) : Prop :=
  ∀ (S S' : Walks) (b : WalkEnds) (u m m' : Curve), (((S, b), u), m) ∈ Q.T → (((S', b), u), m') ∈ Q.T →
    C.matchEnds p L D R (S, glue J₀ D₀ ((box₀ J₀).box.crossing u, m)) (S', glue J₀ D₀ ((box₀ J₀).box.crossing u, m')) →
    Q.E ((S, b), ((box₀ J₀).box.crossing u, m)) = Q.E ((S', b), ((box₀ J₀).box.crossing u, m')) ∧
    ∀ᵐ c ∂Q.E ((S, b), ((box₀ J₀).box.crossing u, m)),
      |Q.g ((((S, b), u), m), c) - Q.g ((((S', b), u), m'), c)| ≤ ε

/-- The arrival of the redrawn chord. -/
def ArrPart (Adm : Profile → ℝ → Scheme → Prop) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → ArrData), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ArrHolds (Q C D) C p k L D J₀ J₁ D₀ D₁ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        p.clearEnds (D - 2*R) → ArrNear (Q C D) C p L D J₀ D₀ R ε

/-! ### The join -/

/-- How a label is read back, and which labels the test lets pass (`ArcLabel.checkArc` is a test on the label). -/
structure JoinData where
  ps : Curve → Curve × Curve
  Ch : Set (Curve × Curve)
  Y : Set Curve
  meas : Measurable ps
  measCh : MeasurableSet Ch
  measY : MeasurableSet Y

/-- The law of the label and of the missing ends of the redrawn middle is that of the three pieces. -/
structure JoinHolds {A : Scheme} (Q : JoinData) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ : ℝ)
    (w : Walks) : Prop where
  read : ∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂midLaw k p J₀ J₁ D₀ D₁ w u,
    Q.ps (glue J₀ D₀ ((box₀ J₀).box.crossing u, m)) = ((box₀ J₀).box.crossing u, m) ∧
      glue J₀ D₀ ((box₀ J₀).box.crossing u, m) ∈ Q.Y
  meas : AEMeasurable (midEnds C L D) ((p.redraw k (shields w)).restrict (C.mTest L D true false))
  law : ∃ (md : Kernel Curve Curve) (ar : Kernel (Curve × Curve) Curve), IsFiniteKernel md ∧ IsFiniteKernel ar ∧
    (∀ᵐ u ∂frLaw k p J₀ D₀ w, md u = midLaw k p J₀ J₁ D₀ D₁ w u) ∧
    (∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂midLaw k p J₀ J₁ D₀ D₁ w u, ar (u, m) = arrLaw k p J₀ J₁ D₀ D₁ w u m) ∧
    ((p.redraw k (shields w)).restrict (C.mTest L D true false)).map (midEnds C L D) =
      (((frLaw k p J₀ D₀ w ⊗ₘ md).restrict {t | ((box₀ J₀).box.crossing t.1, t.2) ∈ Q.Ch}) ⊗ₘ ar).map
        fun t => (glue J₀ D₀ ((box₀ J₀).box.crossing t.1.1, t.1.2), outs J₀ J₁ D₀ D₁ (t.1.1, t.2))

/-- Labels which match to the depth `R` begin with the same crossing. -/
def JoinNear {A : Scheme} (Q : JoinData) (C : Copy A) (L D R : ℝ) : Prop :=
  ∀ y ∈ Q.Y, ∀ y' ∈ Q.Y, (∀ e : End, OrderedMatch (e.near (C.height L D true e - R)) y y') → (Q.ps y).1 = (Q.ps y').1

def JoinPart (Adm : Profile → ℝ → Scheme → Prop) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ (Dm R₀ : ℝ) (Q : Copy A → ℝ → JoinData), ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
      (∀ w ∈ live C p k L D, JoinHolds (Q C D) C p k L D J₀ J₁ D₀ D₁ w) ∧ ∀ R : ℝ, R₀ ≤ R → JoinNear (Q C D) C L D R

/-- The records of the walks of the test are a measurable set. -/
def RecPart (Adm : Profile → ℝ → Scheme → Prop) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∃ Dm : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, Dm ≤ D →
    p.clearEnds (D - 40*L) → MeasurableSet (recEnds C p L D '' C.wTest p L D)

/-- Whether the redrawn chord charges the test is seen in the record of the walks, without the missing ends. -/
def LivePart (Adm : Profile → ℝ → Scheme → Prop) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∃ Dm : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, Dm ≤ D →
    p.clearEnds (D - 40*L) → ∃ V : Set Walks, MeasurableSet V ∧
      ∀ w ∈ C.wTest p L D, (w ∈ live C p k L D ↔ (recEnds C p L D w).1 ∈ V)

end IGBlueprint.Lib.N11_4Rdd2

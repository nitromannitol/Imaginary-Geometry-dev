import IGBlueprint.Lib.N78_MufTxt
import IGBlueprint.Lib.N78_MvtTxt
import IGBlueprint.Lib.N78_1FinWrdB

/-!
# Node 78.1, `cx_mass`: the experiment before the landing test, and the four open steps

`cx_mass` says that the law of (data, held crossing) on success has a finite weight `1 / mass of landing`. The reason is the experiment BEFORE the landing test.

**The experiment.** Take a pair `x` and keep its held path `pr x j` and all its pieces outside one lens of the gap of the held path: the lens which holds both
seeds (on success they are in ONE lens, else an end of the lens of the moving seed, a point of the held path, would be on the outer edge). In the chart of this
lens draw ONE field `h` with the word of the moving path. Its boundary line `X`, its line `L` of angle 0 from the moving seed with the continuation `Cn`, and
its line `Lh` of angle `turn` from the held seed are drawn from `h`, whether `X` meets `L` or not. This is `∫ P(dx) ∫ field(dh)`, a law of mass 1.
`Witness`: `h` belongs to a successful trial `(x', γ)` with the same held path and the same pieces outside the lens.

* `WorldStep` (law): the success law is seen in this experiment.
* `StopStep` (local sets): the three lines and `X` up to a prefix stop are a local set with the values of `CutValuedOnce`.
* `ChordStep` (law): given this record, the rest of `X` up to the edge is a flow line, in every chart of the domain at the tip.
* `ReadStep` (geometry): on a witness the edge, the stop and the landing event are read from the record, and the law of the terminal chamber gives to the
  receiver at least the mass which the flow line of `ChordStep` gives to the landing event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-! ### The lens of the seeds -/

/-- The logarithm of the plane point `z` which lies in the gap of `a`. -/
def liftSeed (a : Passage) (z : ℂ) : ℂ := Classical.epsilon fun s => Complex.exp s = z ∧ ∃ l, gapLensProp a s l

/-- The gap lens of the held path `q` which holds the plane point `z`, and the point in its chart. -/
def lensAtSeed (q : Curve) (z : ℂ) : Lens := gapLens (heldLift q) (liftSeed (heldLift q) z)
def pointAtSeed (q : Curve) (z : ℂ) : ℂ := gapSeed (heldLift q) (liftSeed (heldLift q) z)

/-- `z` has a gap lens of `q`. -/
def Holds (q : Curve) (z : ℂ) : Prop := ∃ s, Complex.exp s = z ∧ ∃ l, gapLensProp (heldLift q) s l

/-- Both seeds are in the same gap lens of the held path. The moving seed is `e.seed (!j)`, the held one `e.seed j`. -/
def SameLens (e : Exp) (j : Bool) (q : Curve) : Prop :=
  Holds q (e.seed (!j)) ∧ Holds q (e.seed j) ∧ (lensAtSeed q (e.seed (!j))).dom = (lensAtSeed q (e.seed j)).dom

/-! ### The record of the three lines and of a stopped boundary line -/

/-- The three lines: the ray of `L`, the continuation, the ray of `Lh`. -/
abbrev Three := Ray × Curve × Ray

/-- The lines drawn from the field: `L` of angle 0 from `zm`, its continuation, `Lh` of the angle `turn p j σ` from `zh`. -/
def three (p : PairParameters) (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (h : HField) : Three :=
  (seedLine p.q (movingWord p j) zm 0 h, Cn h, seedLine p.q (movingWord p j) zh (turn p j σ) h)

/-- The three traces on the sphere, with their ends. -/
def threeTrace (zm zh : ℂ) (k : Three) : Set Sph :=
  (Ray.limitPath hWin zm k.1).trace ∪ k.2.1.trace ∪ (Ray.limitPath hWin zh k.2.2).trace

/-- A stop of the boundary line: `none` stops at once, `some S` at the prefix stop `S`. -/
abbrev Stop := Option PrefixStop

def Stop.good : Stop → Prop
  | none => True
  | some S => S.Valid ∧ StrongMarkov.c0 ∉ S.hits

/-- The line up to the stop (the whole line if it is not stopped). -/
def Stop.head : Stop → Curve → Curve
  | none, _ => Curve.const (pt 0)
  | some S, c => if c ∈ S.hits then S.cut c else c

/-- The line after the stop. -/
def Stop.rest : Stop → Curve → Curve
  | none, c => c
  | some S, c => S.tail c

/-- The line is stopped in the open half plane before it is on the closed set `E`, and it goes on. -/
def Stop.alive : Stop → Set Sph → Curve → Prop
  | none, E, _ => pt 0 ∉ E
  | some S, E, c => c ∈ S.live ∧ Disjoint (S.cut c).trace E ∧ (S.cut c).finish ∈ half

/-- The record: the three lines, and the boundary line up to the stop or to its first point on the three lines. -/
def record (p : PairParameters) (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (S : Stop) (h : HField) : Three × Curve :=
  (three p j σ zm zh Cn h, (S.head (graphPath p.q (movingWord p j) h)).through (threeTrace zm zh (three p j σ zm zh Cn h)))

/-- The set of a record. -/
def recSet (zm zh : ℂ) (r : Three × Curve) : Set ℂ := lineSet zm zh r.1 ∪ r.2.finiteTrace

/-- `CutValuedOnce` with a stop `S` in place of a fixed closed set: the record is a local set with harmonic part `g`, with the values on all sides. -/
def RecValued (p : PairParameters) (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (S : Stop) (g : Three × Curve → ℂ → ℝ) : Prop :=
  let w := movingWord p j
  let R := record p j σ zm zh Cn S
  LocalLines (w.field p.q) id R (recSet zm zh) g ∧
    ∀ᵐ h ∂w.field p.q, WallValues p.q w (recSet zm zh (R h)) (g (R h)) ∧
      SideValues p.q (recSet zm zh (R h)) (g (R h)) (Ray.limitPath hWin zm (R h).1.1) 0 ∧
      SideValues p.q (recSet zm zh (R h)) (g (R h)) (R h).1.2.1 0 ∧
      SideValues p.q (recSet zm zh (R h)) (g (R h)) (Ray.limitPath hWin zh (R h).1.2.2) (turn p j σ) ∧
      SideValues p.q (recSet zm zh (R h)) (g (R h)) (R h).2 0 ∧
      TiesOnce p.q (turn p j σ) (recSet zm zh (R h)) (g (R h)) (graphPath p.q w h) (R h).2 (Ray.limitPath hWin zm (R h).1.1)
        (R h).1.2.1 (Ray.limitPath hWin zh (R h).1.2.2) zm (R h).1.1 zh (R h).1.2.2

/-! ### The edge and the flow line of the rest -/

/-- A closed edge which depends on the three lines, readable with a curve. -/
def EdgeMeas (E : Three → Set Sph) : Prop :=
  (∀ k, IsClosed (E k)) ∧ MeasurableSet {z : Three × Sph | z.2 ∈ E z.1} ∧ Measurable fun z : Three × Curve => z.2.through (E z.1)

/-- The edge `E`: the three lines and a part of the wall. On each of the two walls it is closed outwards, and it holds what lies beyond the end of `Lh`. (A line
`Lh` which the path can cut off from infinity without meeting the edge would spoil the change of target.) -/
def EdgeOK (zm zh : ℂ) (k : Three) (E : Set Sph) : Prop :=
  threeTrace zm zh k ⊆ E ∧ E ∩ half ⊆ threeTrace zm zh k ∧
    (∀ t t' : ℝ, realPt t ∈ E → (0 < t ∧ t ≤ t' ∨ t' ≤ t ∧ t < 0) → realPt t' ∈ E)

/-- The seed line `L` goes on to infinity: it ends there, or it lands with gap zero and `Cn` leads from its end to infinity. -/
def GoesOn (zm : ℂ) (k : Three) : Prop :=
  (Ray.limitPath hWin zm k.1).finish = pole ∨
    ((∃ y, GapLands zm k.1 y) ∧ k.2.1.start = (Ray.limitPath hWin zm k.1).finish ∧ k.2.1.finish = pole)

/-- `F` is a chart of a component of the complement of `T` at the point `tip`, with its target on the edge `E`, and `v` is the word of the function `g` there. -/
def TipChart (q : ℝ) (T : Set ℂ) (E : Set Sph) (g : ℂ → ℝ) (tip : Sph) (F : SphereMap) (v : Word) : Prop :=
  v.ready ∧ F (pt 0) = tip ∧ F pole ∈ E ∧
    (∃ z₀ ∈ H \ T, Extended F half (pt '' connectedComponentIn (H \ T) z₀)) ∧
    ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∀ u ∈ H, v.mean q u = g (localCoord F u) - chi q * a u

/-- The flow line of `v` in the chart `F`, up to the edge. -/
def flowTo (q : ℝ) (E : Set Sph) (F : SphereMap) (v : Word) : Measure Curve := (inChart F (chordal q v)).map fun c => c.through E

/-! ### The witness -/

/-- `(x', γ)` is a successful trial of the set `G` which belongs to the pair `x` outside the lens of the seeds and to the field `h` in this lens. -/
def Witness (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (x : DirectedPair) (h : HField)
    (x' : DirectedPair) (γ : Ray × Ray) : Prop :=
  let a := heldLift (pr x j)
  let w := movingWord p j
  let lm := lensAtSeed (pr x j) (e.seed (!j))
  let lh := lensAtSeed (pr x j) (e.seed j)
  let X := graphPath p.q w h
  (x', γ) ∈ G ∧ Succeeds e δ u D x' γ ∧ pr x' j = pr x j ∧
    (∀ l : Lens, l.incident a (a.translate 1) → l.scaled → l.dom ≠ lm.dom →
      l.traversal (relativeLift a (pr x' (!j))).packedLine = l.traversal (relativeLift a (pr x (!j))).packedLine) ∧
    lm.traversal (relativeLift a (pr x' (!j))).packedLine = X ∧
    aux e x' γ (!j) = ((seedCurve p.q w (pointAtSeed (pr x j) (e.seed (!j))) 0 h).through X.trace).map (atInfinity lm.project) ∧
    aux e x' γ j = ((seedCurve p.q w (pointAtSeed (pr x j) (e.seed j)) (turn p j (e.side j)) h).through X.trace).map (atInfinity lh.project)

/-- The largest value of `φ` at the data and the held crossing of a witness, `0` if there is none. -/
def worth (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (φ : AnnularCut × Curve → ℝ≥0∞)
    (x : DirectedPair) (h : HField) : ℝ≥0∞ :=
  ⨆ (x' : DirectedPair) (γ : Ray × Ray) (_ : Witness p e δ u D j G x h x' γ), φ (wOf e δ u D j x' γ)

/-- `G` holds almost every pair with its two rays. -/
def Conull (p : PairParameters) (P : Measure DirectedPair) (e : Exp) (G : Set (DirectedPair × (Ray × Ray))) : Prop :=
  ∀ S : Source p P e, ∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G

/-! ### The open steps -/

/-- **Open** (law). The success law of (data, held crossing) is seen in the experiment with one field in the lens of the seeds. -/
def WorldStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (S : Source p P e) (D : ℝ), AEMeasurable (S.trial δ u D) S.μ →
    ∀ (j : Bool) (G : Set (DirectedPair × (Ray × Ray))), (∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) → ∀ φ : AnnularCut × Curve → ℝ≥0∞, Measurable φ →
      ∫⁻ w, φ w ∂(onSuccess (S.R δ u D)).map (cxW j) ≤
        ∫⁻ x, (if SameLens e j (pr x j) then ∫⁻ h, worth p e δ u D j G φ x h ∂(movingWord p j).field p.q else 0) ∂P

/-- **Open** (local sets). `LinesValuedOnce` with a prefix stop in place of the closed set; one continuation serves all stops. For `none` it is
`CutValuedOnce` at the closed set `{0}`. -/
def StopStep : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
  ∃ Cn : HField → Curve, Continued' p j σ zm zh Cn ∧ ∀ S : Stop, S.good → ∃ g, RecValued p j σ zm zh Cn S g

/-- **Open** (law). Given the record, the rest of the boundary line up to the edge is the flow line of the word of the harmonic part, in every chart at the
tip with target on the edge. -/
def ChordStep : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H → ∀ Cn : HField → Curve,
  Continued' p j σ zm zh Cn → ∀ S : Stop, S.good → ∀ g, RecValued p j σ zm zh Cn S g → ∀ E : Three → Set Sph, EdgeMeas E →
    let ν := (movingWord p j).field p.q
    let X := graphPath p.q (movingWord p j)
    let K := three p j σ zm zh Cn
    let R := record p j σ zm zh Cn S
    let A := {h | S.alive (E (K h)) (X h)}
    NullMeasurableSet A ν ∧ ∃ Λ : Kernel (Three × Curve) Curve, IsMarkovKernel Λ ∧
      Given (ν.restrict A) R (fun h => (S.rest (X h)).through (E (K h))) Λ ∧
      ∀ᵐ h ∂ν, h ∈ A → GoesOn zm (K h) → EdgeOK zm zh (K h) (E (K h)) → ∀ (F : SphereMap) (v : Word),
        TipChart p.q (recSet zm zh (R h)) (E (K h)) (g (R h)) (R h).2.finish F v → Λ (R h) = flowTo p.q (E (K h)) F v

/-- **Open** (geometry). For almost every pair: the level `κ` of the cut, the edge `E`, the stop `St k` (the tip of the stub, if the first path moves and its tip is
in the lens; else `none`) and the landing event `Ln k` are read from the record. On a witness the terminal chamber of the strip is the domain at the tip, its
terminal word is the word of the harmonic part, and the landing on the receiver is the event `Ln k`. -/
def ReadStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (D : ℝ) (j : Bool),
    ∃ G : Set (DirectedPair × (Ray × Ray)), Conull p P e G ∧ ∀ᵐ x ∂P, SameLens e j (pr x j) →
      let zm := pointAtSeed (pr x j) (e.seed (!j))
      let zh := pointAtSeed (pr x j) (e.seed j)
      let σ := e.side j
      let ν := (movingWord p j).field p.q
      let X := graphPath p.q (movingWord p j)
      ∀ Cn : HField → Curve, Continued' p j σ zm zh Cn →
        ∃ (κ : Three → ℕ) (E : Three → Set Sph) (St : ℕ → Stop), Measurable κ ∧ EdgeMeas E ∧ (∀ k, (St k).good) ∧
          ∀ g : ℕ → Three × Curve → ℂ → ℝ, (∀ k, RecValued p j σ zm zh Cn (St k) (g k)) →
            ∃ Ln : ℕ → Set ((Three × Curve) × Curve), (∀ k, MeasurableSet (Ln k)) ∧
              ∀ᵐ h ∂ν, ∀ x' γ, Witness p e δ u D j G x h x' γ → TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)) →
                let k := three p j σ zm zh Cn h
                let S := St (κ k)
                let r := record p j σ zm zh Cn S h
                S.alive (E k) (X h) ∧ GoesOn zm k ∧ EdgeOK zm zh k (E k) ∧ (r, (S.rest (X h)).through (E k)) ∈ Ln (κ k) ∧
                  ∃ (F : SphereMap) (v : Word), TipChart p.q (recSet zm zh r) (E k) (g (κ k) r) r.2.finish F v ∧
                    flowTo p.q (E k) F v (Prod.mk r ⁻¹' Ln (κ k)) ≤
                      (cxTerm p j (wOf e δ u D j x' γ)).2 (cxLands j (wOf e δ u D j x' γ))

end IGBlueprint.Lib.N78_Mxf

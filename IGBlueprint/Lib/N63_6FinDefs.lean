import IGBlueprint.S63EndData
import IGBlueprint.Lib.N62_7FinDefs

/-!
# Node 63.6: the statement, and the steps

`Statement F G` is the text of 63.6 with the mirrored field `F` and the graph `G` as parameters (as for 62.5 and 62.7 in `N62_7FinDefs`).
`Goal` is 63.6. The only input is 62.5, in the form `N62_7Fin.Open62_5`.

The steps (each stands alone):
* `StemStep` (almost sure): the two rays agree up to the exit from the window, for all charts at once;
* `MatchStep` (deterministic): two landed stems which agree give the same integer and common charts `SlitMatch` of the slits;
* `MarkStep`: one full Borel set of pairs of a chord and its field, any two members of which agree in any two charts in which
  the fields and the heights agree; marks inside the window are allowed;
* `InterStep`: the same for the chords to the far corner, whose old target lies outside the window;
* `StopStep` (deterministic): agreement of the chords in the slits gives agreement of the stopped copies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (viewed chord inSlit copy completed Open62_5 Slit)

/-! ### The statement -/

section Param

variable (F : HField → HField) (G : (ℝ × Word) × HField → Curve)

/-- `SharedEnd.field`. -/
def fieldOf (E : SharedEnd) (a : Arrival) :=
  let h := E.ori.select (F a.angleField) a.angleField
  coordField (hCap 2) (localCoord E.f) E.arg (chi a.k) h

/-- `SharedEnd.compatible`. -/
def compatible (E E' : SharedEnd) (O : Region) (a b : Arrival) :=
  E.valid ∧ E'.valid ∧ fieldOf F E a = fieldOf F E' b ∧
  IsOpen O ∧ closure O ∩ closure half ⊆ pt '' Metric.ball (0 : ℂ) 2 ∧
  (∃ z ∈ O ∩ half, E.place z = pt a.z ∧ E'.place z = pt b.z) ∧
  ∀ x ∈ Ioo (-2 : ℝ) 2,
    (value (E.place (realPt x))).re ∉ a.b.changes →
    (value (E'.place (realPt x))).re ∉ b.b.changes → E.germ a x = E'.germ b x

/-- The first clause of `SharedEnd.agrees`. -/
def raysAgree (E E' : SharedEnd) (O : Region) (a b : Arrival) :=
  ∀ i j,
    let X := Ray.geometry hWin a.z a.ray i
    let Y := Ray.geometry hWin b.z b.ray j
    ¬ X.trace ⊆ E.room O → ¬ Y.trace ⊆ E'.room O → E.stop O X = E'.stop O Y

/-- `SharedEnd.agrees`. -/
def agrees (E E' : SharedEnd) (O : Region) (a b : Arrival) :=
  raysAgree E E' O a b ∧
  (E.beforeEnd O a ↔ E'.beforeEnd O b) ∧
  (E.beforeEnd O a →
    E.integer a = E'.integer b ∧ a.turns = b.turns ∧
    ∀ j ≤ a.turns+1,
      E.stop O (((List.range j).map (copy F G a)).foldl Curve.join a.stem) =
      E'.stop O (((List.range j).map (copy F G b)).foldl Curve.join b.stem)) ∧
  (a.regularHit → b.regularHit → E.stop O (completed F G a) = E'.stop O (completed F G b))

/-- The text of 63.6. -/
def Statement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ)
    (w v : Word) (p q : ℂ) (θ φ : ℝ) (g h : Ω → HField)
    (_hK : narrow K) (_hw : w.returnRange K) (_hv : v.returnRange K)
    (_hp : p ∈ H) (_hq : q ∈ H) (_ht : θ ∈ Icc (π/2) (3*π/2))
    (_hf : φ ∈ Icc (π/2) (3*π/2)) (_hg : HasLawOn P g (w.field K))
    (_hh : HasLawOn P h (v.field K)),
    ∀ᵐ x ∂P, ∀ (E E' : SharedEnd) (O : Region),
      let a := outwardArrival K w p θ (g x)
      let b := outwardArrival K v q φ (h x)
      compatible F E E' O a b → agrees F G E E' O a b

end Param

/-- **63.6.** -/
def Goal : Prop := Statement N43_3Fin.flip N47_2Fin.jointGraph

/-- `compatible` for the mirrored field. -/
abbrev Comp := compatible N43_3Fin.flip
/-- The field seen from the chosen corner. -/
abbrev vw (a : Arrival) := viewed N43_3Fin.flip a a.chosen
/-- The chord, its place in the slit, and its physical copy. -/
abbrev chd := chord N43_3Fin.flip N47_2Fin.jointGraph
abbrev slt := inSlit N43_3Fin.flip N47_2Fin.jointGraph
abbrev cpy := copy N43_3Fin.flip N47_2Fin.jointGraph

/-! ### The stem -/

/-- Two curves have the same part before their exit from the window, and both leave it or none. -/
def AgreeStop (E E' : SharedEnd) (O : Region) (X Y : Curve) : Prop :=
  E.stop O X = E'.stop O Y ∧ (X.trace ⊆ E.room O ↔ Y.trace ⊆ E'.room O)

/-- **The two rays agree up to the exit from the window**, for all charts at once. -/
def StemStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ) (b b' : Steps) (z z' : ℂ) (θ θ' : ℝ) (g h : Ω → HField),
    flowing k → b.valid → b'.valid → z ∈ H → z' ∈ H → HasLawOn P g b.law → HasLawOn P h b'.law →
    ∀ᵐ x ∂P, ∀ (E E' : SharedEnd) (O : Region),
      let a : Arrival := ⟨k,θ,b,z,g x⟩
      let a' : Arrival := ⟨k,θ',b',z',h x⟩
      Comp E E' O a a' → raysAgree E E' O a a' ∧ (E.beforeEnd O a ↔ E'.beforeEnd O a') ∧
        (a.regularHit → a'.regularHit → AgreeStop E E' O a.stem a'.stem)

/-! ### Charts of the slits -/

/-- A real symmetric univalent chart of the unit disk which fixes `0`, with a logarithm of its derivative. -/
structure Sym (L θ : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ L (Metric.ball 0 1)
  inj : InjOn L (Metric.ball 0 1)
  zero : L 0 = 0
  maps : MapsTo L (halfDisk 1) QuantumZipper.H
  thol : DifferentiableOn ℂ θ (Metric.ball 0 1)
  texp : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (θ z) = deriv L z
  treal : ∀ n : ℕ, (iteratedDeriv n θ 0).im = 0

/-- The action of a chart on the sphere. -/
def lft (L : ℂ → ℂ) : SphereMap := fun z => pt (L (value z))

/-- The closed half-disk of radius `r`. -/
def hd (r : ℝ) : Set ℂ := {u | 0 ≤ u.im ∧ ‖u‖ ≤ r}

/-- What `MatchStep` gives: common charts of the two slits, seen from the chosen corners. -/
structure SlitMatch (E E' : SharedEnd) (O : Region) (a b : Arrival) (φ θ φ' θ' : ℂ → ℂ) (τ : ℂ → Sph) : Prop where
  sym : Sym φ θ
  sym' : Sym φ' θ'
  mem : ∀ u ∈ Metric.ball (0 : ℂ) 1, 0 ≤ u.im → τ u ∈ EndChart.base 2
  cont : ContinuousOn τ {u | u ∈ Metric.ball (0 : ℂ) 1 ∧ 0 ≤ u.im}
  glue : ∀ u ∈ Metric.ball (0 : ℂ) 1, 0 ≤ u.im → a.place a.chosen (pt (φ u)) = E.place (τ u)
  glue' : ∀ u ∈ Metric.ball (0 : ℂ) 1, 0 ≤ u.im → b.place b.chosen (pt (φ' u)) = E'.place (τ u)
  cover : ∃ r ∈ Ioo (0 : ℝ) 1, (∀ v ∈ closure half, a.place a.chosen v ∈ E.room O → ∃ u ∈ hd r, v = pt (φ u)) ∧
    ∀ v ∈ closure half, b.place b.chosen v ∈ E'.room O → ∃ u ∈ hd r, v = pt (φ' u)
  port : ∃ c ∈ Ioo (-1 : ℝ) 0, φ c = (-a.width : ℝ) ∧ φ' c = (-b.width : ℝ)
  field : coordField (hCap 1) φ (fun u => (θ u).im) (chi a.k) (vw a) =
    coordField (hCap 1) φ' (fun u => (θ' u).im) (chi b.k) (vw b)
  height : ∀ u ∈ Ioo (-1 : ℝ) 1, (φ u).re ∉ (a.viewedData a.chosen).changes → (φ' u).re ∉ (b.viewedData b.chosen).changes →
    (a.viewedData a.chosen).value (φ u).re = (b.viewedData b.chosen).value (φ' u).re

/-- **Two landed stems which agree give the same integer and common charts of the slits.** The seam of a landed ray is unique almost
surely (`N62_5Fin.seamStep`); this is used for the first arrival. -/
def MatchStep : Prop :=
  ∀ (E E' : SharedEnd) (O : Region) (a b : Arrival), flowing a.k → b.k = a.k → a.b.valid → b.b.valid → Comp E E' O a b →
    a.jumpLaw → b.jumpLaw → Slit a.stem a.z a.x a.port a.seam → Slit b.stem b.z b.x b.port b.seam →
    (∀ p, a.atSeam p → p = a.seam) →
    E.beforeEnd O a → E'.beforeEnd O b → E.stop O a.stem = E'.stop O b.stem →
      E.integer a = E'.integer b ∧ ∃ φ θ φ' θ' τ, SlitMatch E E' O a b φ θ φ' θ' τ

/-! ### The chords -/

/-- As long as `c` stays in the image of the half-disk of radius `r`, the curve `c'` runs along the same curve in the charts. -/
def Follow (L L' : ℂ → ℂ) (c c' : Curve) (r : ℝ) : Prop :=
  ∀ t ∈ unitInterval, c.run '' Icc 0 t ⊆ (fun u => pt (L u)) '' hd r →
    ∃ d : Curve, d.trace ⊆ pt '' hd r ∧ ContinuousOn d.run unitInterval ∧ d.map (lft L) = c.part 0 t ∧
      ∃ t' ∈ unitInterval, d.map (lft L') = c'.part 0 t'

/-- **One full set of samples for all charts, with marks inside the window.** -/
def MarkStep : Prop :=
  ∀ k : ℝ, flowing k → ∃ U : Set (Word × (Curve × HField)), MeasurableSet U ∧
    (∀ w, w.ready → ∀ᵐ x ∂paired k w, (w,x) ∈ U) ∧
    ∀ p ∈ U, ∀ q ∈ U, ∀ L θ L' θ' : ℂ → ℂ, Sym L θ → Sym L' θ' →
      coordField (hCap 1) L (fun u => (θ u).im) (chi k) p.2.2 = coordField (hCap 1) L' (fun u => (θ' u).im) (chi k) q.2.2 →
      (∀ u ∈ Ioo (-1 : ℝ) 1, (L u).re ∉ p.1.marks → (L' u).re ∉ q.1.marks →
        p.1.heights k (L u).re = q.1.heights k (L' u).re) →
      ∀ r ∈ Ioo (0 : ℝ) 1, Follow L L' p.2.1 q.2.1 r

/-- **The chords to the far corner.** `r` and `r'` are the two widths, `f` and `f'` the fields before the change of target. -/
def InterStep : Prop :=
  ∀ k : ℝ, flowing k → ∃ U : Set ((Word × ℝ) × (Curve × HField)), MeasurableSet U ∧
    (∀ w, w.legal → ∀ r > 0, ∀ᵐ x ∂paired k w, ((w,r),x) ∈ U) ∧
    ∀ p ∈ U, ∀ q ∈ U, ∀ (f f' : HField) (φ θ φ' θ' : ℂ → ℂ), Sym φ θ → Sym φ' θ' →
      0 < p.1.2 → 0 < q.1.2 → p.2.2 = targetField k (-p.1.2) f → q.2.2 = targetField k (-q.1.2) f' →
      (∃ c ∈ Ioo (-1 : ℝ) 0, φ c = (-p.1.2 : ℝ) ∧ φ' c = (-q.1.2 : ℝ)) →
      coordField (hCap 1) φ (fun u => (θ u).im) (chi k) f = coordField (hCap 1) φ' (fun u => (θ' u).im) (chi k) f' →
      (∀ u ∈ Ioo (-1 : ℝ) 1, let x := (φ u).re; let y := (φ' u).re; let r := p.1.2; let s := q.1.2
        x ≠ -r → y ≠ -s → r*x/(x+r) ∉ p.1.1.marks → s*y/(y+s) ∉ q.1.1.marks →
          p.1.1.heights k (r*x/(x+r)) = q.1.1.heights k (s*y/(y+s))) →
      ∀ ρ ∈ Ioo (0 : ℝ) 1, Follow φ φ' (p.2.1.map (targetMap (-p.1.2))) (q.2.1.map (targetMap (-q.1.2))) ρ

/-- What is used about a chord in its own half-plane. -/
structure Plain (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt 0
  finish : c.finish = pole
  sub : c.trace ⊆ closure half

/-- **Agreement in the slits gives agreement of the stopped copies.** -/
def StopStep : Prop :=
  ∀ (E E' : SharedEnd) (O : Region) (a b : Arrival) (φ θ φ' θ' : ℂ → ℂ) (τ : ℂ → Sph) (j : ℕ), Comp E E' O a b →
    Slit a.stem a.z a.x a.port a.seam → Slit b.stem b.z b.x b.port b.seam → SlitMatch E E' O a b φ θ φ' θ' τ →
    a.turns = b.turns → Plain (chd a j) → Plain (chd b j) →
    (∀ r ∈ Ioo (0 : ℝ) 1, Follow φ φ' (slt a j) (slt b j) r ∧ Follow φ' φ (slt b j) (slt a j) r) →
      AgreeStop E E' O (cpy a j) (cpy b j)

end IGBlueprint.Lib.N63_6Fin

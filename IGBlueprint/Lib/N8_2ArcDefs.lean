import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_2NearCover
import IGBlueprint.Lib.N8_2Mirror
import IGBlueprint.Lib.N8_2Cap
import IGBlueprint.Lib.N8_2Totals
import IGBlueprint.Lib.N8_2FarInv
import IGBlueprint.Lib.N62_4RestartRead
import InteractingSLE.Spec.Supplement.Aux4EntranceRestart
import InteractingSLE.Spec.Supplement.Aux4Entrance

/-! Definitions shared by the remaining modules of node 8.2 (arcs of a pass, closeness of charts,
the down side with a near mark and the states of the up side). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode CursorGeom)
open IGBlueprint.Lib.N8_2PassPrem (codedArc PassCont)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N8_2Prox (Near)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

/-! ## Definitions -/

/-- Law of the finished arc of one pass with wall data `u`. -/
def passLaw (k : ℝ) (s : Side) (u : Wall) : Measure Curve :=
  ((passWord k s u).field k).map (codedArc k s (passWord k s u) (u.steps.length + 1))

/-- The remaining wall read from the up arc. -/
def remOf (u : Wall) (c : Curve) : Wall := remCode .left u fun _ => (c, default, true, id)

/-- What the down pass reads from the up arc: its chart (after `exchange`) and the remaining wall. -/
def obs (u : Wall) (c : Curve) : C(K,Sph) × Wall :=
  (compCode (N7_3Pocket.wallChartAt Side.left.opp Side.left.opp.sign c, N8_2From73.exCode), remOf u c)

def downKer (k : ℝ) (y : C(K,Sph) × Wall) : Measure Curve :=
  (passLaw k .right y.2.flip).map (mapCurve y.1)

/-- `v'` is `v` with slightly moved steps and one more step `(c, -v.top)` with `c > 1/ρ`. -/
def WallClose (ρ : ℝ) (v' v : Wall) : Prop :=
  v'.valid ∧ v.valid ∧ v.top < 0 ∧ (∀ x ∈ v.steps, x.2 ≠ 0) ∧
  v'.steps.length = v.steps.length + 1 ∧ v'.bottom = v.bottom ∧
  (∀ j < v.steps.length, (v'.steps.getD j (0,0)).2 = (v.steps.getD j (0,0)).2 ∧
    |(v'.steps.getD j (0,0)).1 - (v.steps.getD j (0,0)).1| < ρ) ∧
  (v'.steps.getD v.steps.length (0,0)).2 = -v.top ∧ ρ⁻¹ < (v'.steps.getD v.steps.length (0,0)).1

def Close (ρ : ℝ) (y' y : C(K,Sph) × Wall) : Prop :=
  (∀ z : K, sdist (y'.1 z) (y.1 z) < ρ) ∧ WallClose ρ y'.2 y.2

def ArcMatch (k : ℝ) : Prop :=
  ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 → (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) →
    Tendsto c atTop atTop → ∀ ρ ε : ℝ, 0 < ρ → 0 < ε → ∀ᶠ n in atTop,
      ∃ J : Measure (Curve × Curve), IsProbabilityMeasure J ∧
        TVLe (passLaw k .left (w.changeTop (c n))) (J.map Prod.fst) (ENNReal.ofReal ε) ∧
        J.map Prod.snd = passLaw k .left w ∧
        J {l | ¬ Close ρ (obs (w.changeTop (c n)) l.1) (obs w l.2)} ≤ ENNReal.ofReal ε

def ArcDown (k : ℝ) : Prop :=
  ∀ w : Wall, w.valid → w.top < 0 → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
    ∃ A : Set (C(K,Sph) × Wall), MeasurableSet A ∧
      ((passLaw k .left w).map (obs w)) Aᶜ ≤ ENNReal.ofReal ε ∧
      ∀ y' y, Close ρ y' y → y ∈ A → Near ε (ENNReal.ofReal ε) (downKer k y') (downKer k y)

/-! ### Down side -/

/-- The down wall with one extra step close to the launch. -/
def nearWall (v : Wall) (e : ℝ) : Wall := ⟨0, (e, v.bottom) :: v.steps⟩

/-- The word at the end of its first connector `[0,e]`. -/
def nearRoot (k : ℝ) (v : Wall) (e : ℝ) : Word :=
  ⟨[(-e, avoid k)], (0, -2 + v.bottom) :: v.steps.map fun x => (x.1 - e, x.2)⟩

/-- `w` is `w'` with at most one more mark of weight zero at the head of each side; on the side
`s` of the pass it sits at `0`. -/
def DropZero (s : Side) (w w' : Word) : Prop :=
  (w.atSide s = w'.atSide s ∨ w.atSide s = (0,0) :: w'.atSide s) ∧
  (w.atSide s.opp = w'.atSide s.opp ∨ ∃ x, w.atSide s.opp = (x,0) :: w'.atSide s.opp)

abbrev St (nL nR : ℕ) := ℝ × ((Fin nL → ℝ) × (Fin nR → ℝ))

def mkWord {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) :
    Word := ⟨List.ofFn fun i => (xL i, ρL i), List.ofFn fun j => (xR j, ρR j)⟩

/-- The word seen from the tip: positions relative to the driver. -/
def stateWord {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (x : St nL nR) : Word :=
  mkWord ρL ρR x.2.1 x.2.2

section Cut
open InteractingSLE.Supp12.DS3Reach
variable {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) (r : ℝ)

/-- The gap of the two seeds reaches `r` before the stage dies. -/
def cutOK : Set Stage := {a | tauR hnL hnR r (fun a : Stage => a.life)
  (fun (i : Fin nL) t (a : Stage) => a.V .left i t) (fun (j : Fin nR) t (a : Stage) => a.V .right j t) a < a.life}

def cutTime (a : Stage) : ℝ≥0 := TR hnL hnR r (fun a : Stage => a.life)
  (fun (i : Fin nL) t (a : Stage) => a.V .left i t) (fun (j : Fin nR) t (a : Stage) => a.V .right j t) a

def cutState (a : Stage) : St nL nR := restartState hnL hnR r (fun a : Stage => a.life)
  (fun t (a : Stage) => a.W t)
  (fun (i : Fin nL) t (a : Stage) => a.V .left i t) (fun (j : Fin nR) t (a : Stage) => a.V .right j t) a

def cutLaw (k : ℝ) (w : Word) : Measure (St nL nR) := (stageLaw k w).map (cutState hnL hnR r)
end Cut

/-- All marks strictly separated from each other and from the tip. -/
def Good (nL nR : ℕ) : Set (St nL nR) :=
  {x | (∀ i, x.2.1 i < 0) ∧ (∀ j, 0 < x.2.2 j) ∧ StrictAnti x.2.1 ∧ StrictMono x.2.2}

/-- Law of the arc of a pass started at the state `x`. -/
def passKernel (k : ℝ) (s : Side) {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (N : ℕ)
    (x : St nL nR) : Measure Curve :=
  ((stateWord ρL ρR x).field k).map (codedArc k s (stateWord ρL ρR x) N)

/-! ### Up side -/

def startState (k : ℝ) (u : Wall) (h : HField) : CodedCursor × HField :=
  ((idCode, passWord k .left u, false, Curve.const (pt 0)), h)

/-- No mark is left on the left ray and the word is stuck: the next step is the last connector. -/
def lastConn (z : CodedCursor) : Prop :=
  z.2.2.1 = false ∧ ¬ z.2.1.ready ∧ z.2.1.sites .left ∩ Side.left.ray = ∅

def dropCur (z : CodedCursor) : CodedCursor := (z.1, N8_2FarInv.dropFar z.2.1, z.2.2)

/-- Position of the last left mark. -/
def farOf (z : CodedCursor) : ℝ := (z.2.1.left.getLast?.getD (0,0)).1

open Classical in
def holdStep (k : ℝ) (p : CodedCursor × HField) : CodedCursor × HField :=
  if lastConn p.1 then p else stepCode k .left p

open Classical in
def holdFar (k : ℝ) (p : CodedCursor × HField) : CodedCursor × HField :=
  if lastConn (dropCur p.1) then p else stepCode k .left p

/-- State of the original pass after `m` steps. -/
def origState (k : ℝ) (w : Wall) (m : ℕ) (h : HField) : CodedCursor :=
  ((holdStep k)^[m] (startState k w h)).1

/-- State of the changed pass after `m` steps. -/
def farState (k : ℝ) (w : Wall) (c : ℝ) (m : ℕ) (h : HField) : CodedCursor :=
  ((holdFar k)^[m] (startState k (w.changeTop c) h)).1

/-- The far mark is still the image of the far wall point. -/
def FarInv (c : ℝ) (z : CodedCursor) : Prop :=
  N42_1ChartRead.eval z.1 (realPt (farOf z)) = realPt (-c)

/-- A coded state that satisfies the geometric invariant of 7.3. -/
def CodeGeom (k : ℝ) (w : Wall) (z : CodedCursor) : Prop :=
  ∃ (h0 : HField) (c : Cursor), CursorGeom k .left w h0 c ∧ c.done = false ∧ c.w = z.2.1 ∧
    c.past = z.2.2.2 ∧ ∀ x : K, c.chart x = z.1 x

/-- A last connector to a far point `ξ` followed by a simple curve to infinity outside `B(0,R)`. -/
def FarCurve (R ξ : ℝ) (q : Curve) : Prop :=
  ξ < -R ∧ ∃ p : Curve, q = (linePiece 0 ξ).join p ∧ p.start = realPt ξ ∧ p.finish = pole ∧
    p.Simple ∧ p.trace ⊆ closure half ∧ (∀ z : ℂ, pt z ∈ p.trace → R ≤ ‖z‖) ∧
    Disjoint p.trace (realPt '' Ioi ξ) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, p.run r ∈ Side.left.physicalRay

/-- The finished changed arc is the past joined to the chart image of a far curve. -/
def FarTail (R c : ℝ) (z : CodedCursor) (arc : Curve) : Prop :=
  lastConn (dropCur z) ∧ FarInv c z ∧
    ∃ q, FarCurve R (farOf z) q ∧ arc = z.2.2.2.join (mapCurve z.1 q)

open Classical in
def affSph (a b : ℝ) (z : Sph) : Sph := if z = pole then pole else pt ((a:ℂ) * value z + (b:ℂ))

/-! ### The restart map near the launch -/

section NearMap
open InteractingSLE.Supp12.DS3Reach
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec2.Assembly3 InteractingSLE.Sec2.TwoSeed InteractingSLE.Sec2.Jacobi
open InteractingSLE.Supp12.Aux4 InteractingSLE.Supp12.DS3Reach

/-- Leo's `restartMap` with the seeds tested on the limit positions and the marks started at `p`. -/
def nearMap {R : ℝ≥0} {nL nR : ℕ} (δ : ℝ) (yL : Fin nL → ℝ) (yR : Fin nR → ℝ) (pL : Fin nL → ℝ)
    (pR : Fin nR → ℝ) (V : C(Icc (0 : ℝ≥0) R, ℝ)) : St nL nR :=
  (drv V R, (fun i => (if yL i = 0 then InteractingSLE.Supp12.Aux4.low V R else mark (FL δ) (pL i) V R) - drv V R),
    fun j => (if yR j = 0 then InteractingSLE.Supp12.Aux4.upp V R else mark (FR δ) (pR j) V R) - drv V R)

end NearMap

end IGBlueprint.Lib.N8_2Arc

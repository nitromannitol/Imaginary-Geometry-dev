import IGBlueprint.Lib.N53_1FinHDefs
import IGBlueprint.Lib.N53_1FinHLen
import IGBlueprint.Lib.N53_1FinKDefs
import IGBlueprint.Lib.N53_1FinConSmp

/-!
# Node 53.1, `SideStep`: the arms in the cell of the label

`InSide A β T`: in the half-plane the past `A` lies to the left of the path of the side `right` and to the right of the path of the side
`left`, tested at
half disks `F` with their flat side on a piece of a path. `HostGoodS`: `HostGoodC` with this clause.

`CellArms`: in the cell `l` of the label the two arms run up to the times `T e` in the closed cell, then along the walls of their sides, and
seen in the
half-plane they bound the past of the label (`PastC`, `InSide`). `CellStep`: this holds for almost every field, at all logarithms of a label
in the band.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N48_1Fin (pairG)

/-- A half disk in the half-plane with its flat side on the path `b`, in the clock `κ`, between the times `0` and `T`. -/
structure Flp (b : ℝ → ℂ) (T : ℝ) (F : ℂ → ℂ) (δ : ℝ) (κ : ℝ → ℝ) : Prop where
  pos : 0 < δ
  cont : ContinuousOn F (Hd δ)
  diff : DifferentiableOn ℂ F (halfDisk δ)
  inj : InjOn F (halfDisk δ)
  maps : MapsTo F (Hd δ) H
  clk : ∀ x : ℝ, |x| < δ → κ x ∈ Ioo 0 T ∧ F x = b (κ x)

/-- **The side of the past.** A half disk off both paths, on the left of the path `β e` (its flat side runs with the path), has a point of the past exactly if
`e` is `right`; on the right of the path exactly if `e` is `left`. -/
def InSide (A : Curve) (β : Side → ℝ → ℂ) (T : Side → ℝ) : Prop := ∀ (e : Side) (F : ℂ → ℂ) (δ : ℝ) (κ : ℝ → ℝ), Flp (β e) (T e) F δ κ →
  (∀ s, ∀ t ∈ Icc 0 (T s), β s t ∉ F '' halfDisk δ) →
    (StrictMonoOn κ (Ioo (-δ) δ) → ∃ z ∈ halfDisk δ, (exchange (pt (F z)) ∈ A.trace ↔ e = .right)) ∧
    (StrictAntiOn κ (Ioo (-δ) δ) → ∃ z ∈ halfDisk δ, (exchange (pt (F z)) ∈ A.trace ↔ e = .left))

/-- `HostGoodC` with the side of the past. -/
def HostGoodS {ι : Type} (K : ℝ) (G : HGraph) (S : Set Sample) (q : ℕ → ℂ) (w : ι → Window × Window) (x : ℂ) (h : HField) : Prop :=
  ∃ (β : Side → ℝ → ℂ) (T : Side → ℝ), (∀ e, Flow K S q w h x e (β e) (T e)) ∧
    PastC ((pairG K G (signedIn (dual K) h)).byLabel (value (exchange (pt x)))) β T ∧
    InSide ((pairG K G (signedIn (dual K) h)).byLabel (value (exchange (pt x)))) β T

/-- **The flow paths of a label bound its past, which lies on the correct side of each.** -/
def HostStepS : Prop := ∀ (K : ℝ) (G : HGraph), Inp K G → ∀ S : Set Sample, N62_8Fin.Carrier (dual K) S → ∀ {ι : Type} [Countable ι]
  (q : ℕ → ℂ) (w : ι → Window × Window), denseList hWin q → Basis (points hWin) w → ∀ n, ∀ᵐ h ∂UU K, HostGoodS K G S q w (q n) h

/-- The two arms of a label: `left` is the arm of the upper wall, `right` the arm of the lower wall. -/
def armOf (p : Seed) (g : PlaneField) (u : ℂ) (e : Side) : ℝ → ℂ := (e.select (regularArms p g u).2 (regularArms p g u).1).u

/-- The past of the label `u` in the half-plane of the cell `l`. -/
def cellPast (K : ℝ) (G : HGraph) (p : Seed) (g : PlaneField) (l : Lens) (u : ℂ) : Curve :=
  (cel K G p g l).byLabel (value (exchange (pt (bk l u))))

/-- **The arms of the label `u` in its cell `l`.** -/
structure CellArms (K : ℝ) (G : HGraph) (p : Seed) (g : PlaneField) (l : Lens) (u : ℂ) (T : Side → ℝ) : Prop where
  pos : ∀ e, 0 < T e
  mem : ∀ e, ∀ t ∈ Icc 0 (T e), armOf p g u e t ∈ Cl l
  dens : ∀ e, ∀ s t, 0 ≤ s → s < t → t ≤ T e → ∃ r ∈ Ioo s t, armOf p g u e r ∈ points l.dom
  run : ∀ e, Runs (armOf p g u e) (wlin p (sectorWalls p g) e) (T e)
  past : PastC (cellPast K G p g l u) (fun e t => bk l (armOf p g u e t)) T
  side : InSide (cellPast K G p g l u) (fun e t => bk l (armOf p g u e t)) T

/-- **The arms of each label in the band bound its past in its cell.** -/
def CellStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ), Inp K G → p.sector K → v ≠ 0 → ∀ᵐ h ∂wpField p.r, ∀ n j : ℤ,
  let g := shift h.rep (n * p.r)
  let u := deck j v.log
  u ∈ sectorInterior p (sectorWalls p g) → ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → u ∈ points l.dom → ∃ T, CellArms K G p g l u T

end IGBlueprint.Lib.N53_1Fin

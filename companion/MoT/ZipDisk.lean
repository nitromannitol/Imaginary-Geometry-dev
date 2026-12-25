import MoT.ZipCut
import MoT.ForCut

/-!
# The zipper, part 2: the disks cut out by the chord, their sides, the quantum natural time, the list of one side

Text: Section 29 (circle disks, exterior beads, swept arcs, the clock), Section 33 (the list of one side), Section 34 (coordinate `z`).
Everything here is a function of the field and the chord. The rooted disk, the forest and the exterior are the words of `For*.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

/-! ## Words of FOR in this setting: `RDisk γ`, `rootedAt γ l` (the kernel `K_l`), `rootLen γ g`, `Forest γ s`, `forestLaw γ s` -/

/-- The wedge with its chord as a chain with one bead: the form in which `For.exterior`, `For.sideForests`, `For.fullSide` take it. -/
def one (x : HField × Curve) : RawChain (Dec hWin 1) := RawChain.single (x.1, fun _ => x.2)

/-- The forest of the side `e` of the chord, outwards: the circle disks of this side with their contour. -/
def forestOf (γ : ℝ) (x : HField × Curve) (e : Side) : For.Forest γ e := For.sideForests γ (one x) e

/-- The perimeter of a rooted disk in its chart. -/
def perim (γ : ℝ) (g : HField) : ℝ := (For.rootLen γ g univ).toReal

/-! ## The disks of the chord -/

/-- The direction of the sweep on the line `∂ℍ`, seen from inside the disk: on the left counterclockwise, that is to the right on the
line; on the right clockwise. `along e x` increases in this direction. -/
def along (e : Side) (x : ℝ) : ℝ := -e.sign * x

/-- The time of disconnection of `U` from `∞`, in capacity: the first time at which `U` is a component of the complement of the past. -/
def closeCap (a : Stage) (U : Set ℂ) : ℝ≥0 := sInf {t | IsComp (H \ a.track t) U}

/-- A chart of a disk with its sweep: `F` maps `(ℍ; ∞)` to the disk, `T x` is the time of visit of the boundary point `x`, and the arc
`{x : op < along e x}` is swept; `op = -∞` if it is the whole circle. -/
structure Sweep where
  F : SphereMap
  op : EReal
  T : ℝ → ℝ≥0

instance : Inhabited Sweep := ⟨⟨id, ⊥, fun _ => 0⟩⟩

/-- **`U` is a disk on the side `e` of the chord `a`**, with chart and sweep `b`: a component of the complement of the *whole* chord
which has the chord on its boundary in the direction of `e` (Lemma 29.1 (3): "counterclockwise in the disk on the left, clockwise on
the right"). The root is the end of the swept arc. If `op ≠ -∞` the disk is an *exterior bead*: `op` is its opening mark, and the arc
before it is an unvisited interval of the original real ray of side `e`. If `op = -∞` it is a *circle disk*. -/
structure IsBubble (a : Stage) (e : Side) (U : Set ℂ) (b : Sweep) : Prop where
  comp : IsComp (H \ range a.η) U
  chart : Extended b.F half (pt '' U)
  op_lt : b.op < ⊤
  mono : ∀ x y : ℝ, b.op < (along e x : ℝ) → along e x < along e y → b.T x < b.T y
  swept : ∀ x : ℝ, b.op < (along e x : ℝ) → b.F (realPt x) = pt (a.η (b.T x))
  bank : ∀ x : ℝ, ((along e x : ℝ) : EReal) < b.op → ∃ y ∈ e.ray, b.F (realPt x) = realPt y ∧ (y : ℂ) ∉ range a.η
  root : b.F pole = pt (a.η (closeCap a U))
  last : IsLUB (b.T '' {x : ℝ | b.op < (along e x : ℝ)}) (closeCap a U)

/-- The field of the disk in its chart. -/
def bubbleField (γ : ℝ) (h : HField) (b : Sweep) : HField := chg γ hWin (localCoord b.F) h

/-- The coordinate `z` of Section 34: "ordinary length from the final root in the direction of sweep". -/
def zCoord (γ : ℝ) (e : Side) (g : HField) (x : ℝ) : ℝ := (For.rootLen γ g {y | along e y ≤ along e x}).toReal

/-- `d`: the length of the original real bank of an exterior bead; zero for a circle disk. -/
def openLen (γ : ℝ) (e : Side) (h : HField) (b : Sweep) : ℝ :=
  (For.rootLen γ (bubbleField γ h b) {y | ((along e y : ℝ) : EReal) ≤ b.op}).toReal

/-- `a = l - d`: the length of the bank of an exterior bead which is glued to the line of the forest. -/
def gluedLen (γ : ℝ) (e : Side) (h : HField) (b : Sweep) : ℝ := perim γ (bubbleField γ h b) - openLen γ e h b

/-! ## Quantum natural time -/

/-- A chart of a component, without marks. -/
def compChart (U : Set ℂ) : SphereMap := Classical.epsilon fun F => Extended F half (pt '' U)

def compPerim (γ : ℝ) (h : HField) (U : Set ℂ) : ℝ := perim γ (chg γ hWin (localCoord (compChart U)) h)

/-- The number of disks of perimeter above `ε` which are disconnected by the capacity time `t`, on both sides. -/
def cutCount (γ : ℝ) (x : HField × Curve) (t : ℝ≥0) (ε : ℝ) : ℕ :=
  let a := capOf x.2
  {U : Set ℂ | IsComp (H \ range a.η) U ∧ closeCap a U ≤ t ∧ ε < compPerim γ x.1 U}.ncard

/-- The normalized count `(p ε^p / (2 c_p)) #{…}`; Lemma 29.2 with perimeters. -/
def clockApp (γ : ℝ) (x : HField × Curve) (t : ℝ≥0) (ε : ℝ) : ℝ :=
  pIdx γ * ε ^ pIdx γ / (2 * Lev.cStable (pIdx γ)) * cutCount γ x t ε

/-- **The clock**: quantum natural time as a function of capacity time. With this constant it is the contour time of the two forests,
`E e^{-λ X_u} = e^{u λ^p}` on both sides. -/
def natClock (γ : ℝ) (x : HField × Curve) (t : ℝ≥0) : ℝ≥0 := (limUnder (𝓝[>] 0) (clockApp γ x t)).toNNReal

/-- `t(u)`, in DMS `𝔮_u`: the capacity time at quantum natural time `u`. -/
def qnt (γ : ℝ) (x : HField × Curve) (u : ℝ≥0) : ℝ≥0 := Lev.invR (natClock γ x) u

/-- **The cut at quantum natural time `u`**: `(h ∘ f^{-1} + Q log |(f^{-1})'|, f(η))` of DMS 1.18, with `f = f_{t(u)}`. -/
def cutNat (γ : ℝ) (x : HField × Curve) (u : ℝ≥0) : HField × Curve := cutAt γ x (qnt γ x u)

/-- The time of disconnection in quantum natural time. -/
def closeNat (γ : ℝ) (x : HField × Curve) (U : Set ℂ) : ℝ≥0 := natClock γ x (closeCap (capOf x.2) U)

/-- The outermost visit of the original real ray of side `e` by time `t`, as a distance from `0`. -/
def outer (a : Stage) (e : Side) (t : ℝ≥0) : ℝ := sSup {r : ℝ | 0 ≤ r ∧ ((e.sign * r : ℝ) : ℂ) ∈ a.track t}

/-! ## The list of one side -/

/-- The entry of a disk: time of disconnection in quantum natural time, perimeter, the disk with its final root. -/
def entry (γ : ℝ) (x : HField × Curve) (U : Set ℂ) (b : Sweep) : ℝ≥0 × ℝ × For.RDisk γ :=
  (closeNat γ x U, perim γ (bubbleField γ x.1 b), For.RDisk.mk γ (bubbleField γ x.1 b))

/-- **The list of side `e`** (Proposition 33.2: "record every disk at its disconnection with its full perimeter, field and final root"),
as a point measure. It contains the exterior beads *and* the circle disks. -/
def cutList (γ : ℝ) (x : HField × Curve) (e : Side) : Measure (ℝ≥0 × ℝ × For.RDisk γ) :=
  Measure.sum fun U : {U : Set ℂ // ∃ b, IsBubble (capOf x.2) e U b} => Measure.dirac (entry γ x U.1 U.2.choose)

/-! ## Tests -/

theorem along_left (x : ℝ) : along .left x = x := by simp [along, Side.sign]
theorem along_right (x : ℝ) : along .right x = -x := by simp [along, Side.sign]

/-- A disk with a positive open bank is an exterior bead, a circle disk has no open bank. -/
theorem openLen_circle (γ : ℝ) (e : Side) (h : HField) {b : Sweep} (hb : b.op = ⊥) : openLen γ e h b = 0 := by
  simp [openLen, hb]

/-- A bubble has a nonempty swept arc, and it is closed after all visits of this arc. -/
theorem IsBubble.visit_lt {a : Stage} {e : Side} {U : Set ℂ} {b : Sweep} (hb : IsBubble a e U b) {x : ℝ}
    (hx : b.op < (along e x : ℝ)) : b.T x < closeCap a U := by
  have hs : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  have h1 : along e (x - e.sign) = along e x + 1 := by unfold along; linear_combination hs
  have h2 : along e x < along e (x - e.sign) := by rw [h1]; linarith
  exact (hb.mono _ _ hx h2).trans_le (hb.last.1 ⟨_, hx.trans (EReal.coe_lt_coe_iff.2 h2), rfl⟩)

theorem qnt_def (γ : ℝ) (x : HField × Curve) (u : ℝ≥0) : qnt γ x u = sInf {t | u < natClock γ x t} := rfl

end MoT.Zip

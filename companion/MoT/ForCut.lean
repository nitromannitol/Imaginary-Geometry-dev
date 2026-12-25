import IGBlueprint.S17CutData
import MoT.ForSurf
import MoT.SrfFan

/-!
# Forested lines, part 3: gluing two forests along their contours; walls; the middle; the samples

Text: Section 27 "The actual gluing", Section 28.

The contour of the forests is the *outward* chord, from the opening `0` to `∞`, in generalized boundary length. DMS 1.15 has the chord
from `∞` to `0`: there the curves are reversed first (`outwards`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

variable {γ : ℝ} {s : Side}

/-! ## The gluing of two forests along their outer boundaries -/

/-- The chain without beads. -/
def bare : RawChain HField := fun _ => none

/-- The filled forest alone. -/
def filled (F : Forest γ s) : Set Pos := pts γ bare (only s F)

/-- Equal generalized boundary length on the two outer boundaries. -/
def EqualTime (F : (s : Side) → Forest γ s) (a b : Side × Pos) : Prop :=
  ∃ v : ℝ≥0, a = (.left, contourPt γ bare (F .left) v) ∧ b = (.right, contourPt γ bare (F .right) v)

/-- **The gluing** (text 27.3). `m` is a chain of beads, each with a curve from its opening `0` to its closing point `∞`; `F`
are two forested lines; `φ` maps the two filled forests to the closed chain. -/
structure Welding (γ : ℝ) (m : RawChain (Dec hWin 1)) (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos) : Prop where
  maps : ∀ s, MapsTo (φ s) (filled (F s)) (pts γ (forget m) (noForest γ))
  cont : ∀ s, ContinuousOn (φ s) (filled (F s))
  proper : ∀ s, ∀ K ⊆ pts γ (forget m) (noForest γ), IsCompact K → IsCompact (filled (F s) ∩ φ s ⁻¹' K)
  onto : ∀ w ∈ pts γ (forget m) (noForest γ), ∃ s, ∃ x ∈ filled (F s), φ s x = w
  /-- two points have the same image exactly when finitely many identifications of equal contour times join them -/
  fibres : ∀ a b : Side × Pos, a.2 ∈ filled (F a.1) → b.2 ∈ filled (F b.1) →
    (φ a.1 a.2 = φ b.1 b.2 ↔ Relation.EqvGen (EqualTime F) a b)
  /-- the line of the side `s` is the bank `s` of the chain, by quantum length -/
  line : ∀ s, ∀ y : ℝ, 0 ≤ y → φ s (linePos γ bare (F s) y) = (0, bankVec γ (forget m) s y, fun _ _ => pole)
  /-- each disk of a forest is a component of the complement of the curve, with the restricted field -/
  disks : ∀ s, ∀ v ∈ Lev.jumps (F s).path, ∃ i l h c, m i = some (l, h, c) ∧ ∃ (U : Region) (G : SphereMap),
    IsComp (half \ (c 0).trace) U ∧ Extended G half U ∧ ((F s).disk v).rep = chg γ hWin (localCoord G) h ∧
      ∀ z ∈ H, φ s (diskPt γ bare (F s) v (pt z)) = beadPt (forget m) i (G (pt z))
  /-- each component once -/
  once : ∀ i l h c, m i = some (l, h, c) → ∀ U, IsComp (half \ (c 0).trace) U →
    ∃! q : Side × ℝ≥0, q.2 ∈ Lev.jumps (F q.1).path ∧
      (fun z => φ q.1 (diskPt γ bare (F q.1) q.2 (pt z))) '' H = beadPt (forget m) i '' U
  /-- the common contour runs through the curve of every bead, from the opening to the closing point, without stops -/
  chord : ∀ i l h c, m i = some (l, h, c) → ∃ θ : ℝ≥0 → ℝ, Continuous θ ∧ Monotone θ ∧ θ 0 = 0 ∧ (∃ v, θ v = 1) ∧
    (∀ v w, v < w → 0 < θ v → θ v < 1 → θ v < θ w) ∧
    ∀ v, (φ .left (contourPt γ bare (F .left) v)).2.1 i = (c 0).run (θ v)

/-- **`m` is cut by its curves into the two forested lines `F`**, which are in their natural time: `L` on the left of the outward
curves, `R` on the right. -/
def IsWelded (γ : ℝ) (m : RawChain (Dec hWin 1)) (F : (s : Side) → Forest γ s) : Prop :=
  (∀ s, (F s).Good) ∧ ∃ φ, Welding γ m F φ

/-- The two forested lines cut out by the curves. The pair is unique almost surely (27.3). -/
def forestsOf (γ : ℝ) (m : RawChain (Dec hWin 1)) : (s : Side) → Forest γ s :=
  if H : ∃ F, IsWelded γ m F then H.choose else fun _ => default

theorem forestsOf_eq {m : RawChain (Dec hWin 1)} {F : (s : Side) → Forest γ s} (h : IsWelded γ m F)
    (hu : ∀ F', IsWelded γ m F' → F' = F) : forestsOf γ m = F := by
  have H : ∃ F, IsWelded γ m F := ⟨F, h⟩
  unfold forestsOf; rw [dite_eq_left H]; exact hu _ H.choose_spec

/-- Reverse every curve. -/
def outwards (r : RawChain (Dec hWin 1)) : RawChain (Dec hWin 1) := r.map fun q => (q.1, fun j => (q.2 j).rev)

/-! ## The outer boundaries of a chord -/

/-- `U` lies outside the curve `A` on the side `s`: a component of the complement whose boundary contains an interval of the open ray
`s` which `A` does not meet. -/
def Outer (A : Curve) (s : Side) (U : Region) : Prop :=
  IsComp (half \ A.trace) U ∧ ∃ x y : ℝ, x < y ∧ Ioo x y ⊆ s.ray ∧ realPt '' Ioo x y ⊆ frontier U \ A.trace

/-- `w` is the outer boundary of `A` on the side `s`, as a simple curve from `0` to `∞`: it runs in `A` and the ray `s`, and has outside
it the same components as `A`. If nothing is outside (weight zero) it is the ray: "a deterministic original-shore walk". -/
def IsWall (A : Curve) (s : Side) (w : Curve) : Prop :=
  IsChord half (pt 0) pole w ∧ w.Simple ∧ w.trace ⊆ A.trace ∪ closure s.physicalRay ∧ ∀ U, Outer w s U ↔ Outer A s U

/-- The left and the right outer boundary of `η'`; unique almost surely (`ForOpen`, `GEN.ae_wall`). -/
def wall (A : Curve) (s : Side) : Curve := Classical.epsilon (IsWall A s)

/-- The region between the outer boundaries. -/
def midWalls (c : Fin 1 → Curve) (t : Side) : Curve := wall (c 0) t

/-- The region outside the outer boundary of side `s`: between it and the ray `s`. -/
def extWalls (s : Side) (c : Fin 1 → Curve) (t : Side) : Curve := if t = s then rayCurve s else wall (c 0) s

/-- **`W_1` and `W_2` of DMS 1.16**: everything outside the outer boundary of side `s`, in order, all beads. -/
def exterior (γ : ℝ) (s : Side) (r : RawChain (Dec hWin 1)) : Chain (Bead γ) := cut γ half (extWalls s) r

/-- **`W_3` of DMS 1.16**: "the entire region between the outer boundary walks". -/
def between (γ : ℝ) (r : RawChain (Dec hWin 1)) : Chain (Bead γ) := cut γ half midWalls r

/-- The same region with, in each bead, the traversal by the curve, in the chart: `m` lists the pieces between the walls `A` with their
fields, and each with the part of the curve `c 0` which runs through it, from the opening to the closing point. -/
def IsMiddle (γ : ℝ) (K : Region) {V : Window} (A : (Fin 1 → Curve) → Side → Curve) (r : RawChain (Dec V 1))
    (m : RawChain (Dec hWin 1)) : Prop :=
  ∃ d : CutData, d.Of γ K A r ∧ forget m = d.out ∧ ∀ n l g b l' h c, m n = some (l, g, b) → r (d.idx n) = some (l', h, c) →
    IsChord half (pt 0) pole (b 0) ∧ (b 0).map (d.piece n).F = (c 0).inBlock (d.piece n).U

def middle (γ : ℝ) (K : Region) {V : Window} (A : (Fin 1 → Curve) → Side → Curve) (r : RawChain (Dec V 1)) :
    RawChain (Dec hWin 1) := if H : ∃ m, IsMiddle γ K A r m then H.choose else fun _ => none

/-- The forests of the two sides of `η'` in a wedge: "the components completely surrounded on that side". -/
def sideForests (γ : ℝ) (r : RawChain (Dec hWin 1)) : (s : Side) → Forest γ s := forestsOf γ (middle γ half midWalls r)

/-- **The full side** `s` (`W̃_1`, `W̃_2` of DMS 1.16) as a surface: the exterior with the surrounded components of this side. -/
def fullSide (γ : ℝ) (r : RawChain (Dec hWin 1)) (s : Side) : FSurf γ := forested (exterior γ s r, sideForests γ r s)

/-! ## The whole-plane curve and its lift -/

/-- `ℓ` lifts the curve `A` from `0` to `∞` to the logarithmic plane. -/
def IsLift (A : Curve) (ℓ : ℝ → ℂ) : Prop :=
  ContinuousOn ℓ (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, A.run t = pt (Complex.exp (ℓ t))

/-- The unbounded component of the complement of one lift on the side `s`: above it (left) or below it (right). Text: "distinguished on
a fixed vertical line above and below all visits to that line". -/
def beyond (ℓ : ℝ → ℂ) (s : Side) : Set ℂ :=
  {z | ∃ M : ℝ, ∀ y ≥ M, z ∈ connectedComponentIn (ℓ '' Ioo 0 1)ᶜ (((-(s.sign * y) : ℝ) : ℂ) * Complex.I)}

/-- `w` is the outer boundary of side `s` of one lift, projected to the plane: the frontier of the unbounded component is a proper
simple line, and `w` is its image. -/
def IsConeWall (A : Curve) (s : Side) (w : Curve) : Prop :=
  w.start = pt 0 ∧ w.finish = pole ∧ ∃ ℓ v : ℝ → ℂ, IsLift A ℓ ∧ IsLift w v ∧ InjOn v (Ioo 0 1) ∧
    Tendsto (fun t => (v t).re) (𝓝[>] 0) atBot ∧ Tendsto (fun t => (v t).re) (𝓝[<] 1) atTop ∧
    frontier (beyond ℓ s) = v '' Ioo 0 1

def coneWall (A : Curve) (s : Side) : Curve := Classical.epsilon (IsConeWall A s)

/-- The occupied region: left bank on the left wall, right bank on the right wall of the same lift. -/
def coneMid (c : Fin 1 → Curve) (t : Side) : Curve := coneWall (c 0) t

/-- The remaining region lies between neighbouring lifts: its left bank runs on the right wall, its right bank on the left wall. -/
def coneRestWalls (c : Fin 1 → Curve) (t : Side) : Curve := coneWall (c 0) t.opp

/-- **`W_3` of DMS 1.17**: "the remaining components of `ℂ \ η'`", in order. Pieces are sought in the complement of the whole curve, so
that nothing is found at `W = 2 - k/2`, where the two walls have the same projection. -/
def coneRest (γ : ℝ) (q : Dec ⊤ 1) : Chain (Bead γ) :=
  cut γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q)

/-- **`W_1` and `W_2` of DMS 1.17**: the forests surrounded by one lift of `η'` on its left and on its right side. -/
def coneForests (γ : ℝ) (q : Dec ⊤ 1) : (s : Side) → Forest γ s :=
  forestsOf γ (middle γ planeRegion coneMid (RawChain.single q))

/-! ## The samples -/

/-- The weight `2 - k/2` (`θ = π`) of the region filled by a counterflow line. -/
def midW (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2

/-- `W_i = k - 2 + k ρ_i / 4`, DMS (1.16). -/
def sideW (γ ρ : ℝ) : ℝ := γ ^ 2 - 2 + γ ^ 2 * ρ / 4

/-- The critical chord `SLE_K(K/2-4; K/2-4)` in `ℍ` from `∞` to `0`. -/
def inwardCrit (γ : ℝ) : Measure Curve := inChart exchange (critical (dual (γ ^ 2)))

/-- **DMS 1.15**: the wedge of weight `2 - k/2` with, in each bead, an independent critical chord from `∞` to `0`. -/
def critWedge (γ : ℝ) : Measure (RawChain (Dec hWin 1)) := rawDecorated γ (midW γ) (oneCurve (inwardCrit γ))

/-- **DMS 1.16**: the wedge of weight `W_1 + W_2 + 2 - k/2` with, in each bead, an independent `SLE_K(ρ₁;ρ₂)` from the opening to the
closing point. -/
def counterWedge (γ ρ₁ ρ₂ : ℝ) : Measure (RawChain (Dec hWin 1)) :=
  rawDecorated γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂) (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂))

/-- **DMS 1.17**: the cone of weight `W` with an independent whole-plane `SLE_K(4W/k - 2)` from `0` to `∞`. -/
def counterCone (γ W : ℝ) : Measure (Dec ⊤ 1) :=
  (coneField γ W).prod (oneCurve (wpTrace (dual (γ ^ 2)) (4 * W / γ ^ 2 - 2) 0))

instance (γ : ℝ) : IsProbabilityMeasure (critWedge γ) := by unfold critWedge; infer_instance
instance (γ ρ₁ ρ₂ : ℝ) : IsProbabilityMeasure (counterWedge γ ρ₁ ρ₂) := by unfold counterWedge; infer_instance

end MoT.For

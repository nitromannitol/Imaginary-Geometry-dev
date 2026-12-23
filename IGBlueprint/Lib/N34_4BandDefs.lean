import IGBlueprint.ContourCells
import IGBlueprint.Lib.N34_3_Close
import IGBlueprint.Lib.N34_4PocketChoice
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N32_3Fin
import IGBlueprint.Lib.N31_7FinWorld
import IGBlueprint.Lib.N28_2FinPerTop
import IGBlueprint.Lib.N28_2P5
import IGBlueprint.Lib.N34_4RoomDefs
import IGBlueprint.Lib.N34_4LtArms
import IGBlueprint.Lib.N34_4RaySample

/-!
# The words of the band reading: one sample, the same field in a window, the arms in a room

Used by the pieces B1-B3 and D0-D3 of `bandReading` (node 34.4). The words are those of the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N28_4Fin (sd plaw cw Pr lg Mat pass)
open IGBlueprint.Lib.N32_1Fin (World pth)
open IGBlueprint.Lib.N28_2FinPer (PairLand)
open IGBlueprint.Lib.N28_2P5 (Kn)
open IGBlueprint.Lib.N28_2Fin (ratC)

variable {Ω : Type} [MeasurableSpace Ω]

/-- They do so a little longer. -/
def Beyond (x y : ℝ → ℂ) (s t : ℝ) : Prop := ∃ s' > s, ∃ t' > t, PastEq x y s' t'

/-- Contacts of two rays near a point which neither has visited before happen in the same order on both (hypothesis of
B3; words of igx-s2). -/
def PairOrder {k : ℝ} (F : WPField (sd k).r → PlaneRay) (S : Set ℂ) (h : PlaneField) : Prop :=
  ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ θ' ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, θ') → ∀ p q : ℝ,
    pth (N32_1Fin.rays F θ h) a q = pth (N32_1Fin.rays F θ' h) u p →
    (∀ r < p, pth (N32_1Fin.rays F θ' h) u p ∉ (pass (pth (N32_1Fin.rays F θ' h) u)).earlier r) →
    (∀ r < q, pth (N32_1Fin.rays F θ h) a q ∉ (pass (pth (N32_1Fin.rays F θ h) a)).earlier r) →
    ∃ η > 0, ∀ r ∈ Ioc (p - η) p, ∀ r' ∈ Ioc (p - η) p, ∀ ρ ∈ Icc (q - η) (q + η), ∀ ρ' ∈ Icc (q - η) (q + η),
      pth (N32_1Fin.rays F θ' h) u r = pth (N32_1Fin.rays F θ h) a ρ →
      pth (N32_1Fin.rays F θ' h) u r' = pth (N32_1Fin.rays F θ h) a ρ' → r < r' → ρ < ρ'

/-- Where a ray lands at its first contact with a wall, the wall is ahead (hypothesis of B3; words of igx-s2). -/
def PairDir {k : ℝ} (F : WPField (sd k).r → PlaneRay) (S : Set ℂ) (h : PlaneField) : Prop :=
  ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ θ' ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, θ') →
    ∀ D₀ ∈ N27_5Fin.regions, Bornology.IsBounded D₀ → ∀ s₀ s₁ t₀ t₁ : ℚ,
    N27_3Fin.Frm D₀ (pass (pth (N32_1Fin.rays F θ h) a)) (pass (pth (N32_1Fin.rays F θ' h) u)) s₀ s₁ t₀ t₁ →
    ∀ s' ∈ Ioo (s₀ : ℝ) s₁, ∀ t' ∈ Ioo (t₀ : ℝ) t₁, pth (N32_1Fin.rays F θ h) a s' = pth (N32_1Fin.rays F θ' h) u t' →
    (∀ v ∈ Ioo (t₀ : ℝ) t', pth (N32_1Fin.rays F θ' h) u v ∉ pth (N32_1Fin.rays F θ h) a '' Icc (s₀ : ℝ) s₁) →
    ∃ δ > 0, ∀ D ∈ N27_5Fin.regions, D ⊆ Metric.ball (pth (N32_1Fin.rays F θ' h) u t') δ →
      ∀ N ∈ Kn, ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
      N28_2FinPer.Lands D (pth (N32_1Fin.rays F θ h) a '' Ioc (s₀ : ℝ) s₁ ∪
          pth (N32_1Fin.rays F θ' h) u '' Ioc (t₀ : ℝ) t') (ratC i) N e (pth (N32_1Fin.rays F θ' h) u) t' χ →
      N28_2FinPer.Ahead D (pth (N32_1Fin.rays F θ h) a '' Ioc (s₀ : ℝ) s₁ ∪
          pth (N32_1Fin.rays F θ' h) u '' Ioc (t₀ : ℝ) t') (ratC i) N e (pth (N32_1Fin.rays F θ' h) u) t' χ
        (pth (N32_1Fin.rays F θ h) a) s'

/-- The two fields agree on the window, up to a multiple of the period. -/
def SameOn (k : ℝ) (W : Window) (h₁ h₂ : PlaneField) : Prop :=
  ∃ n : ℤ, restrictField W h₂ = shift (restrictField W h₁) (n * period k)

/-- One sample with its rooms. It is `BandData` without the code and without the order of the blocks: these two are
not used to read the order from the room. -/
structure RoomData (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray) : Prop where
  two : 2 < k
  four : k < 4
  prob : IsProbabilityMeasure P
  left : ordinarySample P (.plane (period k)) k z (π/2) h L
  right : ordinarySample P (.plane (period k)) k z (-π/2) h R
  rooms : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e

def ArmAt (l : Lens) (z : ℂ) (x own : ℝ → ℂ) (r₀ s : ℝ) : Prop :=
  pt (x s) = translate z (expPacked l.exit) ∧ Mat x own s r₀ ∧
    (∀ r < s, x r ∈ closure (points (l.window z))) ∧ ∀ r ≥ s, x r ∉ points (l.window z)

/-- `β` is a log lift about `z` of the arm `x` from `u` up to the time `s`: it starts at `b` in the room, stays in
the closed room and misses the entry corner. The corners are points of the LIFT: in the plane a wall may touch itself
at a corner, and the arm may pass that point on the other side. -/
def LiftBy (l : Lens) (z u : ℂ) (x : ℝ → ℂ) (s : ℝ) (β : ℝ → ℂ) (b : ℂ) : Prop :=
  ContinuousOn β (Iic s) ∧ Tendsto β atBot (𝓝 b) ∧ b ∈ points l.dom ∧ Complex.exp b + z = u ∧
    ∀ r ≤ s, Complex.exp (β r) + z = x r ∧ β r ∈ closure (points l.dom) ∧ packed (β r) ≠ l.entry

/-- A lift up to `s` which meets neither corner (the hypothesis of D2). -/
def LiftTo (l : Lens) (z u : ℂ) (x : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ β b, LiftBy l z u x s β b ∧ ∀ r ≤ s, packed (β r) ≠ l.exit

/-- A lift up to `s` which reaches the exit corner first at `s` (the conclusion of D1). -/
def ExitLift (l : Lens) (z u : ℂ) (x : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ β b, LiftBy l z u x s β b ∧ (∀ r < s, packed (β r) ≠ l.exit) ∧ packed (β s) = l.exit

end IGBlueprint.Lib.N34_4

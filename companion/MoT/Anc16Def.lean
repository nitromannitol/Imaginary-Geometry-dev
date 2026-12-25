import Mathlib
import MoT.S08CDef
import MoT.AncLen

/-!
# Words for the numbered statements of Section 16

The plane is cut along a directed curve `c` from `0` to `∞` (`IsSlitCut`; both walls of the slit are `c`). Every bead has two banks on `c`, at
two passages of `c`: the bank `s` of the piece `m` runs over the times `((d.piece m).a s, (d.piece m).b s)` of `c`.
Orientation: in the logarithmic cover the slit plane is the band between a lift `L` of the curve and `L + 2πi`. The left bank (the negative
ray of the chart) is the upper edge, on `L + 2πi`, the right bank is the lower edge, on `L`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- `d` lists the pieces of the plane cut along the curve of `q`. -/
def IsSlitCut (γ : ℝ) (q : Dec ⊤ 1) (d : CutData) : Prop := d.Of γ planeRegion slitWalls (RawChain.single q)

/-- **The length of the shore `s`, on the time line of the curve.** Text, Lemma 16.1: "On each of its two shores put the ordinary measure on
each open side and give all remaining times zero mass. Read both measures on the directed time line of the curve." -/
def shoreLen (γ : ℝ) (d : CutData) (s : Side) : Measure ℝ :=
  Measure.sum fun m => if (d.out m).isSome then (bankLen γ (fieldAt d.out m) s).map ((d.piece m).u s) else 0

/-- The cumulative length of `μ` from `0` is a homeomorphism of the open time line `(0,1)` onto `(0,∞)`. -/
structure LengthClock (μ : Measure ℝ) : Prop where
  carried : μ (Ioo 0 1)ᶜ = 0
  finite : ∀ t ∈ Ioo (0 : ℝ) 1, μ (Iic t) < ⊤
  mono : StrictMonoOn (fun t => (μ (Iic t)).toReal) (Ioo 0 1)
  cont : ContinuousOn (fun t => (μ (Iic t)).toReal) (Ioo 0 1)
  onto : (fun t => (μ (Iic t)).toReal) '' Ioo 0 1 = Ioi 0

/-- The times at points which the curve visits more than once. -/
def multipleTimes (c : Curve) : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ ∃ t' ∈ unitInterval, t' ≠ t ∧ c.run t' = c.run t}

/-- `L` is a continuous logarithm of the curve on the open time line. -/
def IsLogLift (c : Curve) (L : ℝ → ℂ) : Prop :=
  ContinuousOn L (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, c.run t = pt (Complex.exp (L t))

/-- The contacts of adjacent lifts, as pairs (time on the left bank, time on the right bank): `L t' = L t + 2πi`. -/
def liftContacts (L : ℝ → ℂ) : Set (ℝ × ℝ) := {x | x.1 ∈ Ioo (0 : ℝ) 1 ∧ x.2 ∈ Ioo (0 : ℝ) 1 ∧ (x.2, x.1) ∈ S08C.contactPairs L}

/-- The pairs of times (left bank, right bank) at the two pinches of each bead: its opening and its closing point. -/
def pinchPairs (d : CutData) : Set (ℝ × ℝ) := {x | ∃ m, (d.out m).isSome ∧
  (x = ((d.piece m).a .left, (d.piece m).a .right) ∨ x = ((d.piece m).b .left, (d.piece m).b .right))}

/-- **The two shores of the slit match**: the conclusions (i), (ii) and the last part of Lemma 16.1, for the list `d` of the pieces. -/
structure SlitMatches (γ : ℝ) (c : Curve) (d : CutData) : Prop where
  /-- (i) the two measures agree -/
  shores : shoreLen γ d .left = shoreLen γ d .right
  /-- (i) multiply visited points have no length, on either shore -/
  multiple : ∀ s, shoreLen γ d s (multipleTimes c) = 0
  /-- (ii) the common cumulative length is a homeomorphism of the open time line onto `(0,∞)` -/
  clock : ∀ s, LengthClock (shoreLen γ d s)
  /-- the clock at the opening and at the closing point of a bead is the length of the beads before it, without and with the bead -/
  pinch : ∀ m s, (d.out m).isSome → shoreLen γ d s (Iic ((d.piece m).a s)) = prefixLen γ d.out s m ∧
    shoreLen γ d s (Iic ((d.piece m).b s)) = prefixLen γ d.out s m + bankTotal γ (fieldAt d.out m) s
  /-- the contacts of adjacent lifts are exactly the pinch pairs and their limits in the open time line -/
  contacts : (∃ L, IsLogLift c L) ∧ ∀ L, IsLogLift c L →
    liftContacts L = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∩ closure (pinchPairs d)

/-- A **conformal realization of the welded cone** (Theorem 16.2, "Uniqueness even with a competing continuous curve"). The two banks of the
chain `r` are identified at equal length. The realization consists of a continuous path `p` on the sphere from `0` to `∞`, in the compactified
common length parameter `[0,∞]`, and conformal maps `G m` of the open input disks onto *distinct* components of its complement, such that at
a dense set of parameters the points of both banks land on the path at their parameter. No incidence relation, simplicity or order of lifts
is asked. -/
structure ConeRealization (γ : ℝ) (r : RawChain HField) (p : ℝ≥0∞ → Sph) (G : ℕ → SphereMap) : Prop where
  cont : Continuous p
  start : p 0 = pt 0
  finish : p ⊤ = pole
  conf : ∀ m, (r m).isSome → ∃ U, IsComp (range p)ᶜ U ∧ IsUniformization (G m) half U
  distinct : ∀ m m', (r m).isSome → (r m').isSome → G m '' half = G m' '' half → m = m'
  land : ∃ T : Set ℝ≥0∞, Dense T ∧ ∀ s m x, (r m).isSome → 0 < x → bankPos γ r s m x ∈ T →
    Tendsto (G m) (𝓝[half] realPt (s.sign * x)) (𝓝 (p (bankPos γ r s m x)))

/-! ## Tests -/

/-- `bankPos` is the prefix plus the length inside the bead. -/
theorem bankPos_eq (γ : ℝ) (r : RawChain HField) (s : Side) (m : ℕ) (x : ℝ) :
    bankPos γ r s m x = prefixLen γ r s m + bankLen γ (fieldAt r m) s (Ioc 0 x) := rfl

/-- For one bead from `0` to `∞` (thick wedge) the pinches are the two ends, so `SlitMatches` says that adjacent lifts do not meet. -/
theorem no_contacts {d : CutData} (h : ∀ m, (d.out m).isSome → ∀ s, (d.piece m).a s = 0 ∧ (d.piece m).b s = 1) :
    Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∩ closure (pinchPairs d) = ∅ := by
  have h1 : pinchPairs d ⊆ {((0 : ℝ), (0 : ℝ)), (1, 1)} := by
    rintro x ⟨m, hm, rfl | rfl⟩ <;> simp [h m hm]
  have h2 : closure (pinchPairs d) ⊆ {((0 : ℝ), (0 : ℝ)), (1, 1)} :=
    closure_minimal h1 (Set.toFinite _).isClosed
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  rcases h2 hx.2 with h3 | h3
  · rw [h3] at hx; exact lt_irrefl _ hx.1.1.1
  · rw [h3] at hx; exact lt_irrefl _ hx.1.1.2

end MoT.Anc

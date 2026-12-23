import IGBlueprint.S64RecordsData
import IGBlueprint.S63GapData
import IGBlueprint.Lib.N64_3FinDefs
import IGBlueprint.Lib.N63_7FinDefs
import IGBlueprint.Lib.N62_7FinDefs

/-!
# Node 64.4: the statement, and the steps

Inputs used: 35.3, 57.2 (only the lifted geometry of the root words, `RootLift`), the second clause of 63.7 at the target `i`. Nodes 61.1,
62.1, 62.5, 62.7 are proved.

The proof. The field in the chart of the fusion has the law of the root field of its side `s`. Its bank `e`, seen in the half-plane, is the
completed curve of
the arrival `arr K s e g` (63.7): a stem up to its landing, then `turns` chords around the slit, then a last chord to the pole.
* `LiftStep` (deterministic): in the cover the genuine points beyond the two corners of the slit, seen from the last chord, are in the laps
  `(-1,0)` and `(0,1)`; the
  earlier chords are whole laps farther, always on the side of the chosen corner. So the contacts on the other side are those of the last
chord beyond the far corner.
* `LastStep` (almost sure): the last chord does not reach beyond the far corner, for the opposite bank and for `6 ≤ K`; otherwise it does
  so, for the matching bank,
  and the first such point is not in a given null set.
* `SpotStep`, `NullStep`: the places of the contacts, and the foot avoids a null set, for the root fields.
* `CurveStep` (deterministic): the places of the contacts give all clauses except that the foot goes to the open half-plane.
* `ShoreStep`, `MeasStep`: the foot goes to the open half-plane, by `NullStep` with the unsigned field given the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (lapOf)
export IGBlueprint.Curve (number)
export IGBlueprint.Fusion (matchTime foot)
export IGBlueprint.Side (orient)
export IGBlueprint (lapAt)
export IGBlueprint.Curve (lapContacts trueGap)
export IGBlueprint.Fusion (rootedArm intrinsicMap beforeFoot forwardGap forwardMarks footRecord)
export IGBlueprint (rootBanks)
export IGBlueprint.Lib.N56_9Fin (geometricBanks)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Fusion (intrinsic)
export IGBlueprint.Lib.N49_2Fin (JR RR)
open IGBlueprint.Lib.N62_7Fin (Slit LogLift nearEnd)

/-! ### The statement -/

section Rep

/-- **64.4**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ)
    (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, footRecord (fusedAt K w g u)

end Rep

/-! ### The places of the contacts -/

/-- A simple curve of the cover from the seed to the opening. -/
structure Arm (Z : Curve) : Prop where
  simple : Z.Simple
  start : Z.start = pt 0
  finish : Z.finish = pole
  sub : Z.trace ⊆ closure half

/-- **The places of the contacts** of the bank `e` of a root field of the side `s`. The side of `s` is `0 < s.sign * v`. -/
structure Spots (K : ℝ) (s e : Side) (Z : Curve) : Prop extends Arm Z where
  whole : ∀ v : ℝ, v ≠ 0 → realPt v ∈ Z.trace → ∀ n : ℤ, coverLap v ≠ n
  opp : e = s.opp → ∀ v : ℝ, 0 < s.sign*v → realPt v ∉ Z.trace
  own : e = s → ∀ v : ℝ, 0 < s.sign*v → realPt v ∈ Z.trace → s.sign*coverLap v ∈ Ioo (-1) 0
  hit : e = s → ∃ v : ℝ, 0 < s.sign*v ∧ realPt v ∈ Z.trace
  high : 6 ≤ K → e = s → ∀ v : ℝ, s.sign*v < 0 → realPt v ∉ Z.trace
  high' : 6 ≤ K → e = s.opp → ∀ v : ℝ, s.sign*v < 0 → realPt v ∈ Z.trace → s.sign*coverLap v ∈ Ioo 0 1

/-- The foot of the matching bank `Z` of the side `s`, in the cover before the reflection. -/
def footOf (s : Side) (Z : Curve) : Sph :=
  s.toRight ((Z.map s.toRight).run ((Z.map s.toRight).firstTime (lapAt '' Icc (-1) 0)))

/-- **All clauses but the null set, from the places** (deterministic). -/
def CurveStep : Prop := ∀ d : Fusion, narrow d.K → (∀ e, Spots d.K (Fusion.side d) e (intrinsic d e)) →
  intrinsicMap d (foot d) ∈ half → footRecord d

/-- **The places**, for the root fields. -/
def SpotStep : Prop := ∀ (K : ℝ) (s : Side), narrow K → ∀ᵐ h ∂s.rootLaw K, ∀ e, Spots K s e (rootBanks K s Complex.I h e)

/-- **The foot avoids a null set**, for the root fields. -/
def NullStep : Prop := ∀ (K : ℝ) (s : Side), narrow K → ∀ N : Set ℝ, volume N = 0 →
  ∀ᵐ h ∂s.rootLaw K, ∃ x : ℝ, x ∉ N ∧ coverOut Complex.I (footOf s (rootBanks K s Complex.I h s)) = realPt x

/-! ### The fusion -/

/-- **Almost no boundary point goes to the boundary of the half-plane.** -/
def ShoreStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, volume {x : ℝ | Fusion.chart (fusedAt K w g u) (realPt x) ∉ half} = 0

/-- **The part of 57.2 which is used**: the lifted geometry of the two root words, seen from `i`. -/
def RootLift : Prop := ∀ (K : ℝ) (s : Side), narrow K → N56_9Fin.liftedGeometry K (s.rootWord K) Complex.I

theorem rootLift_of (h : N57_2Fin.Statement) : RootLift := fun K s hK => by
  have hI : (-Complex.I⁻¹) = Complex.I := by rw [Complex.inv_I, neg_neg]
  have h1 := ((h K hK).1 s (-Complex.I⁻¹) (by rw [hI]; show (0:ℝ) < Complex.I.im; simp)).1.1.1
  rwa [hI, hI] at h1

/-- **The image of the foot is measurable.** -/
def MeasStep : Prop := Open35_3 → RootLift → N63_7Fin.Goal → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  NullMeasurableSet {g | intrinsicMap (fusedAt K w g u) (foot (fusedAt K w g u)) ∈ half} (w.field K)

/-! ### The arrival -/

/-- The arrival whose completed curve is the bank `e`. -/
abbrev arr (K : ℝ) (s e : Side) (g : HField) : Arrival := outwardArrival K (s.rootWord K) Complex.I (e.θ + π) g

/-- The chord `j` in the slit. -/
abbrev slitChord (a : Arrival) (j : ℕ) : Curve := N62_7Fin.inSlit N43_3Fin.flip N47_2Fin.jointGraph a j

/-- What is used about the arrival `a` of the bank `Z`. -/
structure Known (K : ℝ) (s e : Side) (a : Arrival) (Z : Curve) : Prop where
  slit : Slit a.stem a.z a.x a.port a.seam
  lift : ∃ T, LogLift a.z a.stem T
  arm : Arm Z
  proj : ContinuousOn (fun t => coverOut (-a.z⁻¹) (Z.run t)) (Icc 0 1)
  once : ∀ t ∈ Ioo (0 : ℝ) 1, coverOut (-a.z⁻¹) (Z.run t) ≠ pole
  start : ∀ j ≤ a.turns, (slitChord a j).start = pt 0
  finish : ∀ j ≤ a.turns, (slitChord a j).finish = if j < a.turns then realPt (-a.width) else pole
  sub : ∀ j ≤ a.turns, (slitChord a j).trace ⊆ closure half
  seam : ∀ j ≤ a.turns, realPt (nearEnd a) ∉ (slitChord a j).trace
  comp : Z.map (coverOut (-a.z⁻¹)) = N62_7Fin.completed N43_3Fin.flip N47_2Fin.jointGraph a
  same : a.chosen = s → e = s ∧ a.turns = 0
  high : 6 ≤ K → a.turns = 0 ∧ (e = s → a.chosen = s)

/-- **The arrival is known**, almost surely. -/
def KnownStep : Prop := Open35_3 → RootLift → N63_7Fin.Goal → ∀ (K : ℝ) (s e : Side), narrow K →
  ∀ᵐ g ∂JR K s, Known K s e (arr K s e g) (geometricBanks K (s.rootWord K) Complex.I g e)

/-- No contact at the far corner or beyond it. -/
def FarClear (a : Arrival) (c : Curve) : Prop := ∀ y ≤ -a.width, realPt y ∉ c.trace

/-- The first contact beyond the far corner has its place off `N`. -/
def FarHit (a : Arrival) (c : Curve) (N : Set ℝ) : Prop := ∃ y < -a.width, realPt y ∈ c.trace ∧ (∀ y' ≤ -a.width, realPt y' ∈ c.trace → y' ≤ y) ∧
  ∃ x : ℝ, x ∉ N ∧ a.place a.chosen (realPt y) = realPt x

/-- No contact on the side `t`. -/
def ClearOn (t : Side) (Z : Curve) : Prop := ∀ v : ℝ, 0 < t.sign*v → realPt v ∉ Z.trace

/-- A contact on the side `s`, and the image of the foot is off `N`. -/
def HitOff (s : Side) (N : Set ℝ) (Z : Curve) : Prop :=
  (∃ v : ℝ, 0 < s.sign*v ∧ realPt v ∈ Z.trace) ∧ coverOut Complex.I (footOf s Z) ∈ realPt '' Nᶜ

/-- What the last chord gives for the bank `Z`. -/
structure Last (K : ℝ) (s e : Side) (N : Set ℝ) (a : Arrival) (Z : Curve) : Prop where
  opp : e = s.opp → ClearOn s Z
  high : 6 ≤ K → e = s → ClearOn s.opp Z
  own : e = s → a.chosen = s.opp → HitOff s N Z
  tip : a.x ∉ N

/-- **The last chord**, almost surely. -/
def LastStep : Prop := Open35_3 → RootLift → N63_7Fin.Goal → ∀ (K : ℝ) (s e : Side), narrow K → ∀ N : Set ℝ, MeasurableSet N →
  volume N = 0 → ∀ᵐ g ∂JR K s, Last K s e N (arr K s e g) (geometricBanks K (s.rootWord K) Complex.I g e)

/-- **The contacts in the cover**, read from the last chord `c`. The chosen corner has the sign `σ`. -/
structure Located (a : Arrival) (Z c : Curve) : Prop where
  far : ∀ v : ℝ, a.chosen.sign*v < 0 → realPt v ∈ Z.trace → a.chosen.sign*coverLap v ∈ Ioo 0 1 ∧
    ∃ y ≤ -a.width, realPt y ∈ c.trace
  back : ∃ β : ℝ → ℝ, StrictMonoOn (fun y => a.chosen.sign*β y) (Iic (-a.width)) ∧ ∀ y ≤ -a.width, a.chosen.sign*β y < 0 ∧
    coverOut (-a.z⁻¹) (realPt (β y)) = a.place a.chosen (realPt y) ∧ (realPt y ∈ c.trace ↔ realPt (β y) ∈ Z.trace) ∧
      ∀ v : ℝ, a.chosen.sign*v < 0 → realPt v ∈ Z.trace → ∃ y ≤ -a.width, v = β y
  near : a.turns = 0 → ∀ v : ℝ, 0 < a.chosen.sign*v → realPt v ∈ Z.trace → a.chosen.sign*coverLap v ∈ Ioo (-1) 0
  tip : a.turns = 0 → ∃ v₀ : ℝ, 0 < a.chosen.sign*v₀ ∧ realPt v₀ ∈ Z.trace ∧ coverOut (-a.z⁻¹) (realPt v₀) = realPt a.x ∧
    ∀ v : ℝ, 0 < a.chosen.sign*v → realPt v ∈ Z.trace → |v₀| ≤ |v|

/-- **The lift of the completed curve** (deterministic). -/
def LiftStep : Prop := ∀ (K : ℝ) (s e : Side) (a : Arrival) (Z : Curve), Known K s e a Z → Located a Z (slitChord a a.turns)

end IGBlueprint.Lib.N64_4Fin

import IGBlueprint.S53DualData
import IGBlueprint.Lib.N53_4FinDefs
import IGBlueprint.Lib.N46_3FinAsm
import IGBlueprint.Lib.N46_3FinRng
import IGBlueprint.Lib.N48_6Fin

/-!
# Node 53.5: whole conical duality and range: the statement and its steps

`Shared53_5` is the statement of the node in the wording of the shared main. The only difference below it is `HeldRay.change`, which reads
the radial path from `jointDisk` there; it is seen only by `dense`, `strictRanges`, `strictPhysical`, whose copies with that text are
`N40_2Rep.dense`, `N42_4Fin.strictRanges`, `N42_4Fin.strictPhysical`.

Inputs: the first clause of 46.3 (`N46_3Fin.Stm46_3`), the last two clauses of 53.4 (`N53_4Fin.Shared53_4`), and 42.4
(`N42_4Fin.Stm42_4`), which gives the ranges in both regimes. The first clause of 53.4 and all of 48.6 are proved from this.

The steps; each of them stands alone:
* `KerStep`: from eight on, the conditional law of the field given the walls is the one of the one critical chord (second clause of 46.1).
* `FrontStep`: from eight on, the chord of the strip runs between the walls and visits each of them backwards.
* `TraceStep`: the law of the projected and inverted path, from the entrance.
* `BoundStep` (deterministic): all other components of the complement are bounded.
* `WallStep`: the two lines are distinct, and at the smallest force their projections are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_5Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (conicalConclusion)

/-! ### The statement -/

/-- The statement of node 53.5 on the shared main. -/
def Shared53_5 : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → conicalConclusion K p

/-! ### The steps -/

/-- **Step 1. The kernel from eight on.** -/
def KerStep : Prop := ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K →
  Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p) (highChordKernel K p)

/-- **Step 2. The chord between the walls.** -/
def FrontStep : Prop := ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K →
  ∀ᵐ x ∂wpField p.r, sectorFrontiers p (sectorWalls p x.rep) (highStrip K p x.rep)

/-- **Step 3. The law of the projection.** -/
def TraceStep : Prop := ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → inwardGraph K p (highStrip K p) → conicalTraceLaw K p (highStrip K p)

/-- **Step 4. The other components.** -/
def BoundStep : Prop := ∀ (K : ℝ) (p : Seed) (d : Walls) (X : Curve), sectorShape K p d → sectorFrontiers p d X →
  (8 ≤ K → X.trace = packedSector p d) →
  ∀ A, IsComp X.onLogᶜ A → A ≠ (wallLines p d).1.below → A ≠ (wallLines p d).2.above → Bornology.IsBounded A

/-- **Step 5. The two lines.** -/
def WallStep : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → ∀ᵐ x ∂wpField p.r,
  let b := wallLines p (sectorWalls p x.rep)
  b.1.packedLine ≠ b.2.packedLine ∧ (p.r = period p.q/2 → b.1.packedLine.map expPacked = b.2.packedLine.map expPacked)

/-- **The assembly.** -/
theorem n53_5_of_steps (s1 : KerStep) (s2 : FrontStep) (s3 : TraceStep) (s4 : BoundStep) (s5 : WallStep)
    (h42 : N42_4Fin.Stm42_4) (h46 : ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → inwardGraph K p (highStrip K p))
    (h53 : ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → inwardGraph K p (lowStrip K p) ∧ conicalTraceLaw K p (lowStrip K p)) :
    Shared53_5 := by
  intro K p hp
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  have hD : ∃ D : PlaneDictionary, N40_2Rep.dense D p rationalAngles := ⟨_, N40_2Rep.rational_dense p hq _⟩
  rcases lt_or_ge K 8 with hK | hK
  · have hn : narrow K := ⟨hp.1, hK⟩
    have e : conicalPath K p = lowStrip K p := funext fun h => ite_eq_left hK
    obtain ⟨a1, a2⟩ := h53 K p hn hp
    unfold conicalConclusion
    rw [e]
    refine ⟨a1, a2, fun _ => N48_6Fin.n48_6_low hn hp, fun h => absurd h (not_le.2 hK), hD, fun D hd => ?_⟩
    have a3 := (N48_6Fin.n48_6_low hn hp).2.2
    filter_upwards [a3, (N48_6Fin.n48_6_of_word h42 K p hn hp).2 D hd, s5 K p hp] with x b1 b2 b3
    have b4 := (b1 0).1
    simp only [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at b4
    exact ⟨b4.1, b4.2.1, s4 K p _ _ b4.1 b4.2.1 fun h => absurd h (not_le.2 hK), b2.1, b2.2.2, b3⟩
  · have e : conicalPath K p = highStrip K p := funext fun h => ite_eq_right (not_lt.2 hK)
    have a1 := h46 K p hK hp
    unfold conicalConclusion
    rw [e]
    refine ⟨a1, s3 K p hK hp a1, fun h => absurd h (not_lt.2 hK), fun _ => s1 K p hK hp, hD, fun D hd => ?_⟩
    filter_upwards [N46_3Fin.one_ae hp, s2 K p hK hp, N46_3Fin.rangeStep h42 K p hK hp D hd, s5 K p hp] with x b1 b2 b3 b4
    exact ⟨b1.shape, b2, s4 K p _ _ b1.shape b2 fun _ => b3.1, b3.2.2.1, b3.2.2.2, b4⟩

end IGBlueprint.Lib.N53_5Fin

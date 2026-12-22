import IGBlueprint.OccupiedStrip
import IGBlueprint.RegularPair
import IGBlueprint.Lib.N29_8NameEvent
import IGBlueprint.Lib.N34_3_LensShift

/-! Node 46.1, piece 11 (readout): the decoder. The codes of the past are read from the sampled
arms: the past is the side of the two packed arms which does not contain the other end. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N29_8 IGBlueprint.Lib.N34_3

/-! ### The decoder -/

def armPts (u : ℂ) (s : ℚ → Option Curve) (i : ℚ × ℚ) : ℂ :=
  (s i.1).elim (packedC u) (fun c => packedC (value (c.run i.2)))

def readPts (u : ℂ) (m : RegularPair) : (ℚ × ℚ) ⊕ (ℚ × ℚ) → ℂ :=
  Sum.elim (armPts u m.1.1) (armPts u m.2.1)

def nth (n : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ n

def missPts {ι : Type} (w : ι → ℂ) (b : ℕ × ℕ) : Prop :=
  ∀ i, 1/((b.2 : ℝ)+1) ≤ dist (w i) (nth b.1)

def insidePts {ι : Type} (w : ι → ℂ) (n : ℕ) : Prop :=
  nth n ∉ closure (range w) ∧ ¬ ballChain (missPts w) (-1) (nth n)

def least (M : ℕ → Prop) (c : ℕ → ℝ) : ℝ := sInf {r | ∃ n, M n ∧ r = c n}

def missImage (M : ℕ → Prop) (b : ℕ × ℕ) : Prop :=
  ∀ n, M n → 1/((b.2 : ℝ)+1) ≤ dist (value (expPacked (pt (nth n)))) (nth b.1)

def codes (M : ℕ → Prop) : (Sph → ℝ) × (Sph → ℝ) × (Sph → ℝ) :=
  (fun z => least M (fun n => sdist z (pt (nth n))),
   fun z => least M (fun n => sdist z (expPacked (pt (nth n)))),
   fun z => least (fun n => ¬ ballChain (missImage M) 0 (nth n)) (fun n => sdist z (pt (nth n))))

def decode (u : ℂ) (m : RegularPair) := codes (insidePts (readPts u m))

theorem missPts_iff {ι : Type} (w : ι → ℂ) (b : ℕ × ℕ) :
    missPts w b ↔ ratBall b ⊆ (closure (range w))ᶜ := by
  unfold missPts ratBall
  rw [subset_compl_iff_disjoint_right]
  constructor
  · intro h
    refine Disjoint.closure_right ?_ isOpen_ball
    rw [Set.disjoint_right]
    rintro _ ⟨i, rfl⟩ hi
    exact (h i).not_gt (mem_ball.1 hi)
  · intro h i
    by_contra hi
    exact Set.disjoint_left.1 h (mem_ball.2 (not_le.1 hi)) (subset_closure ⟨i, rfl⟩)

end IGBlueprint.Lib.N46_1

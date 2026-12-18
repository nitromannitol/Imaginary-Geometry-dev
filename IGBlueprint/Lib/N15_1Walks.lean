import IGBlueprint.CounterBands
import InteractingSLE.Frozen.Spec.IsCenteredCounterflowDriver_boundaryWalks_frontiers
import InteractingSLE.Frozen.Spec.IsCenteredCounterflowDriver_boundaryWalks_outerBoundaries

/-!
# Node 15.1 (C): the walks of `FrontierCase` from IG I, Theorem 1.4

The setting of `FrontierCase K` (`K > 4`) is the setting of IG I, Theorem 1.4 at `κ = dual K`.

* `walk_right`, `walk_left`: `boundaryWalkSet` is Leo's physical set of the boundary walk spec.
* `walks_in_range`: almost surely each walk lies in the completed counterflow range, and the range
  misses the region on the outer side of each walk (`boundaryWalks_frontiers`, any boundary data).
* `walks_outer`: when the range meets the line in a set with empty interior, each walk is one
  complete flow line together with `0`, and is the frontier of the range on its side
  (`boundaryWalks_outerBoundaries`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

theorem dual_pos {K : ℝ} (hK : 4 < K) : 0 < dual K := by
  unfold dual; exact div_pos (by norm_num) (by linarith)

theorem dual_lt_four {K : ℝ} (hK : 4 < K) : dual K < 4 := by
  unfold dual; rw [div_lt_iff₀ (by linarith)]; linarith

theorem walk_right {Ω : Type} (k : ℝ) (b : Steps) (E : History Ω) (ω : Ω) :
    boundaryWalkSet k b E .right ω =
      InteractingSLE.ExplState.physSet k b.value b.changes
        (InteractingSLE.boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true)
        (fun i => E (InteractingSLE.boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true) i ω) := by
  have e : -Side.right.sign * Real.pi / 2 = -(Real.pi / 2) := by simp [Side.sign]; ring
  simp only [boundaryWalkSet, e]
  rfl

theorem walk_left {Ω : Type} (k : ℝ) (b : Steps) (E : History Ω) (ω : Ω) :
    boundaryWalkSet k b E .left ω =
      InteractingSLE.ExplState.physSet k b.value b.changes
        (InteractingSLE.boundaryWalkSpec b.value b.changes (Real.pi / 2) false)
        (fun i => E (InteractingSLE.boundaryWalkSpec b.value b.changes (Real.pi / 2) false) i ω) := by
  have e : -Side.left.sign * Real.pi / 2 = Real.pi / 2 := by simp [Side.sign]
  simp only [boundaryWalkSet, e]
  rfl

/-- **The walks lie in the counterflow range, which misses their outer sides** (IG I, Theorem 1.4;
no assumption on boundary filling). -/
theorem walks_in_range {K : ℝ} (hK : 4 < K) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
    (X : Ω → Stage) (E : History Ω) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hcf : InteractingSLE.IsCenteredCounterflowDriver (dual K) P h
      (fun t ω => (X ω).W t) (fun ω => (X ω).life))
    (hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated)
    (hE : IGHistories (dual K) b P h E) :
    ∀ᵐ ω ∂P,
      let Kr := InteractingSLE.counterflowCompletedRange (fun t => (X ω).W t)
      (boundaryWalkSet (dual K) b E .right ω ⊆ Kr ∧
        Kr ∩ InteractingSLE.rightSideOf (boundaryWalkSet (dual K) b E .right ω) = ∅) ∧
      (boundaryWalkSet (dual K) b E .left ω ⊆ Kr ∧
        Kr ∩ InteractingSLE.leftSideOf (boundaryWalkSet (dual K) b E .left ω) = ∅) := by
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := by filter_upwards [hlife] with ω h using h.1
  filter_upwards [InteractingSLE.IsCenteredCounterflowDriver.boundaryWalks_frontiers
    (dual_pos hK) (dual_lt_four hK) b.value b.changes hb hgff hcf hζ E
    (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2)] with ω hω
  rw [walk_right, walk_left]
  exact ⟨hω.1, hω.2.1⟩

/-- **Without boundary filling the walks are single flow lines and the two frontiers**
(IG I, Theorem 1.4, p. 22). -/
theorem walks_outer {K : ℝ} (hK : 4 < K) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
    (X : Ω → Stage) (E : History Ω) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hcf : InteractingSLE.IsCenteredCounterflowDriver (dual K) P h
      (fun t ω => (X ω).W t) (fun ω => (X ω).life))
    (hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated)
    (hE : IGHistories (dual K) b P h E) :
    ∀ᵐ ω ∂P,
      let Kr := InteractingSLE.counterflowCompletedRange (fun t => (X ω).W t)
      interior (((↑) : ℝ → ℂ) ⁻¹' Kr) = ∅ →
        boundaryWalkSet (dual K) b E .right ω = {0} ∪ InteractingSLE.Chart.id.tipSet
          (E (InteractingSLE.boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true) 0 ω).1 ⊤ ∧
        boundaryWalkSet (dual K) b E .left ω = {0} ∪ InteractingSLE.Chart.id.tipSet
          (E (InteractingSLE.boundaryWalkSpec b.value b.changes (Real.pi / 2) false) 0 ω).1 ⊤ ∧
        boundaryWalkSet (dual K) b E .right ω = frontier (InteractingSLE.rightSideOf Kr) ∩ Kr ∧
        boundaryWalkSet (dual K) b E .left ω = frontier (InteractingSLE.leftSideOf Kr) ∩ Kr := by
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := by filter_upwards [hlife] with ω h using h.1
  filter_upwards [InteractingSLE.IsCenteredCounterflowDriver.boundaryWalks_outerBoundaries
    (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _ hcf hζ E
    (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2)] with ω hω
  intro Kr hint
  rw [walk_right, walk_left]
  obtain ⟨_, ⟨hR, hL⟩, ⟨hR', hL'⟩, _⟩ := hω hint
  exact ⟨hR, hL, hR', hL'⟩

end IGBlueprint.Lib.N15_1

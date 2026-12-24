import IGBlueprint.Lib.N27_1_KeyDefs
import IGBlueprint.Lib.N3_2ChartGraph

/-! 27.1: maps of the half plane into the key region form a Borel set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N3_2

def keyRegion (u : BankKey) : Set ℂ := {z | -1 < z.im ∧ u.1 z ≠ 0}

theorem RegionSet :
    MeasurableSet {x : BankKey × UpperMap | MapsTo (upperVal x.2) IGBlueprint.H (keyRegion x.1)} := by
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have : LocallyCompactSpace IGBlueprint.H := hH.locallyCompactSpace
  have e : {x : BankKey × UpperMap | MapsTo (upperVal x.2) IGBlueprint.H (keyRegion x.1)} =
      {x : BankKey × UpperMap | ∀ y : IGBlueprint.H, x.2 y ∈ keyRegion x.1} := by
    ext x
    constructor
    · intro h y
      have h1 := h y.2
      rwa [upperVal, dif_pos y.2] at h1
    · intro h z hz
      rw [upperVal, dif_pos hz]
      exact h ⟨z, hz⟩
  rw [e]
  refine N3_2.all_open (p := fun (x : BankKey × UpperMap) (y : IGBlueprint.H) =>
    x.2 y ∈ keyRegion x.1) ?_
  have hv : Continuous (fun z : (BankKey × UpperMap) × IGBlueprint.H => z.1.2 z.2) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hk : Continuous (fun z : (BankKey × UpperMap) × IGBlueprint.H => z.1.1.1 (z.1.2 z.2)) :=
    continuous_eval.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk hv)
  exact (isOpen_lt continuous_const (Complex.continuous_im.comp hv)).inter
    (isOpen_ne_fun hk continuous_const)

end IGBlueprint.Lib.N27_1

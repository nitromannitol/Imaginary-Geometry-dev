import IGBlueprint.Lib.N79_1FogTxt

/-!
# Node 79.1, second line: the two parts of `ForeRunStep`

The field of the disc and the plane field `k.rep` agree up to a function which is known up to whole turns. `whole p k i` counts the turns between the lift `i` of
the first line and its chart at the capacity time 1.

* `ForeHeightStep`: the field of the disc is the plane field in the chart, with the constant of the lift of the FIRST line which fits `k.rep`.
* `ForeCoverStep`: no field of the disc. The lift of the SECOND line which fits `k.rep + d`, against the argument of the path in the disc: the second line leaves the
  stub on the sheet next to the first one (29.2).

`N79_1ForTop` proves `ForeRunStep` from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1For

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N23_1

/-- The whole turns between the lift `i` of the first line and the chart of its record at the capacity time 1. -/
def whole (p : PairParameters) (k : Smp p) (i : ℤ) : ℝ := i + ((one p k).U 1 - fracTurn ((one p k).U 1)) / (2 * π)

/-- **Open part 1: the constant of the field of the disc.** -/
def ForeHeightStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial) (φ : Smp p → DiskField), Measurable Y → Measurable φ →
    (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) → (∀ᵐ k ∂wpField (ps p).r, Matches p v k (φ k)) →
    (∀ t : ℝ≥0, JointAt p.q (cst p) (fore p v) ((wpField (ps p).r).map (trip p Y φ)) t) →
    ∀ᵐ k ∂wpField (ps p).r, ∀ i : ℤ, ((one p k).addIndex i).aligned (ps p) k.rep →
      restrictField punctured (φ k) = pullAdd punctured (chart p v k)
        (fun u => p.d - (one p k).chartTerm (ps p) 1 (chart p v k u) + (rot p v k / (2 * π) - whole p k i) * (ps p).r) k.rep

/-- The logarithm of `z * j(z) / e` outside the stub, zero at infinity; `j` is the inverse of the chart of the stub before the turn. -/
def outLog (p : PairParameters) (k : Smp p) : ℂ → ℂ := (one p k).extLog 1 fun x => x * (one p k).jCoord 1 x / Real.exp 1

/-- **Open part 2: the sheet of the second line.** -/
def ForeCoverStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) →
    ∀ᵐ k ∂wpField (ps p).r, ∀ i j : ℤ, ((one p k).addIndex i).aligned (ps p) k.rep → ((two p k).addIndex j).aligned (ps p) (shift k.rep p.d) →
      ∀ T : ℝ≥0 → ℝ, ContinuousOn T (Ioi 0) → StrictMonoOn T (Ioi 0) →
        (∀ t : ℝ≥0, 0 < t → radialTip (Y k).W t ∈ D \ {0} → chart p v k (radialTip (Y k).W t) = (two p k).η (T t)) →
        ∀ t : ℝ≥0, 0 < t → radialTip (Y k).W t ∈ D \ {0} →
          (Ray.logPath ⊤ ((two p k).addIndex j).sequence (T t)).im =
            (outLog p k (chart p v k (radialTip (Y k).W t))).im - ((radialCoverTip (Y k).W t).re + rot p v k) + 2 * π * whole p k i

end IGBlueprint.Lib.N79_1For

import IGBlueprint.S43KernelData
import IGBlueprint.Lib.N27_1Q12
import IGBlueprint.Lib.N27_1Q4Ker
import IGBlueprint.Lib.N28_4FinWin
import IGBlueprint.Lib.N43_2FinCls
import IGBlueprint.Lib.N43_3FinWord

/-!
# Node 43.6: the steps

Node 43.6 needs neither 43.3 nor the mirrored field: the successful landings are first landings on the matching shore, and there
`ArmInput.arm` is the first arc. So the frozen text is right although it mentions `flipField`.

* `TrialStep`: over the constant height `d.sign * (5 - k + ρ) * lam k`, `ρ` in the landing window, the ray from `i` lands inside
  the disc of radius 2 with positive probability (27.1 is the case `ρ = k - 4`);
* `CodesStep`: the ray of the field in the half-plane, seen in rational windows, has the exit laws `rayKer`;
* `SeeStep` (deterministic): a ray which sees a landing ray at the scale of its seed lands near its seed;
* `DenseStep`: over an interval with such a height, seeds of any dense list land in the interval.

`DenseStep` follows from the first three (`N43_6FinDense.lean`), and the node from `DenseStep` (`N43_6Fin.lean`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Lands Sees)
open IGBlueprint.Lib.N28_2Fin (Fine encR)
open IGBlueprint.Lib.N22_1Fin (Good rayCode)
open IGBlueprint.Lib.N28_4Fin (cw)
open IGBlueprint.Lib.N27_1Q4 (rayKer)

/-- The height of the wall for which the trial has the force `ρ`. -/
def wallH (k : ℝ) (d : Side) (ρ : ℝ) : ℝ := d.sign * ((5 - k + ρ) * lam k)

/-- **A first landing has positive probability**, at every height in the landing window. -/
def TrialStep : Prop :=
  ∀ (k ρ : ℝ) (d : Side), flowing k → ρ ∈ Ioo (crit k) (avoid k) →
    ∃ S : Set Ray, AnalyticSet (encR '' S) ∧ (∀ g ∈ S, Fine (around hWin Complex.I) g ∧ Lands k d univ g) ∧
      0 < maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => wallH k d ρ) {x | x.1 ∈ S}

/-- **The exit laws of the ray of the field.** -/
def CodesStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ) (hp : (Seed.flow k 0 0).good), flowing k → b.valid → z ∈ H →
    ∀ᵐ u ∂b.law, Fine (around hWin z) (halfRay k θ b z u) ∧ (∀ n, halfRay k θ b z u n ∈ Good) ∧
      ∀ a c, (0 : ℂ) ∈ points (cw a) → IsConnected (points (cw a)) → insideCompactly (cw a) (cw c) →
        (∀ w ∈ closure (points (cw c)), w + z ∈ points hWin) →
        Measure.dirac (rayCode (Ray.stop (around hWin z) (cw a) (halfRay k θ b z u))) =
          rayKer hp (cw a) (cw c) (moveField (cw c) z (θ * chi k) u)

/-- **A ray which sees a landing ray lands near its seed** (deterministic). -/
def SeeStep : Prop :=
  ∀ (k θ : ℝ) (d : Side) (x₀ : ℝ) (w z : ℂ) (g' g : Ray), flowing k → w ∈ H → z ∈ H → Fine (around hWin Complex.I) g' →
    Lands k d univ g' → Fine (around hWin z) g →
    Sees k hWin z θ (hCap 2) (fun v => ((w.im : ℂ) * v + (w.re : ℂ)) + (x₀ : ℂ)) (fun _ => 0) g' g →
    ∃ x : ℝ, |x - x₀| ≤ |w.re| + 2 * w.im ∧ Ray.lands hWin z g (realPt x)

/-- **Landings of a dense list** in an interval of constant height. -/
def DenseStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (d : Side) (ρ p q : ℝ) (z : ℕ → ℂ), flowing k → b.valid → ρ ∈ Ioo (crit k) (avoid k) →
    p < q → Disjoint (Ioo p q) (b.changes : Set ℝ) → (∀ x ∈ Ioo p q, b.value x + θ * chi k = wallH k d ρ) →
    denseList hWin z → ∀ᵐ h ∂b.law, ∃ i, ∃ x ∈ Ioo p q, Ray.lands hWin (z i) (halfRay k θ b (z i) h) (realPt x)

end IGBlueprint.Lib.N43_6Fin

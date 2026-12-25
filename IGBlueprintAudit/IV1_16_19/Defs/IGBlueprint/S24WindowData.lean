import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.DiskWindow

/-! Copies from `IGBlueprint/S24WindowData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Shrinking transverse averages. The n-th test only needs to be
supported in the cap for all sufficiently large n. -/
def smoothReal (f : ℝ → ℝ) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

def bumpIn (A : Set ℝ) :=
  Classical.epsilon fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧
    tsupport f ⊆ A ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1

def bankTest (U : Window) (ψ : ℝ → ℝ) (n : ℕ) :=
  let d := (2 : ℝ)^n
  asTest U (fun z => ψ z.re * d * bumpIn (Ioo (1/2) 1) (d*z.im))

namespace Opening

def interval (o : Opening) :=
  let δ := Classical.epsilon fun d : ℝ => 0 < d ∧
    ∀ y ∈ Icc (o.x-d) (o.x+d), |y| ∈ Ioo (3*o.R/2) (2*o.R) ∧ y ∉ o.word.marks
  Ioo (o.x-δ) (o.x+δ)

def reads (o : Opening) (q : ℝ) (h : Fld (hCap (2*o.R))) :=
  Tendsto (fun n => h (bankTest _ (bumpIn o.interval) n)) atTop (𝓝 (o.word.heights q o.x))

end Opening

end IGBlueprint

end

end

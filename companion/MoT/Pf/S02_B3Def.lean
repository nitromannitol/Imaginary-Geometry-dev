import MoT.LevBasic

/-!
# Section 2, piece B3: the definitions (the stable subordinator as a Poisson sum,
  and its closed range)

The words of the statements of 2.B3: the jump measure, the intensity on (label, size),
  the sum `T_v` of the sizes
of the atoms with label at most `v`, and the closure of the range of `v ↦ T_v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter MoT.Lev
open scoped NNReal ENNReal Topology

namespace MoT.Pf.S02_B3

/-- The jump measure `β/Γ(1-β) x^{-1-β} dx` on `(0,∞)`. -/
def stableJumps (β : ℝ) : Measure ℝ≥0 :=
  leb.withDensity fun x => ENNReal.ofReal (β / Real.Gamma (1 - β) * (x : ℝ) ^ (-1 - β))

/-- The intensity `dv ⊗ β/Γ(1-β) x^{-1-β} dx` on (label, size). -/
def stableInt (β : ℝ) : Measure (ℝ≥0 × ℝ≥0) := leb.prod (stableJumps β)

/-- `T_v`: the sum of the sizes of the atoms of `m` with label at most `v`. -/
def subT (m : Measure (ℝ≥0 × ℝ≥0)) (v : ℝ≥0) : ℝ≥0 := (∫⁻ p in Iic v ×ˢ univ,
  (p.2 : ℝ≥0∞) ∂m).toNNReal

/-- The closed range of `v ↦ subT m v`. -/
def subRange (m : Measure (ℝ≥0 × ℝ≥0)) : Set ℝ≥0 := closure (Set.range (subT m))

end MoT.Pf.S02_B3

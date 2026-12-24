import IGBlueprint.Lib.N79_2KernelShift

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

/-! The words of x2's root 7af860d908f9, copied by script. -/
def refC (p : PairParameters) : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2

def turn (n : ℤ) : ℝ := n * (2 * π)

def shiftRadial (n : ℤ) (r : Radial) : Radial :=
  ⟨fun t => r.W t + turn n, fun i t => if i = 0 then r.V i t + turn n else r.V i t, r.life⟩

def shiftPair (p : PairParameters) (n : ℤ) (y : DiskPair) : DiskPair :=
  (shiftRadial n y.1, shift y.2 (-(turn n * (1 + p.ρ / 2) / Real.sqrt p.q)))

def KernelShift (p : PairParameters) : Prop :=
  ∃ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L ∧
    ∀ w v : ℝ, (CircleWord.reciprocal w v p.ρ).ordered → ∀ n : ℤ,
      L (CircleWord.reciprocal (w + turn n) (v + turn n) p.ρ) =
        (L (CircleWord.reciprocal w v p.ρ)).map (shiftPair p n)

theorem kernel_shift_root (p : PairParameters) (hp : p.good) : KernelShift p :=
  IGBlueprint.Lib.N79_2KernelShift.kernel_shift p hp

#print axioms kernel_shift_root

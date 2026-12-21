import IGBlueprint.Lib.N26_2Calc

/-! The weak bank equation can be stated with the actual Cameron–Martin
Laplacian tests. Reuse the general removable-access reflection theorem
without introducing another odd-extension definition. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Laplacian
open IGBlueprint QuantumZipper LQGMetric
open scoped N25Bank Distributions

namespace IGBlueprint.Lib.N25_5BankWeyl

/-- The existing odd extension through the real bank. -/
abbrev oddBank := N26_2.oddExt

theorem oddBank_star (g : ℂ → ℝ) (z : ℂ) : oddBank g (star z) = -oddBank g z :=
  N26_2.oddExt_conj g z

/-- Specialize the general weak-reflection theorem to the normalized
Cameron–Martin Laplacian tests. -/
theorem oddAcross_of_weak {r : ℝ} {g : ℂ → ℝ}
    (hg : Harmonic (halfDisk r) g)
    (hi : LocallyIntegrableOn (oddBank g) (ball (0 : ℂ) r))
    (hw : ∀ f : MarkovZB.zsSub (ball (0 : ℂ) r),
      ∫ z, oddBank g z * MarkovHarm.cmTestOn (U := ⟨ball (0 : ℂ) r,isOpen_ball⟩) f z = 0) :
    OddAcrossHyp[r, g] := by
  refine (N26_2.removable_of_weak hg hi ?_).1
  intro φ hφ
  have hh := hw ⟨φ,hφ⟩
  change (∫ z, oddBank g z * (-(2*Real.pi)⁻¹ * Δ φ z)) = 0 at hh
  have he : (fun z => oddBank g z * (-(2*Real.pi)⁻¹ * Δ φ z)) =
      fun z => -(2*Real.pi)⁻¹ * (Δ φ z * oddBank g z) := by
    funext z
    ring
  rw [he,integral_const_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (inv_ne_zero (by positivity)))

end IGBlueprint.Lib.N25_5BankWeyl

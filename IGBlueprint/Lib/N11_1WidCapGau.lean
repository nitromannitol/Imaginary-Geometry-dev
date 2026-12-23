import IGBlueprint.Lib.N11_1FinCapGau
import IGBlueprint.Lib.N11_1WidPt
import IGBlueprint.Lib.N11_1WidObs

/-! # Node 11.1 for wider gates, `CapDensity`: the Gaussian part

The pairings of the field of a word with tests of a domain `D`, moved to the half-plane. Their limits, and
the splitting of the characteristic function when the remainder is orthogonal to the tests in `V`. -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Filter
open Topology
open Set
open TopologicalSpace
open Function
open LQGMetric
open QuantumZipper
open QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open QuantumZipper.Thm11Asm (covVec)
open InteractingSLE.LocalSets
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row slab)
open scoped RealInnerProductSpace ENNReal NNReal

namespace IGBlueprint.Lib.Wid.N11_1FinCap

open IGBlueprint.Lib.N11_1FinCap

variable [Tall]

open IGBlueprint

/-! ### The families of pairings -/

theorem reads_row (n : ℕ) : Reads (fun (c : Fin n → Test slab) (y : Row n) => ∑ i, y i (c i)) where
  gen := by
    classical
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i => ?_
      show MeasurableSpace.comap (fun y : Row n => y i) (MeasurableSpace.comap
        (fun (h : Fld slab) (φ : Test slab) => h φ) MeasurableSpace.pi) ≤ _
      rw [MeasurableSpace.comap_comp]
      have e : ((fun (h : Fld slab) (φ : Test slab) => h φ) ∘ fun y : Row n => y i) =
          (fun (f : (Fin n → Test slab) → ℝ) (φ : Test slab) => f (Pi.single i φ)) ∘
            fun (y : Row n) (c : Fin n → Test slab) => ∑ i, y i (c i) := by
        funext y φ
        show y i φ = ∑ j, y j ((Pi.single i φ : Fin n → Test slab) j)
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
          (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_pi_iff.2 fun φ => measurable_pi_apply (Pi.single i φ)).comap_le
    · refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun c => ?_)
      exact Finset.measurable_sum _ fun i _ => (N25_2.measurable_eval (c i)).comp (measurable_pi_apply i)
  lin := fun J u => ⟨fun i => ∑ c ∈ J, u c • c i, fun y => by
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm⟩

/-! ### One domain -/

variable {D V : Set ℂ} {N : ℂ → ℂ} {k : ℝ} {w : Word}

end IGBlueprint.Lib.Wid.N11_1FinCap

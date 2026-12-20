import IGBlueprint.Lib.N30_2DyadicEstimate
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Finite average constraints are finite-codimensional in a real
Hilbert space. Combined with the dyadic estimate, this is the
Hilbert--Schmidt consequence of the mesh estimates in 30.2. -/

set_option autoImplicit false
noncomputable section

open Set BigOperators
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2FiniteTests

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A finite family of continuous linear scalar tests is annihilated on
the orthogonal complement of the span of its Riesz vectors. -/
theorem exists_test_span {m : ℕ} (f : Fin m → E →L[ℝ] ℝ) :
    ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ m ∧
      ∀ x ∈ Sᗮ, ∀ i, f i x = 0 := by
  let v (i : Fin m) := (InnerProductSpace.toDual ℝ E).symm (f i)
  let S := Submodule.span ℝ (range v)
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range v)
  refine ⟨S,inferInstance,by simpa [S,Set.finrank] using (finrank_range_le_card v (R := ℝ)),?_⟩
  intro x hx i
  rw [← InnerProductSpace.toDual_symm_apply]
  exact (S.mem_orthogonal x).1 hx (v i) (Submodule.subset_span (mem_range_self i))

/-- The finite-square-test form of the boundary estimate implies
Hilbert--Schmidt summability. No nesting of the finite sets of tests
at successive meshes is required. -/
theorem exists_uniform_sum_bound_of_tests (A : E →L[ℝ] F)
    (m : ℕ → ℕ) (f : ∀ n, Fin (m n) → E →L[ℝ] ℝ)
    {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hcount : ∀ n, (m n : ℝ) ≤ D / ((1/2 : ℝ)^n)^2)
    (hsmall : ∀ n x, (∀ i, f n i x = 0) → ‖A x‖ ≤ C*((1/2 : ℝ)^n)^2*‖x‖) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (l : ℕ) (v : Fin l → E), Orthonormal ℝ v →
      ∑ i, ‖A (v i)‖ ^ 2 ≤ M := by
  choose S hfinite hdim hz using fun n => exists_test_span (f n)
  letI (n : ℕ) : FiniteDimensional ℝ (S n) := hfinite n
  exact N30_2DyadicEstimate.exists_uniform_sum_bound A S hD hC
    (fun n => (by exact_mod_cast hdim n : (Module.finrank ℝ (S n) : ℝ) ≤ m n).trans (hcount n))
    (fun n x hx => hsmall n x (hz n x hx))

/-- A uniform bound on finite orthonormal-family sums implies actual
summability on an arbitrary orthonormal family. -/
theorem summable_sq_of_uniform {ι : Type*} {A : E →L[ℝ] F} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ (l : ℕ) (v : Fin l → E), Orthonormal ℝ v →
      ∑ i, ‖A (v i)‖ ^ 2 ≤ M) {v : ι → E} (hv : Orthonormal ℝ v) :
    Summable (fun n => ‖A (v n)‖ ^ 2) ∧ ∑' n, ‖A (v n)‖ ^ 2 ≤ M := by
  classical
  have hsum (s : Finset ι) : ∑ i ∈ s, ‖A (v i)‖ ^ 2 ≤ M := by
    let e := (Fintype.equivFin s).symm
    have hx : Orthonormal ℝ (v ∘ (fun i : Fin (Fintype.card s) => (e i : ι))) :=
      hv.comp _ (Subtype.val_injective.comp e.injective)
    have hb := h (Fintype.card s) _ hx
    rw [← Finset.sum_attach s (fun i => ‖A (v i)‖ ^ 2)]
    exact (Fintype.sum_equiv e (fun i => ‖A (v (e i))‖ ^ 2) (fun i => ‖A (v (i : ι))‖ ^ 2)
      (fun i => rfl)).symm.le.trans hb
  have hs : Summable (fun n => ‖A (v n)‖ ^ 2) := summable_of_sum_le (fun _ => sq_nonneg _) hsum
  exact ⟨hs,hs.tsum_le_of_sum_le hsum⟩

end IGBlueprint.Lib.N30_2FiniteTests

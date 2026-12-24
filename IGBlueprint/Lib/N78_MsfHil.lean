import Mathlib.MeasureTheory.Function.L2Space

/-!
# Node 78.1, the Markov step: a weak limit in `L²`

`weak_zero`: a bounded sequence in `L²` whose products with each fixed member tend to `0` has the weak limit `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Msf

/-- A bounded sequence in a Hilbert space whose products with each fixed member tend to `0` tends weakly to `0`. -/
theorem hil {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {v : ℕ → E} {R : ℝ} (hb : ∀ n, ‖v n‖ ≤ R)
    (h : ∀ i, Tendsto (fun n => inner ℝ (v i) (v n)) atTop (𝓝 0)) (x : E) : Tendsto (fun n => inner ℝ x (v n)) atTop (𝓝 0) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hb 0)
  have h1 : ∀ p ∈ Submodule.span ℝ (range v), Tendsto (fun n => inner ℝ p (v n)) atTop (𝓝 0) := fun p hp => by
    induction hp using Submodule.span_induction with
    | mem p hp => obtain ⟨i, rfl⟩ := hp; exact h i
    | zero => simp
    | add p q _ _ a b => simpa [inner_add_left] using a.add b
    | smul c p _ a => simpa [inner_smul_left] using a.const_mul c
  set M := (Submodule.span ℝ (range v)).topologicalClosure with hM
  have hvM : ∀ n, v n ∈ M := fun n => Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have h2 : ∀ p ∈ M, Tendsto (fun n => inner ℝ p (v n)) atTop (𝓝 0) := fun p hp => by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨p', hp', hd⟩ := Metric.mem_closure_iff.1 (show p ∈ closure (Submodule.span ℝ (range v) : Set E) from hp)
      (ε / (2 * (R + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h1 p' hp') (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have a1 := hN n hn
    rw [dist_zero_right, Real.norm_eq_abs] at a1 ⊢
    have a2 : inner ℝ p (v n) = inner ℝ (p - p') (v n) + inner ℝ p' (v n) := by rw [inner_sub_left]; ring
    have a3 : |inner ℝ (p - p') (v n)| ≤ ε / (2 * (R + 1)) * R := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((dist_eq_norm p p').symm.trans_le hd.le) (hb n) (norm_nonneg _) (by positivity))
    have a4 : ε / (2 * (R + 1)) * R ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    rw [a2]
    linarith [abs_add_le (inner ℝ (p - p') (v n)) (inner ℝ p' (v n))]
  have h3 := h2 (M.starProjection x) (M.starProjection_apply_mem x)
  refine h3.congr fun n => ?_
  have h4 : inner ℝ (x - M.starProjection x) (v n) = 0 := M.starProjection_inner_eq_zero x (v n) (hvM n)
  rw [inner_sub_left, sub_eq_zero] at h4
  exact h4.symm

variable {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ}

theorem inn {f g : Ξ → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂Q := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
  rw [a, b]
  simp [mul_comm]

/-- **A weak limit `0`** from the products. -/
theorem weak_zero {f : ℕ → Ξ → ℝ} {C : ℝ} (hf : ∀ n, MemLp (f n) 2 Q) (hb : ∀ n, ∫ x, f n x ^ 2 ∂Q ≤ C)
    (h : ∀ i, Tendsto (fun n => ∫ x, f i x * f n x ∂Q) atTop (𝓝 0)) {X : Ξ → ℝ} (hX : MemLp X 2 Q) :
    Tendsto (fun n => ∫ x, X x * f n x ∂Q) atTop (𝓝 0) := by
  have h1 := hil (v := fun n => (hf n).toLp (f n)) (R := √C) (fun n => ?_) (fun i => (h i).congr fun n => (inn (hf i) (hf n)).symm) (hX.toLp X)
  · exact h1.congr fun n => inn hX (hf n)
  · refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, inn]
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans_le (hb n)
    exact (sq _).symm

end IGBlueprint.Lib.N78_Msf

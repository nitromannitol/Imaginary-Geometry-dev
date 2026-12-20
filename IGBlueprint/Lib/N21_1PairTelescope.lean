import IGBlueprint.Lib.N21_1PairMesh
import IGBlueprint.Lib.N21_1PairExpectation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- Pointwise telescoping through a finite list of sampled states. -/
theorem abs_telescope_le (v : ℕ → ℝ) (N : ℕ) :
    |v N-v 0| ≤ ∑ j ∈ Finset.range N, |v (j+1)-v j| := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,show v (n+1)-v 0 = (v n-v 0)+(v (n+1)-v n) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left ih _)

/-- The stopped costs of a refining subdivision can be used in the
expectation telescope as soon as almost every sample has sufficiently
fine meshes with no premature pairwise exits. Only a uniform bound for
the sums of expectations is needed. -/
theorem integral_telescope_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f P) (hf₀ : ∀ ω, 0 ≤ f ω)
    {N : ℕ → ℕ} {C : ℕ → ℕ → Ω → ℝ}
    (hCi : ∀ n j, Integrable (C n j) P) (hC₀ : ∀ n j ω, 0 ≤ C n j ω)
    {K : ℝ} (hK : 0 ≤ K)
    (hmean : ∀ n, (∑ j ∈ Finset.range (N n), ∫ ω, C n j ω ∂P) ≤ K)
    (hmesh : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, f ω ≤ ∑ j ∈ Finset.range (N n), C n j ω) :
    (∫ ω, f ω ∂P) ≤ K := by
  let S (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (N n), C n j ω
  have hSi (n : ℕ) : Integrable (S n) P := integrable_finset_sum _ fun j _ => hCi n j
  have hS₀ (n : ℕ) (ω : Ω) : 0 ≤ S n ω :=
    Finset.sum_nonneg fun j hj => hC₀ n j ω
  let Y (n : ℕ) (ω : Ω) := ENNReal.ofReal (S n ω)
  have hYm (n : ℕ) : AEMeasurable (Y n) P := (hSi n).aemeasurable.ennreal_ofReal
  have hE (n : ℕ) : ∫⁻ ω, Y n ω ∂P ≤ ENNReal.ofReal K := by
    unfold Y
    rw [← ofReal_integral_eq_lintegral_ofReal (hSi n) (ae_of_all _ (hS₀ n))]
    apply ENNReal.ofReal_le_ofReal
    unfold S
    rw [integral_finset_sum _ (fun j _ => hCi n j)]
    exact hmean n
  have hfY : ∀ᵐ ω ∂P, ENNReal.ofReal (f ω) ≤ liminf (fun n => Y n ω) atTop := by
    filter_upwards [hmesh] with ω hw
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [hw] with n hn
    exact ENNReal.ofReal_le_ofReal hn
  have hfat : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal K :=
    (lintegral_mono_ae hfY).trans ((lintegral_liminf_le' hYm).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hE)))
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf₀)] at hfat
  exact (ENNReal.ofReal_le_ofReal_iff hK).1 hfat

/-- The uniform inverse-width bound controls all subdivided initial
distances. This formulation integrates the random initial endpoint
widths and thus can be used after restarting at an arbitrary positive
time without any deterministic lower bound in the estimate. -/
theorem integral_mesh_cost_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s₀ s₁ d : Ω → ℝ} (hs₀ : ∀ ω, 0 < s₀ ω) (hs₁ : ∀ ω, 0 < s₁ ω)
    (hd : ∀ ω, 0 ≤ d ω) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {N : ℕ} (hN : 0 < N)
    {cost : ℕ → Ω → ℝ} (hcost : ∀ j < N, Integrable (cost j) P)
    (hbound : ∀ j < N, ∀ ω, cost j ω ≤
      d ω*((1/(N:ℝ))*(((1-((j:ℝ)+1/2)/N)*s₀ ω+((j:ℝ)+1/2)/N*s₁ ω)^(-α))))
    (hi : Integrable (fun ω => d ω*((max (s₀ ω) (s₁ ω)/2)^(-α)*(2/(1-α)))) P) :
    (∑ j ∈ Finset.range N, ∫ ω, cost j ω ∂P) ≤
      ∫ ω, d ω*((max (s₀ ω) (s₁ ω)/2)^(-α)*(2/(1-α))) ∂P := by
  rw [← integral_finset_sum _ fun j hj => hcost j (Finset.mem_range.1 hj)]
  apply integral_mono (integrable_finset_sum _ fun j hj => hcost j (Finset.mem_range.1 hj)) hi
  intro ω
  refine (Finset.sum_le_sum fun j hj => hbound j (Finset.mem_range.1 hj) ω).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mesh_inverse_width_bound (hs₀ ω) (hs₁ ω) hα hα₁ hN) (hd ω)

end IGBlueprint.Lib.N21_1Pair

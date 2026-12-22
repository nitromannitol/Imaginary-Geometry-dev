import IGBlueprint.Lib.N39_3FinIso

/-!
# Node 39.3: a random vector with a small tail

`J v y` is the random vector `h ↦ (Iso v) h • y`. For an orthonormal family `e` and vectors `y i` whose square norms have a sum, the
sum of the `J (e i) (y i)` exists in the square mean (`vec_sum`), and its inner product with `a` is the Gaussian variable of the vector
`∑ ⟪a, y i⟫ e i` (`vec_inner`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {D : Window} (hD : ZBAdmissible D) (hne : (points D).Nonempty) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- A Gaussian multiple of a vector. -/
def J (v : EH D) (y : H) : Lp H 2 (gffLaw D 0) := (ContinuousLinearMap.toSpanSingleton ℝ y).compLp (Iso hD hne v)

theorem J_ae (v : EH D) (y : H) : J hD hne v y =ᵐ[gffLaw D 0] fun h => Iso hD hne v h • y :=
  ContinuousLinearMap.coeFn_compLp _ _

theorem J_inner (v v' : EH D) (y y' : H) : ⟪J hD hne v y, J hD hne v' y'⟫ = ⟪v, v'⟫ * ⟪y, y'⟫ := by
  rw [← (Iso hD hne).inner_map_map v v', L2.inner_def, L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [J_ae hD hne v y, J_ae hD hne v' y'] with h h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right]
  change _ = (Iso hD hne v' h * Iso hD hne v h) * _
  ring

variable {ι : Type} {e : ι → EH D} (he : Orthonormal ℝ e) {y : ι → H}
include he

theorem J_norm (t : Finset ι) : ‖∑ i ∈ t, J hD hne (e i) (y i)‖ ^ 2 = ∑ i ∈ t, ‖y i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [J_inner, real_inner_self_eq_norm_sq, he.1 i, real_inner_self_eq_norm_sq]; ring
  · intro j _ hji
    rw [J_inner, he.2 hji.symm, zero_mul]
  · exact fun h => (h hi).elim

theorem vec_sum (hy : Summable fun i => ‖y i‖ ^ 2) : Summable fun i => J hD hne (e i) (y i) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hy (ε ^ 2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have h1 := hs t ht
  rw [← J_norm hD hne he t, Real.norm_of_nonneg (sq_nonneg _)] at h1
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h1

omit he in
theorem vec_inner {V : Lp H 2 (gffLaw D 0)} {s : Finset ι} (hV : HasSum (fun i => J hD hne (e i) (y i)) V) {a : H} {c : EH D}
    (hc : HasSum (fun i => ⟪a, y i⟫ • e i) c) :
    ∀ᵐ h ∂gffLaw D 0, ⟪a, (V - ∑ i ∈ s, J hD hne (e i) (y i) : Lp H 2 (gffLaw D 0)) h⟫ = Iso hD hne (c - ∑ i ∈ s, ⟪a, y i⟫ • e i) h := by
  let L : Lp H 2 (gffLaw D 0) →L[ℝ] Lp ℝ 2 (gffLaw D 0) := (innerSL ℝ a).compLpL 2 (gffLaw D 0)
  have hL : ∀ f, L f =ᵐ[gffLaw D 0] fun h => ⟪a, f h⟫ := fun f => ContinuousLinearMap.coeFn_compLpL _ _
  have h1 : ∀ i, L (J hD hne (e i) (y i)) = Iso hD hne (⟪a, y i⟫ • e i) := fun i => by
    refine Lp.ext ?_
    rw [map_smul]
    filter_upwards [hL (J hD hne (e i) (y i)), J_ae hD hne (e i) (y i), Lp.coeFn_smul ⟪a, y i⟫ (Iso hD hne (e i))] with h a1 a2 a3
    rw [a1, a2, a3, real_inner_smul_right, Pi.smul_apply, smul_eq_mul, mul_comm]
  have h2 : L V = Iso hD hne c := by
    refine (hV.mapL L).unique ?_
    simp only [h1]
    exact hc.mapL (Iso hD hne).toContinuousLinearMap
  have h3 : L (V - ∑ i ∈ s, J hD hne (e i) (y i)) = Iso hD hne (c - ∑ i ∈ s, ⟪a, y i⟫ • e i) := by
    rw [map_sub, map_sum, map_sub, map_sum, h2]
    simp only [h1]
  rw [← h3]
  exact (hL _).mono fun h hh => hh.symm

/-- **The residual vector.** -/
theorem vec_res (hy : Summable fun i => ‖y i‖ ^ 2) {ε : ℝ} (hε : 0 < ε) : ∃ (s : Finset ι) (R : Lp H 2 (gffLaw D 0)), ‖R‖ < ε ∧
    ∀ (a : H) (c : EH D), HasSum (fun i => ⟪a, y i⟫ • e i) c →
      ∀ᵐ h ∂gffLaw D 0, ⟪a, R h⟫ = Iso hD hne (c - ∑ i ∈ s, ⟪a, y i⟫ • e i) h := by
  obtain ⟨V, hV⟩ := vec_sum hD hne he hy
  have hT : Tendsto (fun s : Finset ι => ∑ i ∈ s, J hD hne (e i) (y i)) atTop (𝓝 V) := by
    have := hV
    unfold HasSum at this
    rwa [SummationFilter.unconditional_filter] at this
  obtain ⟨s, hs⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hT).eventually_lt_const hε).exists
  have hs' : ‖V - ∑ i ∈ s, J hD hne (e i) (y i)‖ < ε := by rwa [norm_sub_rev]
  exact ⟨s, V - ∑ i ∈ s, J hD hne (e i) (y i), hs', fun a c hc => vec_inner hD hne hV hc⟩

end IGBlueprint.Lib.N39_3Fin

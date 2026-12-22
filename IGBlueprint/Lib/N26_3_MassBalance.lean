import IGBlueprint.Lib.N26_3_OuterRing
import IGBlueprint.Lib.N26_3_RingMesh

/-! 26.3: balance the masses of a plane mesh by one common outer ring. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem mass_balance {z : ℕ → ℂ} {φ : PlaneTest} {d R : ℝ} (hd : 0 < d)
    (M : RingMesh ⊤ z φ d) (hr : resonant R φ) :
    ∃ (A B : ℝ) (G : PlaneTest) (v : ℕ → ℝ) (ψ : ℕ → PlaneTest),
      RingTest G 0 A B d ∧ (∑ i ∈ M.s, ψ i) = M.approx ∧
      (∑ i ∈ M.s, |v i|) ≤ 2 * (∫ x, |φ x|) ∧
      ∀ i ∈ M.s, ‖z i‖ ≤ A ∧ resonant R (ψ i) ∧
        ∀ x, ψ i x = M.w i * M.F (x-z i) + v i * G x := by
  obtain ⟨j, hj⟩ := M.ne
  set A : ℝ := 1 + ∑ i ∈ M.s, ‖z i‖ with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨B, G, hG, hGm⟩ := outer_ring hA0 hd
  let v : ℕ → ℝ := fun i => (if i = j then mass φ else 0) - M.w i
  let ψ : ℕ → PlaneTest := fun i => M.w i • M.T i + v i • G
  have hv0 : (∑ i ∈ M.s, v i) = 0 := by
    simp only [v]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hj, M.total, sub_self]
  refine ⟨A, B, G, v, ψ, hG, ?_, ?_, fun i hi => ⟨?_, ?_, fun x => ?_⟩⟩
  · simp only [ψ]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hv0, zero_smul, add_zero]
    rfl
  · have h1 : (∑ i ∈ M.s, |v i|) ≤ (∑ i ∈ M.s, |if i = j then mass φ else 0|)
        + ∑ i ∈ M.s, |M.w i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_sub _ _
    have h2 : (∑ i ∈ M.s, |if i = j then mass φ else 0|) = |mass φ| := by
      have e : ∀ i, |if i = j then mass φ else 0| = if i = j then |mass φ| else 0 := fun i => by
        split <;> simp
      simp only [e]
      rw [Finset.sum_ite_eq', if_pos hj]
    have h3 : |mass φ| ≤ ∫ x, |φ x| := abs_integral_le_integral_abs
    have h4 := M.bound
    linarith
  · have h1 : ‖z i‖ ≤ ∑ i ∈ M.s, ‖z i‖ :=
      Finset.single_le_sum (f := fun i => ‖z i‖) (fun _ _ => norm_nonneg _) hi
    linarith
  · have hT : (∫ x, M.T i x) = 1 := by
      simp_rw [M.val i hi]
      rw [integral_sub_right_eq_self (fun x => M.F x) (z i)]
      exact M.unit
    have hIT : Integrable (M.T i) :=
      (M.T i).continuous.integrable_of_hasCompactSupport (M.T i).hasCompactSupport
    have hIG : Integrable G := G.continuous.integrable_of_hasCompactSupport G.hasCompactSupport
    have hm : mass (ψ i) = if i = j then mass φ else 0 := by
      show (∫ x, M.w i * M.T i x + v i * G x) = _
      rw [integral_add (hIT.const_mul _) (hIG.const_mul _), integral_const_mul,
        integral_const_mul, hT, show (∫ x, G x) = 1 from hGm]
      simp only [v]
      ring
    by_cases h : i = j
    · obtain ⟨n, hn⟩ := hr
      exact ⟨n, by rw [hm, if_pos h]; exact hn⟩
    · exact ⟨0, by rw [hm, if_neg h]; simp⟩
  · show M.w i * M.T i x + v i * G x = _
    rw [M.val i hi]

end IGBlueprint.Lib.N26_3

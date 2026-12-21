import IGBlueprint.Lib.N76_1AnalyticCoefficients
import IGBlueprint.Lib.N76_1FiniteMesh

/-! A common finite mesh of analytic curves and target smoothing widths,
using only occupied cells of bounded Taylor coefficients. -/

set_option autoImplicit false
noncomputable section

open Set Metric Complex
open scoped Classical BigOperators NNReal

namespace IGBlueprint.Lib.N76_1AnalyticMesh

open N76_1AnalyticCoefficients N76_1FiniteMesh

/-- The finite representatives approximate the entire analytic curve on
the unit disk and its real smoothing parameter. The grid contains only
actual members of the specified chart family. -/
theorem analytic_mesh {A : Type*} (F : A→ℂ→ℂ) (s : A→ℝ) (B L N : ℕ) (hL : 0<L)
    {R : ℝ≥0} (hR : 1<(R:ℝ))
    (hd : ∀ x,DifferentiableOn ℂ (F x) (closedBall 0 (R:ℝ)))
    (hb : ∀ x z,z∈closedBall 0 (R:ℝ)→‖F x z‖≤B) (hs : ∀ x,|s x|≤B) :
    ∃ E : Finset A, E.card≤(2*B*L+1)^(2*N+1) ∧
      ∀ x : A,∃ y∈E,∀ z : ℂ,‖z‖≤1→
        ‖F x z-F y z‖+|s x-s y|≤2*(B:ℝ)*(R:ℝ)⁻¹^N/(1-(R:ℝ)⁻¹)+(2*N+1)/(L:ℝ) := by
  classical
  have hq0 : 0≤(R:ℝ)⁻¹ := inv_nonneg.2 (by positivity)
  have hq1 : (R:ℝ)⁻¹<1 := (inv_lt_one₀ (lt_trans zero_lt_one hR)).2 hR
  have hB : 0≤(B:ℝ) := Nat.cast_nonneg _
  choose c hc hsum using fun x=>exists_coefficients hR (hd x) hB (hb x)
  let I := (Fin N × Bool) ⊕ Unit
  let v (x : A) (i : I) : ℝ := match i with
    | Sum.inl (n,false) => (c x n).re
    | Sum.inl (n,true) => (c x n).im
    | Sum.inr _ => s x
  have hcb (x : A) (n : ℕ) : ‖c x n‖≤B :=
    (hc x n).trans (by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1.le) hB)
  have hv (x : A) (i : I) : |v x i|≤B := by
    cases i with
    | inl j =>
      obtain ⟨n,b⟩ := j
      cases b
      · exact (abs_re_le_norm _).trans (hcb x n)
      · exact (abs_im_le_norm _).trans (hcb x n)
    | inr j => exact hs x
  obtain ⟨E,hE,hrep⟩ := exists_representatives B L hL v hv
  refine ⟨E,?_,fun x=>?_⟩
  · simpa [I,mul_comm] using hE
  · obtain ⟨y,hy,hxy⟩ := hrep x
    refine ⟨y,hy,fun z hz=>?_⟩
    let P (x : A) := ∑ n∈Finset.range N,z^n*c x n
    have ht (u : A) : ‖F u z-P u‖≤(B:ℝ)*(R:ℝ)⁻¹^N/(1-(R:ℝ)⁻¹) :=
      uniform_tail hq0 hq1 hB (hc u) (hsum u) N z hz
    have hL' : 0<(L:ℝ) := by exact_mod_cast hL
    have hcoeff (n : ℕ) (hn : n<N) : ‖c x n-c y n‖≤2/(L:ℝ) := by
      have h1 := hxy (Sum.inl (⟨n,hn⟩,false))
      have h2 := hxy (Sum.inl (⟨n,hn⟩,true))
      change |(c x n).re-(c y n).re|≤1/(L:ℝ) at h1
      change |(c x n).im-(c y n).im|≤1/(L:ℝ) at h2
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [sub_re,sub_im]
      exact (add_le_add h1 h2).trans (by rw [←add_div]; norm_num)
    have hP : ‖P x-P y‖≤(N:ℝ)*(2/(L:ℝ)) := by
      unfold P
      rw [←Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ n∈Finset.range N, ‖z^n*c x n-z^n*c y n‖ := norm_sum_le _ _
        _ ≤ ∑ n∈Finset.range N, 2/(L:ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [←mul_sub,norm_mul,norm_pow]
          exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (norm_nonneg _)).trans
            (by simpa using hcoeff n (Finset.mem_range.1 hn))
        _ = _ := by simp
    have hS : |s x-s y|≤1/(L:ℝ) := hxy (Sum.inr ())
    calc
      _ ≤ ‖F x z-P x‖+‖P x-P y‖+‖F y z-P y‖+|s x-s y| := by
        have h1 := dist_triangle (F x z) (P x) (F y z)
        have h2 := dist_triangle (P x) (P y) (F y z)
        rw [dist_comm (P y) (F y z)] at h2
        simp only [dist_eq_norm] at h1 h2
        linarith
      _ ≤ _ := by
        have hsumR : (N:ℝ)*(2/(L:ℝ))+1/(L:ℝ)=(2*N+1)/(L:ℝ) := by ring
        calc
          _ ≤ (B:ℝ)*(R:ℝ)⁻¹^N/(1-(R:ℝ)⁻¹)+(N:ℝ)*(2/(L:ℝ))+(B:ℝ)*(R:ℝ)⁻¹^N/(1-(R:ℝ)⁻¹)+1/(L:ℝ) :=
            add_le_add (add_le_add (add_le_add (ht x) hP) (ht y)) hS
          _ = _ := by rw [←hsumR]; ring

end IGBlueprint.Lib.N76_1AnalyticMesh

#print axioms IGBlueprint.Lib.N76_1AnalyticMesh.analytic_mesh

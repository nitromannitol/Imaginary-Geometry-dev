import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PlaneVariance
import IGBlueprint.Lib.N25_3_InvisibleSequence
import IGBlueprint.Lib.N25_3_PlaneBounds

/-! 25.3: one sequence of tests realizing the invisible variance for every window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PlaneProfile {O : Window} (ho : (points O).Nonempty) (ψ : PlaneTest) :
    ∃ (ξ : ℕ → TestC0) (s : ℝ), 0 ≤ s ∧ (∀ n, tsupport (ψ - (ξ n).1) ⊆ points O) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        planeCov ((ξ n).1 - (ξ m).1) ((ξ n).1 - (ξ m).1) ≤ ε ^ 2) ∧
      (∀ (θ : PlaneTest), tsupport θ ⊆ points O → ∀ t : ℝ, IGBlueprint.mass θ = 0 →
        Tendsto (fun n => planeCov (t • (ξ n).1 + θ) (t • (ξ n).1 + θ)) atTop
          (𝓝 (t ^ 2 * s + planeCov θ θ))) ∧
      ∀ (A : Window), ZBAdmissible A → (Set.univ : Set ℂ) ⊆ points A ∪ points O →
        ∀ (θ : PlaneTest), tsupport θ ⊆ points O → ∀ t : ℝ,
          Tendsto (fun n => greenCov (points A) (t • (ξ n).1 + θ) (t • (ξ n).1 + θ)) atTop
            (𝓝 (t ^ 2 * s + greenCov (points A) θ θ)) := by
  obtain ⟨Ω, _, P, _, f, hf⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  obtain ⟨ξ, X, hx, horth, hs, ht⟩ := InvisibleSequence hf ho ψ
  set Y : ℕ → Lp ℝ 2 P := fun n => (memLp_pair hf.1 (ξ n)).toLp (pairProc f (ξ n)) with hY
  have hnorm : ∀ χ : TestC0, ‖(memLp_pair hf.1 χ).toLp (pairProc f χ)‖ ^ 2 =
      planeCov χ.1 χ.1 := fun χ => by rw [norm_pair_sq hf.1, planeCov_eq_logCov]
  have hint : ∀ χ : TestC, Integrable (χ : ℂ → ℝ) := fun χ =>
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  refine ⟨ξ, ‖X‖ ^ 2, sq_nonneg _, hs, fun ε hε => ?_, fun θ hθ t hm => ?_,
    fun A ha hc θ hθ t => PlaneVariance hf ho hx horth ha hc ht hθ t⟩
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    have hm0 : ∫ x, (((ξ n).1 - (ξ m).1 : TestC) : ℂ → ℝ) x = 0 := by
      change ∫ x, (((ξ n).1 : ℂ → ℝ) x - ((ξ m).1 : ℂ → ℝ) x) = 0
      rw [integral_sub (hint _) (hint _), (ξ n).2, (ξ m).2, sub_zero]
    have e : (memLp_pair hf.1 ⟨(ξ n).1 - (ξ m).1, hm0⟩).toLp
        (pairProc f ⟨(ξ n).1 - (ξ m).1, hm0⟩) = Y n - Y m := by
      refine Lp.ext ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_pair hf.1 ⟨(ξ n).1 - (ξ m).1, hm0⟩),
        Lp.coeFn_sub (Y n) (Y m), MemLp.coeFn_toLp (memLp_pair hf.1 (ξ n)),
        MemLp.coeFn_toLp (memLp_pair hf.1 (ξ m))] with ω a b c d
      rw [a, b, Pi.sub_apply]
      simp only [Y]
      rw [c, d]
      exact map_sub (f ω) _ _
    have h1 := hnorm ⟨(ξ n).1 - (ξ m).1, hm0⟩
    rw [e, ← dist_eq_norm] at h1
    exact h1.symm.le.trans (pow_le_pow_left₀ dist_nonneg (hN n hn m hm).le 2)
  · set χ : TestC0 := ⟨θ, hm⟩ with hχ
    set Z := (memLp_pair hf.1 χ).toLp (pairProc f χ) with hZ
    have hZX : ⟪Z, X⟫ = (0 : ℝ) := horth _ (toLp_mem_germSpan hf.1 χ hθ)
    have hm0 : ∀ n, ∫ x, ((t • (ξ n).1 + χ.1 : TestC) : ℂ → ℝ) x = 0 := by
      intro n
      change ∫ x, (t * ((ξ n).1 : ℂ → ℝ) x + (χ.1 : ℂ → ℝ) x) = 0
      rw [integral_add ((hint _).const_mul t) (hint _), integral_const_mul, (ξ n).2, χ.2,
        mul_zero, add_zero]
    have e : ∀ n, (memLp_pair hf.1 ⟨t • (ξ n).1 + χ.1, hm0 n⟩).toLp
        (pairProc f ⟨t • (ξ n).1 + χ.1, hm0 n⟩) = t • Y n + Z := by
      intro n
      refine Lp.ext ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_pair hf.1 ⟨t • (ξ n).1 + χ.1, hm0 n⟩),
        Lp.coeFn_add (t • Y n) Z, Lp.coeFn_smul t (Y n),
        MemLp.coeFn_toLp (memLp_pair hf.1 (ξ n)), MemLp.coeFn_toLp (memLp_pair hf.1 χ)]
        with ω a b c d g
      rw [a, b, Pi.add_apply, c, Pi.smul_apply]
      simp only [Y, Z]
      rw [d, g]
      change f ω (t • (ξ n).1 + χ.1) = t * f ω (ξ n).1 + f ω χ.1
      rw [map_add, map_smul, smul_eq_mul]
    have hlim : Tendsto (fun n => ‖t • Y n + Z‖ ^ 2) atTop (𝓝 (‖t • X + Z‖ ^ 2)) :=
      (((ht.const_smul t).add_const Z).norm).pow 2
    have hval : ‖t • X + Z‖ ^ 2 = t ^ 2 * ‖X‖ ^ 2 + planeCov θ θ := by
      have h1 : ⟪t • X, Z⟫ = (0 : ℝ) := by
        rw [real_inner_smul_left, real_inner_comm, hZX, mul_zero]
      rw [norm_add_sq_real, h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hZ, hnorm χ]
      simp only [hχ]
      ring
    rw [← hval]
    refine hlim.congr fun n => ?_
    rw [← e n]
    exact hnorm _

end IGBlueprint.Lib.N25_3

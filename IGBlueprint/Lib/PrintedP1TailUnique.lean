import IGBlueprint.Lib.PrintedP1WholeClosure

/-!
# The mean in the values given the whole path is determined

A conditional law fixes its mean: if the field given a sigma-algebra is Gaussian with mean `M` and also
Gaussian with mean `M'`, then the two means agree almost surely on every test. In particular, for the
same lifted path `F`, two limit means which satisfy `LawUpToClosure` agree. No property of the boundary
values is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical Laplacian
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  InteractingSLE.GFF

namespace IGBlueprint.PrintedIV

variable {U : Window}

/-- Two Gaussian characteristic values which agree at all the multiples `1/(n+1)`, with any
variances, have equal means. -/
lemma mean_eq_of_charGaussian {a b : ℝ} {v w : ℕ → ℝ}
    (h : ∀ n : ℕ, charGaussian ((1 / (n+1 : ℝ)) * a) (v n) =
      charGaussian ((1 / (n+1 : ℝ)) * b) (w n)) : a = b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|a - b|)
  have h1 := h n
  unfold charGaussian at h1
  generalize ht : (1 / (n+1 : ℝ)) = t at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 := congrArg Complex.im hk
  have h3 : t * a = t * b + k * (2 * Real.pi) := by
    simpa [Complex.div_ofNat_im] using h2
  rw [← ht] at h3
  have h4 : |(1 / (n+1 : ℝ)) * (a - b)| < 1 := by
    have hpos : (0 : ℝ) < n+1 := by positivity
    rw [abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div, div_lt_one hpos]
    linarith
  have h5 : (1 / (n+1 : ℝ)) * (a - b) = k * (2 * Real.pi) := by rw [mul_sub, h3]; ring
  have h6 : k = 0 := by
    by_contra h0
    have h7 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h8 : (1 : ℝ) ≤ |(k : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_gt_three]
    rw [h5] at h4
    linarith
  rw [h6, Int.cast_zero, zero_mul, mul_eq_zero] at h5
  rcases h5 with h5 | h5
  · exact absurd h5 (by positivity)
  · linarith

/-- The mean of a conditional law is determined almost surely on every test. -/
theorem greenGiven_mean_unique {Ω : Type} {G : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {h M M' : Ω → Fld U} {A A' : Ω → Set ℂ} (hM : GreenGiven P G h M A)
    (hM' : GreenGiven P G h M' A') (φ : Test U) : ∀ᵐ ω ∂P, M ω φ = M' ω φ := by
  have key : ∀ n : ℕ, ∀ᵐ ω ∂P,
      charGaussian (M ω ((1 / (n+1 : ℝ)) • φ))
          (greenCov (A ω) ((1 / (n+1 : ℝ)) • φ) ((1 / (n+1 : ℝ)) • φ)) =
        charGaussian (M' ω ((1 / (n+1 : ℝ)) • φ))
          (greenCov (A' ω) ((1 / (n+1 : ℝ)) • φ) ((1 / (n+1 : ℝ)) • φ)) := fun n =>
    (hM.2.2 _).symm.trans (hM'.2.2 _)
  filter_upwards [ae_all_iff.2 key] with ω hω
  refine mean_eq_of_charGaussian
    (v := fun n => greenCov (A ω) ((1 / (n+1 : ℝ)) • φ) ((1 / (n+1 : ℝ)) • φ))
    (w := fun n => greenCov (A' ω) ((1 / (n+1 : ℝ)) • φ) ((1 / (n+1 : ℝ)) • φ)) fun n => ?_
  simpa only [map_smul, smul_eq_mul] using hω n

/-- For the same lifted path the limit mean of the values given the path is determined. -/
theorem lawUpToClosure_mean_unique {p : Seed} {m : ℂ → ℝ} {W : ℕ → Window} {J : Measure (MaxPair U)}
    {σ : Ray → WithTop ℝ} {F : MaxPair U → ℕ → ℝ × PlaneRay} {Mi Mi' : ℕ → MaxPair U → Fld U}
    {M M' : MaxPair U → Fld U} (h : LawUpToClosure p m W J σ F Mi M)
    (h' : LawUpToClosure p m W J σ F Mi' M') (φ : Test U) : ∀ᵐ x ∂J, M x φ = M' x φ :=
  greenGiven_mean_unique h.2.2.2 h'.2.2.2 φ

end IGBlueprint.PrintedIV

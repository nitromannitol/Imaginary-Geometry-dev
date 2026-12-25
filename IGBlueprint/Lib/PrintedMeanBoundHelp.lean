import IGBlueprint.Lib.PrintedP1Persist
import IGBlueprint.Lib.N29_1JacobianBranch

/-!
Three facts for the bound on the mean: a continuous logarithm of a constant is constant, the
logarithm of the derivative of a radial map is continuous, and the harmonic part is bounded.
-/

open Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N21_2Fin
  N27_5

theorem const_of_exp_const {S : Set ℂ} (hS : IsPreconnected S) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ S) {c : ℂ} (he : ∀ w ∈ S, exp (φ w) = c) {a b : ℂ} (ha : a ∈ S)
    (hb : b ∈ S) : φ a = φ b := by
  by_contra h
  have hval : ∀ w ∈ S, ∃ m : ℤ, φ w = φ a + m * (2 * π * I) := fun w hw =>
    Complex.exp_eq_exp_iff_exists_int.1 (by rw [he w hw, he a ha])
  have hπ := Real.pi_pos
  have hg : ContinuousOn (fun w => (φ w).im - (φ a).im) S :=
    (Complex.continuous_im.comp_continuousOn hφ).sub continuousOn_const
  have hhalf : ∀ w ∈ S, (φ w).im - (φ a).im ≠ π ∧ (φ w).im - (φ a).im ≠ -π := by
    intro w hw
    obtain ⟨m, hm⟩ := hval w hw
    have h1 : (φ w).im - (φ a).im = m * (2 * π) := by
      rw [hm]; simp [Complex.add_im, Complex.mul_im]
    rw [h1]
    constructor
    · intro h2
      have h3 : (m : ℝ) * 2 = 1 := by
        have : ((m : ℝ) * 2 - 1) * π = 0 := by linear_combination h2
        rcases mul_eq_zero.1 this with h4 | h4
        · linarith
        · exact absurd h4 hπ.ne'
      have h5 : m * 2 = 1 := by exact_mod_cast h3
      omega
    · intro h2
      have h3 : (m : ℝ) * 2 = -1 := by
        have : ((m : ℝ) * 2 + 1) * π = 0 := by linear_combination h2
        rcases mul_eq_zero.1 this with h4 | h4
        · linarith
        · exact absurd h4 hπ.ne'
      have h5 : m * 2 = -1 := by exact_mod_cast h3
      omega
  obtain ⟨n, hn⟩ := hval b hb
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact h hn.symm
  have him : (φ b).im - (φ a).im = n * (2 * π) := by
    rw [hn]; simp [Complex.add_im, Complex.mul_im]
  have h0 : (φ a).im - (φ a).im = 0 := sub_self _
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hmem : -π ∈ Icc ((φ b).im - (φ a).im) ((φ a).im - (φ a).im) := by
      rw [him, h0]; constructor <;> nlinarith
    obtain ⟨w, hw, hw'⟩ := hS.intermediate_value hb ha hg hmem
    exact (hhalf w hw).2 hw'
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hmem : π ∈ Icc ((φ a).im - (φ a).im) ((φ b).im - (φ a).im) := by
      rw [him, h0]; constructor <;> nlinarith
    obtain ⟨w, hw, hw'⟩ := hS.intermediate_value ha hb hg hmem
    exact (hhalf w hw).1 hw'

theorem jacobianIntegral_contOn {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    ContinuousOn (jacobianIntegral W T) D := by
  intro z hz
  obtain ⟨ht, hy⟩ := traj_spec hW hz
  have hn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : traj W T z u * cis (-W u.toNNReal) ≠ 1 := by
    intro he
    have h := congrArg norm he
    rw [norm_mul, norm_cis, mul_one, norm_one] at h
    exact (mem_ball_zero_iff.1 (hy u hu).1).ne h
  have he := jacobianIntegral_tracking hW (fun u hu => (hy u hu).2) hn
    (fun u hu => (mem_ball_zero_iff.1 (hy u hu).1).le)
  rwa [ht] at he

theorem abs_reciprocal_harmonic_le (w v ρ q C : ℝ) (z : ℂ) :
    |(CircleWord.reciprocal w v ρ).harmonic q C z|
      ≤ |C| + |(w + ρ * v / 2) / Real.sqrt q| + |2 / Real.sqrt q| * π
        + |ρ / Real.sqrt q| * π := by
  have hs : ∀ F : (CircleWord.reciprocal w v ρ).Idx → ℝ, ∑ i, F i = F ⟨0, Nat.one_pos⟩ :=
    fun F => Fin.sum_univ_one F
  unfold CircleWord.harmonic
  rw [hs, hs]
  change |C - (w + ρ * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg
    - ρ / Real.sqrt q * (1 - z * cis (-v)).arg| ≤ _
  have h1 : ∀ (c : ℝ) (y : ℂ), |c * y.arg| ≤ |c| * π := fun c y => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi y) (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (abs_sub _ _) (h1 _ _))) (h1 _ _))

end IGBlueprint.PrintedP5

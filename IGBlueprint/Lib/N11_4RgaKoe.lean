import IGBlueprint.Lib.N11_4SemiGate
import QuantumZipper.Proofs.Complex.KoebeHalfPlane

/-!
# Node 11.4, the uniform gate: distortion along a segment

`chain`: for a univalent map `f` of the half plane without zeros, the size of `f` and of its derivative at two points of
`{im ≥ m, |z| ≤ R}` are comparable, with a constant which depends on `m` and `R` only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open QuantumZipper.CA.Koebe

namespace IGBlueprint.Lib.N11_4Rga

/-- The constant of one step. -/
def stepC : ℝ := 24 * 2 ^ koebeDistExp + 1

theorem stepC_ge : 1 ≤ stepC ∧ 2 ^ koebeDistExp ≤ stepC := by
  have : (0 : ℝ) < 2 ^ koebeDistExp := Real.rpow_pos_of_pos two_pos _
  unfold stepC
  constructor <;> linarith

variable {f : ℂ → ℂ}

theorem step (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) (hi : InjOn f {z : ℂ | 0 < z.im}) (h0 : ∀ z : ℂ, 0 < z.im → f z ≠ 0)
    {z w : ℂ} (hz : 0 < z.im) (hw : dist w z ≤ z.im / 2) :
    ‖f w‖ ≤ stepC * ‖f z‖ ∧ ‖deriv f z‖ ≤ stepC * ‖deriv f w‖ := by
  have hC : (0 : ℝ) < 2 ^ koebeDistExp := Real.rpow_pos_of_pos two_pos _
  refine ⟨?_, ((deriv_ratio_le hd hi hz hw).2).trans (mul_le_mul_of_nonneg_right stepC_ge.2 (norm_nonneg _))⟩
  have hsub : closedBall z (z.im / 2) ⊆ {z : ℂ | 0 < z.im} := fun v hv => by
    have h1 := (abs_le.1 ((abs_im_le_norm (v - z)).trans (mem_closedBall_iff_norm.1 hv))).1
    rw [sub_im] at h1
    show 0 < v.im
    linarith
  have h1 : ‖f w - f z‖ ≤ 2 ^ koebeDistExp * ‖deriv f z‖ * ‖w - z‖ := by
    refine (convex_closedBall z (z.im / 2)).norm_image_sub_le_of_norm_deriv_le (fun v hv => ?_)
      (fun v hv => (deriv_ratio_le hd hi hz (mem_closedBall.1 hv)).1) (mem_closedBall_self (by linarith)) (mem_closedBall.2 hw)
    exact hd.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds (hsub hv))
  have h2 := infDist_compl_image_ge hd hi hz
  have h3 : infDist (f z) (f '' {z : ℂ | 0 < z.im})ᶜ ≤ ‖f z‖ := by
    have : (0 : ℂ) ∈ (f '' {z : ℂ | 0 < z.im})ᶜ := by rintro ⟨v, hv, e⟩; exact h0 v hv e
    simpa using infDist_le_dist_of_mem (x := f z) this
  rw [koebeCovConst] at h2
  rw [dist_eq_norm] at hw
  have h4 : 2 ^ koebeDistExp * ‖deriv f z‖ * ‖w - z‖ ≤ 24 * 2 ^ koebeDistExp * ‖f z‖ := by
    calc 2 ^ koebeDistExp * ‖deriv f z‖ * ‖w - z‖ ≤ 2 ^ koebeDistExp * ‖deriv f z‖ * (z.im / 2) := by gcongr
      _ = 24 * 2 ^ koebeDistExp * (1 / 48 * z.im * ‖deriv f z‖) := by ring
      _ ≤ 24 * 2 ^ koebeDistExp * ‖f z‖ := by gcongr; exact h2.trans h3
  have h5 : ‖f w‖ ≤ ‖f w - f z‖ + ‖f z‖ := by simpa using norm_add_le (f w - f z) (f z)
  unfold stepC
  linarith

/-- **The chain.** -/
theorem chain {m R : ℝ} (hm : 0 < m) (hR : 0 < R) : ∃ K : ℝ, 1 ≤ K ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
    InjOn f {z : ℂ | 0 < z.im} → (∀ z : ℂ, 0 < z.im → f z ≠ 0) → ∀ z w : ℂ, m ≤ z.im → m ≤ w.im → ‖z‖ ≤ R → ‖w‖ ≤ R →
      ‖f w‖ ≤ K * ‖f z‖ ∧ ‖deriv f z‖ ≤ K * ‖deriv f w‖ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * R / m)
  have hN' : 4 * R ≤ N * m := (div_le_iff₀ hm).1 hN
  have hN0 : (0 : ℝ) < N := by
    by_contra h
    nlinarith
  refine ⟨stepC ^ N, one_le_pow₀ stepC_ge.1, fun f hd hi h0 z w hz hw hzR hwR => ?_⟩
  have hC := stepC_ge.1
  set γ : ℕ → ℂ := fun n => z + ((n / N : ℝ) : ℂ) * (w - z) with hγ
  have him : ∀ n : ℕ, n ≤ N → m ≤ (γ n).im := fun n hn => by
    have h1 : (n / N : ℝ) ≤ 1 := (div_le_one hN0).2 (Nat.cast_le.2 hn)
    have h2 : (0 : ℝ) ≤ n / N := by positivity
    show m ≤ (z + ((n / N : ℝ) : ℂ) * (w - z)).im
    rw [add_im, im_ofReal_mul, sub_im]
    nlinarith
  have hst : ∀ n : ℕ, dist (γ (n + 1)) (γ n) ≤ m / 2 := fun n => by
    have e : γ (n + 1) - γ n = ((1 / N : ℝ) : ℂ) * (w - z) := by
      simp only [hγ]; push_cast; ring
    rw [dist_eq_norm, e, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖w - z‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    calc 1 / (N : ℝ) * ‖w - z‖ ≤ 1 / (N : ℝ) * (2 * R) := by gcongr
      _ ≤ m / 2 := by rw [one_div, inv_mul_le_iff₀ hN0]; linarith
  have key : ∀ n : ℕ, n ≤ N → ‖f (γ n)‖ ≤ stepC ^ n * ‖f z‖ ∧ ‖deriv f z‖ ≤ stepC ^ n * ‖deriv f (γ n)‖ := by
    intro n
    induction n with
    | zero => intro _; simp [hγ]
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := him n (by omega)
      obtain ⟨h4, h5⟩ := step hd hi h0 (z := γ n) (w := γ (n + 1)) (hm.trans_le h3) ((hst n).trans (by linarith))
      constructor
      · calc ‖f (γ (n + 1))‖ ≤ stepC * ‖f (γ n)‖ := h4
          _ ≤ stepC * (stepC ^ n * ‖f z‖) := by gcongr
          _ = stepC ^ (n + 1) * ‖f z‖ := by ring
      · calc ‖deriv f z‖ ≤ stepC ^ n * ‖deriv f (γ n)‖ := h2
          _ ≤ stepC ^ n * (stepC * ‖deriv f (γ (n + 1))‖) := by gcongr
          _ = stepC ^ (n + 1) * ‖deriv f (γ (n + 1))‖ := by ring
  have hw' : γ N = w := by simp only [hγ]; rw [div_self hN0.ne']; push_cast; ring
  have := key N le_rfl
  rwa [hw'] at this

end IGBlueprint.Lib.N11_4Rga

import IGBlueprint.Lib.N25_6DiffBranch
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- A smooth local extension grounded on the real diameter yields the
precise derivative and vertical bounds for Dirichlet cutoff approximation. -/
theorem grounded_local_bounds {V Vext : ℂ→ℝ} {w₀ : ℂ} (hw0_im : w₀.im=0)
    {δ : ℝ} (hδ : 0<δ)
    (hVext_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Vext (Metric.ball w₀ δ))
    (hVext_eq : ∀ w∈Metric.ball w₀ δ∩QuantumZipper.H,V w=Vext w)
    (hVext_real : ∀ w∈Metric.ball w₀ δ,w.im=0→Vext w=0) :
    ∃ r>0,∃ C>0,∀ w∈Metric.ball w₀ r∩QuantumZipper.H,
      ‖fderiv ℝ V w‖≤C ∧ |V w|≤C*w.im := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall w₀ (δ / 2)).exists_bound_of_continuousOn
    ((hVext_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
      (Metric.closedBall_subset_ball (by linarith)))
  refine ⟨δ / 2, by positivity, |M| + 1, by positivity, fun w ⟨hwB, hwH⟩ => ?_⟩
  have hopen_inter : Metric.ball w₀ δ ∩ QuantumZipper.H ∈ 𝓝 w :=
    (isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds ⟨Metric.ball_subset_ball (by linarith) hwB, hwH⟩
  have hev : V =ᶠ[𝓝 w] Vext := Eventually.mono hopen_inter fun u hu => hVext_eq u hu
  rw [hev.fderiv_eq, hVext_eq w ⟨Metric.ball_subset_ball (by linarith) hwB, hwH⟩]
  have h1 : ‖fderiv ℝ Vext w‖ ≤ |M| + 1 :=
    (hM w (Metric.ball_subset_closedBall hwB)).trans (by linarith [le_abs_self M])
  refine ⟨h1, ?_⟩
  -- MVT along vertical segment from `(w.re : ℂ)` to `w` inside `closedBall w₀ (δ / 2)`!
  have hseg_in : ∀ t ∈ Icc (0 : ℝ) w.im, ((w.re : ℂ) + (t : ℂ) * I) ∈ Metric.closedBall w₀ (δ / 2) := fun t ht => by
    have hw_dist : ‖w - w₀‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hwB
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hnsq : ‖((w.re : ℂ) + (t : ℂ) * I) - w₀‖ ^ 2 ≤ ‖w - w₀‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im, mul_zero, add_zero, hw0_im, sub_zero]
      nlinarith [ht.1, ht.2]
    exact (le_of_sq_le_sq hnsq (norm_nonneg _)).trans hw_dist.le
  let seg : ℝ → ℝ := fun t => Vext ((w.re : ℂ) + (t : ℂ) * I)
  have hmvt := (convex_Icc (0 : ℝ) w.im).norm_image_sub_le_of_norm_deriv_le
    (f := seg) (C := |M| + 1)
    (fun t ht => by
      have hd := ((hVext_cd.contDiffAt (isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (by linarith) (hseg_in t ht)))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_const t (w.re : ℂ)).add (Complex.ofRealCLM.hasDerivAt.mul_const I))
      exact hd.differentiableAt)
    (fun t ht => by
      have hd := ((hVext_cd.contDiffAt (isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (by linarith) (hseg_in t ht)))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_const t (w.re : ℂ)).add (Complex.ofRealCLM.hasDerivAt.mul_const I))
      have hd' : HasDerivAt seg (fderiv ℝ Vext ((w.re : ℂ) + (t : ℂ) * I) I) t := hd
      rw [hd'.deriv, Real.norm_eq_abs]
      have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ Vext ((w.re : ℂ) + (t : ℂ) * I)) I
      rw [Complex.norm_I, mul_one, Real.norm_eq_abs] at hle
      exact hle.trans ((hM _ (hseg_in t ht)).trans (by linarith [le_abs_self M])))
    (left_mem_Icc.2 (show 0 < w.im from hwH).le) (right_mem_Icc.2 (show 0 < w.im from hwH).le)
  have hseg0 : seg 0 = 0 := by
    dsimp only [seg]
    exact hVext_real _ (Metric.closedBall_subset_ball (by linarith)
      (hseg_in 0 (left_mem_Icc.2 (show 0 < w.im from hwH).le))) (by simp)
  have hseg_end : seg w.im = Vext w := by
    dsimp only [seg]; congr 1; apply Complex.ext <;> simp
  rw [hseg_end, hseg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < w.im from hwH)] at hmvt
  exact hmvt

end IGBlueprint.Lib.N25_6

import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinWinArea

/-!
# Node 76.1: the window property of the Dirichlet field of the disk on the diameter

`line_window`: the doubled circle averages have the same concentric increments as the free field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1VagueLocal N76_1FreeWindowCore N76_1FreeTransferArea N76_1FreeTransferLength N76_1CirclePatch
  N76_1ProcessLaw QuantumZipper.E6 QuantumZipper.SWCore

theorem mem_dWin {z : ℂ} : z ∈ points dWin ↔ ‖z‖ < 1 := by
  rw [N21_1Pair.points_diskWin]
  simp [D]

theorem line_ball {x : ℝ} (hx : x ∈ unitI) :
    closedBall (x : ℂ) (coarseRad unitI x) ⊆ points dWin := by
  have hR := coarseRad_pos isOpen_unitI compl_nonempty_unitI hx
  have h := closedBall_coarseRad_subset isOpen_unitI compl_nonempty_unitI hx
  set R := coarseRad unitI x
  have h1 : x + R ∈ unitI := h (by rw [mem_closedBall, Real.dist_eq]; simp [abs_of_pos hR])
  have h2 : x - R ∈ unitI := h (by rw [mem_closedBall, Real.dist_eq]; simp [abs_of_pos hR])
  intro z hz
  rw [mem_dWin]
  have h3 : ‖z - x‖ ≤ R := by simpa [dist_eq_norm] using hz
  have h4 : ‖z‖ ≤ ‖z - x‖ + ‖(x : ℂ)‖ := by simpa using norm_add_le (z - x) (x : ℂ)
  have h5 : ‖(x : ℂ)‖ < 1 - R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [h2.1], by linarith [h1.2]⟩
  linarith

theorem line_safe {p : ℝ × ℝ} (hp : p ∈ safeDomain unitI) : ((p.1 : ℂ), p.2) ∈ circleDomain dWin :=
  ⟨hp.2.1, (closedBall_subset_closedBall hp.2.2).trans (line_ball hp.1)⟩

theorem line_cont {h : Fld dWin} (hh : CircleGood h) :
    ContinuousOn (fun p : ℝ × ℝ => quantumCircle h (p.1 : ℂ) p.2) (safeDomain unitI) := by
  have h2 : ContinuousOn (fun p : ℂ × ℝ => quantumCircle h p.1 p.2) (circleDomain dWin) := hh.2
  generalize hg : (fun p : ℂ × ℝ => quantumCircle h p.1 p.2) = g at h2
  have h3 : (fun p : ℝ × ℝ => quantumCircle h (p.1 : ℂ) p.2) = fun p => g ((p.1 : ℂ), p.2) := by
    rw [← hg]
  rw [h3]
  have h1 : ContinuousOn (fun p : ℝ × ℝ => ((p.1 : ℂ), p.2)) (safeDomain unitI) :=
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd).continuousOn
  exact h2.comp h1 fun p hp => line_safe hp

/-- Doubling a Gaussian process. -/
theorem double_law {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {B : ℕ → Ω → ℝ}
    {k : ℕ → ℕ → ℝ} (h1 : ∀ t, Measurable (B t)) (h2 : IsGaussianProcess B Q)
    (h3 : ∀ t, ∫ h, B t h ∂Q = 0) (h4 : ∀ t t', cov[B t, B t'; Q] = k t t') :
    (∀ t, Measurable fun h => √2 * B t h) ∧ IsGaussianProcess (fun t h => √2 * B t h) Q ∧
      (∀ t, ∫ h, √2 * B t h ∂Q = 0) ∧
      ∀ t t', cov[fun h => √2 * B t h, fun h => √2 * B t' h; Q] = 2 * k t' t := by
  refine ⟨fun t => (h1 t).const_mul _, h2.smul fun _ => √2, fun t => ?_, fun t t' => ?_⟩
  · rw [integral_const_mul, h3, mul_zero]
  · rw [covariance_const_mul_left, covariance_const_mul_right, covariance_comm, h4, ← mul_assoc,
      Real.mul_self_sqrt (by norm_num)]

/-- **Step 5** from the good circles. -/
theorem line_window (hgood : ∀ᵐ h ∂gffLaw dWin 0, CircleGood h) : StepLineWindow := by
  rintro γ ⟨hγ, hγ2⟩
  refine ⟨swC (γ / √2), swC' (γ / √2), tendsto_swC _, tendsto_swC' _, ?_⟩
  have hIo := isOpen_unitI
  have hIc := compl_nonempty_unitI
  have hadm : ZBAdmissible dWin := zbAdmissible_of_isBounded isBounded_dWin
  have hprob : IsProbabilityMeasure (gffLaw dWin 0) :=
    N25_2.isProbabilityMeasure_gffLaw hadm locallyIntegrableOn_zero
  obtain ⟨Ω, _, P, X, hP, hX⟩ := exists_freeGFF
  obtain ⟨e, heS, hd⟩ := exists_params nonempty_unitI
  let R : ℝ → ℝ := coarseRad unitI
  let x : ℕ → ℝ := fun t => (e t).1
  let s : ℕ → ℝ := fun t => min (e t).2 (R (e t).1)
  let S : ℕ → ℝ := fun t => R (e t).1
  have hS : ∀ t, 0 < S t := fun t => coarseRad_pos hIo hIc (heS t).1
  have hs : ∀ t, 0 < s t := fun t => lt_min (heS t).2 (hS t)
  have hsS : ∀ t, s t ≤ S t := fun t => min_le_right _ _
  obtain ⟨a1, a2, a3, a4⟩ := free_law hX (x := fun t => (x t : ℂ))
    (fun t => by simp [Hbar]) hs hS
  obtain ⟨b1, b2, b3, b4⟩ := dir_law hadm (hgood.mono fun h hh => hh.1) (x := fun t => (x t : ℂ))
    hs hsS fun t => line_ball (heS t).1
  obtain ⟨c1, c2, c3, c4⟩ := double_law b1 b2 b3 b4
  have hlaw := path_law_eq a2 c2 a1 c1 a3 c3 fun t t' => by
    rw [a4, integral_cc_real, integral_cc_real, c4]
    unfold jj
    ring
  have hfree : ∀ᵐ ω ∂P, ∃ μ, HasWindowProperty volume unitI (γ / 2) (γ ^ 2 / 4) (swC (γ / √2))
      (swC' (γ / √2)) (fun (z : ℝ) r => evalReg (X ω) (foldedCircle (z : ℂ) (min r (R z))) -
        evalReg (X ω) (foldedCircle (z : ℂ) (R z))) μ := by
    filter_upwards [ae_free_line hX hγ hγ2] with ω hμ
    exact window_inc hIo hIc (hasWindow_restrict isOpen_univ hIo (subset_univ _) hμ)
  have hcont : ∀ᵐ h ∂gffLaw dWin 0, ContinuousOn
      (fun p : ℝ × ℝ => √2 * quantumCircle h (p.1 : ℂ) p.2) (safeDomain unitI) := by
    filter_upwards [hgood] with h hh
    exact continuousOn_const.mul (line_cont hh)
  have h := window_transfer (vol := volume) hIo (a := γ / 2) (b := γ ^ 2 / 4) (c := swC (γ / √2))
    (c' := swC' (γ / √2)) heS hd (P := P) (Q := gffLaw dWin 0)
    (A := fun ω (z : ℝ) r => evalReg (X ω) (foldedCircle (z : ℂ) (min r (R z))) -
        evalReg (X ω) (foldedCircle (z : ℂ) (R z)))
    (B := fun h (z : ℝ) r => √2 * (quantumCircle h (z : ℂ) (min r (R z)) -
      quantumCircle h (z : ℂ) (R z)))
    (measurable_pi_iff.2 a1).aemeasurable
    (measurable_pi_iff.2 c1).aemeasurable hlaw
    (hcont.mono fun h hh => (continuousOn_inc
      (Y := fun (z : ℝ) r => √2 * quantumCircle h (z : ℂ) r) hIo hIc hh).congr
      fun p _ => mul_sub _ _ _) hfree
  filter_upwards [h, hcont] with h ⟨μ, hμ⟩ hh
  refine window_clamp (Y := fun (z : ℝ) r => √2 * quantumCircle h (z : ℂ) r) hIo hIc hh ?_ (μ := μ)
  exact hasWindow_congr hIo (fun x _ r _ => (mul_sub _ _ _).symm) hμ

end IGBlueprint.Lib.N76_1Fin

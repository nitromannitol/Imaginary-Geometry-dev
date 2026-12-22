import IGBlueprint.Lib.N22_1MdualSmooth
import IGBlueprint.Lib.N22_1FinDictB
import IGBlueprint.Lib.N22_1FinGerm
import IGBlueprint.Lib.N21_3FinNoise

/-!
# Node 22.1: the mean of an admissible ray in the dual of the Green norm

`mean_dual`: for a compact set `F` containing the trace, the mean of the ray pairs continuously, in
the Green norm of the complement of `F`, with the tests supported away from a neighbourhood of `F`.
The mean agrees almost everywhere off the trace with a smooth function `G` (`exists_smooth`) whose
gradient is `O(‖z‖⁻²)` at infinity (`extMean_far`). With a cutoff `ψ` near `F` and the logarithmic
cutoffs `logInf` at infinity, the functions `logInf (1 - ψ) G` have bounded energy
(`energy_bound`), and the claim is the duality bound `sq_int_le`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Mdual

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin
open LQGMetric.MarkovGermVer
open scoped ContDiff

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

/-- Functions with gradient `O(‖z‖⁻²)`: square integrable gradient and a global bound. -/
theorem far_integrable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) {C R : ℝ} (hR : 0 < R)
    (hfar : ∀ z : ℂ, R ≤ ‖z‖ → |g z| ≤ C ∧ ‖fderiv ℝ g z‖ ≤ C / ‖z‖ ^ 2) :
    (∃ B, 0 ≤ B ∧ ∀ z, |g z| ≤ B) ∧ Integrable fun z => ‖fderiv ℝ g z‖ ^ 2 := by
  have hcd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hK := isCompact_closedBall (0 : ℂ) (max R 1)
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => (1 + ‖z‖) ^ 2 * ‖fderiv ℝ g z‖) (by fun_prop)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hfar (R : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hR.le])).1
  have hcase : ∀ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) (max R 1) ∨ (R ≤ ‖z‖ ∧ 1 ≤ ‖z‖) := fun z => by
    by_cases h : ‖z‖ ≤ max R 1
    · exact Or.inl (mem_closedBall_zero_iff.2 h)
    · rw [not_le, max_lt_iff] at h
      exact Or.inr ⟨h.1.le, h.2.le⟩
  refine ⟨⟨max |B₁| C, hC.trans (le_max_right _ _), fun z => ?_⟩, ?_⟩
  · rcases hcase z with h | h
    · exact ((hB₁ z h).trans (le_abs_self _)).trans (le_max_left _ _)
    · exact (hfar z h.1).1.trans (le_max_right _ _)
  set B := max |B₂| (4 * C) with hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have hb : ∀ z : ℂ, (1 + ‖z‖) ^ 2 * ‖fderiv ℝ g z‖ ≤ B := fun z => by
    rcases hcase z with h | h
    · exact (((le_abs_self _).trans (hB₂ z h)).trans (le_abs_self _)).trans (le_max_left _ _)
    · have hz : 0 < ‖z‖ := by linarith [h.2]
      have h1 := (hfar z h.1).2
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : (1 + ‖z‖) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith [h.2]
      calc (1 + ‖z‖) ^ 2 * ‖fderiv ℝ g z‖ ≤ 4 * ‖z‖ ^ 2 * ‖fderiv ℝ g z‖ := by gcongr
        _ = 4 * (‖fderiv ℝ g z‖ * ‖z‖ ^ 2) := by ring
        _ ≤ 4 * C := by linarith
        _ ≤ B := le_max_right _ _
  have hi : Integrable (fun z : ℂ => (1 + ‖z‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
  refine (hi.const_mul (B ^ 2)).mono' (hcd.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have hp : 0 < 1 + ‖z‖ := by positivity
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg hp.le,
    show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc ‖fderiv ℝ g z‖ ^ 2 * (1 + ‖z‖) ^ 4 = ((1 + ‖z‖) ^ 2 * ‖fderiv ℝ g z‖) ^ 2 := by ring
    _ ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) (hb z) 2

/-- **Logarithmic cutoffs keep the energy bounded.** -/
theorem energy_bound {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) {B : ℝ} (hB : ∀ z, |g z| ≤ B)
    (hi : Integrable fun z => ‖fderiv ℝ g z‖ ^ 2) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      gradEnergy (fun z => logInf ((n : ℝ) + 4) (((n : ℝ) + 4) ^ 2) z * g z) ≤ M := by
  have hpi := Real.pi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hI : 0 ≤ ∫ z, ‖fderiv ℝ g z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  set L := 2 * π * QuantumZipper.K3.logCutoffConst ^ 2 / Real.log 2 with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨(2 * π)⁻¹ * (2 * (∫ z, ‖fderiv ℝ g z‖ ^ 2) + 2 * B ^ 2 * L), by positivity, fun n => ?_⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hr : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have h2r : 2 * ((n : ℝ) + 4) < ((n : ℝ) + 4) ^ 2 := by nlinarith
  set lam := logInf ((n : ℝ) + 4) (((n : ℝ) + 4) ^ 2) with hlam
  have hls : ContDiff ℝ ∞ lam := contDiff_logInf hr h2r
  have hlc : HasCompactSupport lam := hasCompactSupport_logInf hr h2r
  have hli : Integrable fun z => ‖fderiv ℝ lam z‖ ^ 2 := integrable_norm_fderiv_sq hls hlc
  have hle : ∫ z, ‖fderiv ℝ lam z‖ ^ 2 ≤ L := by
    refine (integral_norm_fderiv_logInf_sq_le hr h2r).trans ?_
    have e : ((n : ℝ) + 4) ^ 2 / (2 * ((n : ℝ) + 4)) = ((n : ℝ) + 4) / 2 := by field_simp
    rw [e, hL]
    have : Real.log 2 ≤ Real.log (((n : ℝ) + 4) / 2) := Real.log_le_log two_pos (by linarith)
    gcongr
  have hpt : ∀ z, ‖fderiv ℝ (fun z => lam z * g z) z‖ ^ 2 ≤
      2 * ‖fderiv ℝ g z‖ ^ 2 + 2 * B ^ 2 * ‖fderiv ℝ lam z‖ ^ 2 := fun z => by
    have e : fderiv ℝ (fun z => lam z * g z) z = lam z • fderiv ℝ g z + g z • fderiv ℝ lam z :=
      fderiv_fun_mul (hls.differentiable (by simp) z) (hg.differentiable (by simp) z)
    rw [e]
    have h01 := logInf_mem_Icc ((n : ℝ) + 4) (((n : ℝ) + 4) ^ 2) z
    have n1 : ‖lam z • fderiv ℝ g z‖ ≤ ‖fderiv ℝ g z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h01.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h01.2
    have n2 : ‖g z • fderiv ℝ lam z‖ ≤ B * ‖fderiv ℝ lam z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
    have n3 := (norm_add_le (lam z • fderiv ℝ g z) (g z • fderiv ℝ lam z)).trans (add_le_add n1 n2)
    have n4 := pow_le_pow_left₀ (norm_nonneg _) n3 2
    nlinarith [sq_nonneg (‖fderiv ℝ g z‖ - B * ‖fderiv ℝ lam z‖)]
  have hint := integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
    ((hi.const_mul 2).add (hli.const_mul (2 * B ^ 2))) (Eventually.of_forall hpt)
  have e2 : ∫ z, (2 * ‖fderiv ℝ g z‖ ^ 2 + 2 * B ^ 2 * ‖fderiv ℝ lam z‖ ^ 2) =
      2 * (∫ z, ‖fderiv ℝ g z‖ ^ 2) + 2 * B ^ 2 * ∫ z, ‖fderiv ℝ lam z‖ ^ 2 := by
    rw [integral_add (hi.const_mul 2) (hli.const_mul _), integral_const_mul, integral_const_mul]
  unfold gradEnergy
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (hint.trans (le_of_eq e2)).trans ?_
  gcongr

/-- The complement of a compact set containing the trace is anchored. -/
theorem anch_of_trace {F : Set ℂ} (hF : IsCompact F) {e : PlaneRay} {s : ℝ} (hg : e.geometricTo s)
    (hs : e.trace s ⊆ F) : Anch ⟨Fᶜ, hF.isClosed.isOpen_compl⟩ := by
  have hH := N24_3Fin.hull_trace hg le_rfl
  obtain ⟨z, hz, hz0⟩ := hH.nontriv.exists_ne 0
  exact (anch_compl hH.comp.isClosed hH.conn hH.zero ⟨z, hz, hz0⟩).mono (compl_subset_compl.2 hs)

/-- **The mean of an admissible ray is bounded in the Green norm on tests away from the trace.** -/
theorem mean_dual (hp : p.good) {F : Set ℂ} (hF : IsCompact F) {e : PlaneRay} {s : ℝ}
    (he : e.admissibleTo s) (hs : e.trace s ⊆ F) {W : Set ℂ} (hW : IsOpen W) (hFW : F ⊆ W) :
    ∃ C : ℝ, ∀ ξ : TestC, (∀ z ∈ W, ξ z = 0) →
      (∫ z, e.mean p s z * ξ z) ^ 2 ≤ C * greenCov Fᶜ ξ ξ := by
  have _ := hp
  have hA := anch_of_trace hF he.1 hs
  have hAne : ((⟨Fᶜ, hF.isClosed.isOpen_compl⟩ : Opens ℂ) : Set ℂ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : F = univ := compl_empty_iff.1 h
    exact noncompact_univ ℂ (h1 ▸ hF)
  obtain ⟨G, hGs, hGm, hGe⟩ := exists_smooth he.1 p
  obtain ⟨C, R, hC, hR, hfar⟩ := extMean_far (rd_of he.1 le_rfl) p
  obtain ⟨ψ, hψ, hψc, hψW, W₂, hW₂, hFW₂, hψ1⟩ := exists_mult hF hW hFW
  have hFo : ∀ z ∉ F, z ∈ e.outside s := fun z hz h => hz (hs h)
  have hOo := isOpen_out he.1
  set g : ℂ → ℝ := fun z => (1 - ψ z) * G z with hg
  have hg0 : ∀ z ∈ W₂, g z = 0 := fun z hz => by
    show (1 - ψ z) * G z = 0
    rw [hψ1 z hz]; ring
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ W₂
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hW₂.mem_nhds hz) hg0)
    · exact hψ.one_sub.smooth.contDiffAt.mul
        (hGs.contDiffAt (hOo.mem_nhds (hFo z fun h => hz (hFW₂ h))))
  -- the behaviour at infinity
  obtain ⟨R', hR'⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hOe := isOpen_ext (rd_of he.1 le_rfl)
  have hgfar : ∀ z : ℂ, max R (R' + 1) ≤ ‖z‖ → |g z| ≤ C ∧ ‖fderiv ℝ g z‖ ≤ C / ‖z‖ ^ 2 :=
    fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hfar z ((le_max_left _ _).trans hz)
      have hzt : z ∉ tsupport ψ := fun h => by
        have := mem_closedBall_zero_iff.1 (hR' h)
        linarith [(le_max_right R (R' + 1)).trans hz]
      have hev : g =ᶠ[𝓝 z] e.extMean p s := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hzt, hOe.mem_nhds h1] with w hw hwe
        show (1 - ψ w) * G w = _
        rw [image_eq_zero_of_notMem_tsupport hw, hGe w hwe]; ring
      rw [hev.self_of_nhds, hev.fderiv_eq]
      exact ⟨h2, h3⟩
  obtain ⟨⟨B, -, hB⟩, hi⟩ := far_integrable hgs (lt_max_of_lt_left hR) hgfar
  obtain ⟨M, -, hM⟩ := energy_bound hgs hB hi
  refine ⟨M, fun ξ hξ => ?_⟩
  obtain ⟨Rξ, hRξ⟩ := ξ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_ge Rξ
  have hr : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have h2r : 2 * ((n : ℝ) + 4) < ((n : ℝ) + 4) ^ 2 := by
    nlinarith [n.cast_nonneg (α := ℝ)]
  set lam := logInf ((n : ℝ) + 4) (((n : ℝ) + 4) ^ 2) with hlam
  have hmem : (fun z => lam z * g z) ∈
      QuantumZipper.zeroSpace ((⟨Fᶜ, hF.isClosed.isOpen_compl⟩ : Opens ℂ) : Set ℂ) := by
    refine ⟨(contDiff_logInf hr h2r).mul hgs, (hasCompactSupport_logInf hr h2r).mul_right,
      fun z hz hzF => ?_⟩
    have h1 : tsupport g ⊆ W₂ᶜ := closure_minimal (fun w hw hwW => hw (hg0 w hwW))
      hW₂.isClosed_compl
    exact h1 (tsupport_mul_subset_right hz) (hFW₂ hzF)
  have h1 := sq_int_le hA hAne ξ ⟨_, hmem⟩
  have e1 : ∫ z, lam z * g z * ξ z = ∫ z, e.mean p s z * ξ z := by
    refine integral_congr_ae ?_
    filter_upwards [hGm] with z hz
    by_cases h0 : ξ z = 0
    · simp only [h0, mul_zero]
    · have hzW : z ∉ W := fun h => h0 (hξ z h)
      have hzF : z ∉ F := fun h => hzW (hFW h)
      have hzR : ‖z‖ ≤ Rξ := mem_closedBall_zero_iff.1 (hRξ (subset_tsupport _ h0))
      have e2 : lam z = 1 := logInf_eq_one hr h2r (by linarith [n.cast_nonneg (α := ℝ)])
      show lam z * ((1 - ψ z) * G z) * ξ z = _
      rw [e2, image_eq_zero_of_notMem_tsupport fun h => hzW (hψW h), hz (hFo z hzF)]
      ring
  replace h1 : (∫ z, lam z * g z * ξ z) ^ 2 ≤ greenCov Fᶜ ξ ξ * _ := h1
  rw [e1, en_eq_grad hmem] at h1
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hM n) (gc_nonneg hA hAne ξ)

end IGBlueprint.Lib.N22_1Mdual

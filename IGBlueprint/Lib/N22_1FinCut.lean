import IGBlueprint.Lib.N22_1FinGreenB
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Node 22.1: multiplication by a smooth cutoff

Multiplication by a smooth function with values in `[0, 1]` and compactly supported gradient is
bounded in energy on functions vanishing off an anchored open set (`Mult.energy`). By duality the
same holds for the Green form of tests (`gc_mul`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal RealInnerProductSpace ContDiff

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 LQGMetric.MarkovZB LQGMetric.MarkovNorm

variable {A B : Opens ℂ}

/-- a smooth cutoff -/
structure Mult (ψ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  mem : ∀ z, ψ z ∈ Icc (0 : ℝ) 1
  cpt : HasCompactSupport (fderiv ℝ ψ)

theorem Mult.one_sub {ψ : ℂ → ℝ} (h : Mult ψ) : Mult fun z => 1 - ψ z := by
  refine ⟨contDiff_const.sub h.smooth, fun z => ⟨by linarith [(h.mem z).2], by linarith [(h.mem z).1]⟩, ?_⟩
  have e : fderiv ℝ (fun z => 1 - ψ z) = fun z => -fderiv ℝ ψ z := by
    funext z; exact fderiv_const_sub 1
  rw [e]
  refine HasCompactSupport.intro h.cpt.isCompact fun z hz => ?_
  show -fderiv ℝ ψ z = 0
  rw [image_eq_zero_of_notMem_tsupport hz, neg_zero]

theorem Mult.of_compact {ψ : ℂ → ℝ} (hs : ContDiff ℝ ∞ ψ) (hm : ∀ z, ψ z ∈ Icc (0 : ℝ) 1)
    (hc : HasCompactSupport ψ) : Mult ψ := ⟨hs, hm, hc.fderiv ℝ⟩

/-- the product with a test -/
def mulT (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ζ : TestC) : TestC :=
  ⟨fun z => ψ z * ζ z, hψ.mul ζ.contDiff, ζ.hasCompactSupport.mul_left, subset_univ _⟩

theorem mulT_apply (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ζ : TestC) (z : ℂ) :
    mulT ψ hψ ζ z = ψ z * ζ z := rfl

theorem tsupport_mulT_left (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ζ : TestC) :
    tsupport (mulT ψ hψ ζ) ⊆ tsupport ψ := tsupport_mul_subset_left

theorem tsupport_mulT_right (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (ζ : TestC) :
    tsupport (mulT ψ hψ ζ) ⊆ tsupport ζ := tsupport_mul_subset_right

theorem Mult.energy {ψ : ℂ → ℝ} (h : Mult ψ) (hA : Anch A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f ∈ zeroSpace (A : Set ℂ), gradEnergy (fun z => ψ z * f z) ≤ C * En A f := by
  have hcd : Continuous (fderiv ℝ ψ) := h.smooth.continuous_fderiv (by simp)
  obtain ⟨L, hL⟩ := h.cpt.exists_bound_of_continuous hcd
  obtain ⟨R, hR⟩ := h.cpt.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C, hC, hloc⟩ := hA.local_bound R
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hpi := Real.pi_pos
  refine ⟨2 + (2 * π)⁻¹ * (2 * L ^ 2 * C), by positivity, fun f hf => ?_⟩
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hi : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := MarkovGermVer.integrable_norm_fderiv_sq hf.1 hf.2.1
  have hi2 : IntegrableOn (fun z => f z ^ 2) (Metric.closedBall 0 R) :=
    ((hf1.continuous.pow 2).continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  have hi2' : Integrable ((Metric.closedBall (0 : ℂ) R).indicator fun z => f z ^ 2) :=
    hi2.integrable_indicator Metric.isClosed_closedBall.measurableSet
  have hpt : ∀ z, ‖fderiv ℝ (fun z => ψ z * f z) z‖ ^ 2 ≤ 2 * ‖fderiv ℝ f z‖ ^ 2 +
      2 * L ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator (fun z => f z ^ 2) z := fun z => by
    have e : fderiv ℝ (fun z => ψ z * f z) z = ψ z • fderiv ℝ f z + f z • fderiv ℝ ψ z :=
      fderiv_fun_mul (h.smooth.differentiable (by simp) z) (hf1.differentiable (by simp) z)
    rw [e]
    have n1 : ‖ψ z • fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.mem z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h.mem z).2
    have n2 : ‖f z • fderiv ℝ ψ z‖ ^ 2 ≤
        L ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator (fun z => f z ^ 2) z := by
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
      · rw [indicator_of_mem hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hL z) 2) (sq_nonneg _)
      · have : fderiv ℝ ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hs => hz (hR hs)
        rw [this, smul_zero, norm_zero, indicator_of_notMem hz]; simp
    have n3 := norm_add_le (ψ z • fderiv ℝ f z) (f z • fderiv ℝ ψ z)
    have n4 := pow_le_pow_left₀ (norm_nonneg _) n3 2
    have n5 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    nlinarith [sq_nonneg (‖ψ z • fderiv ℝ f z‖ - ‖f z • fderiv ℝ ψ z‖)]
  have hint := integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
    ((hi.const_mul 2).add (hi2'.const_mul (2 * L ^ 2))) (Eventually.of_forall hpt)
  have e2 : ∫ z, (2 * ‖fderiv ℝ f z‖ ^ 2 +
      2 * L ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator (fun z => f z ^ 2) z) =
      2 * (∫ z, ‖fderiv ℝ f z‖ ^ 2) + 2 * L ^ 2 * ∫ z in Metric.closedBall (0 : ℂ) R, f z ^ 2 := by
    rw [integral_add (hi.const_mul 2) (hi2'.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator Metric.isClosed_closedBall.measurableSet]
  have h1 : gradEnergy (fun z => ψ z * f z) ≤ (2 * π)⁻¹ * (2 * (∫ z, ‖fderiv ℝ f z‖ ^ 2) +
      2 * L ^ 2 * ∫ z in Metric.closedBall (0 : ℂ) R, f z ^ 2) := by
    unfold gradEnergy
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← e2]; exact hint
  refine h1.trans ?_
  have h2 : (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 = En A f := (en_eq_grad hf).symm
  calc _ = 2 * ((2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2) +
        (2 * π)⁻¹ * (2 * L ^ 2) * ∫ z in Metric.closedBall (0 : ℂ) R, f z ^ 2 := by ring
    _ ≤ 2 * En A f + (2 * π)⁻¹ * (2 * L ^ 2) * (C * En A f) := by
        rw [h2]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hloc f hf) (by positivity))
    _ = _ := by ring

theorem mul_mem_zs {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (A : Set ℂ))
    {S : Set ℂ} (hs : tsupport ψ ∩ tsupport f ⊆ S) : (fun z => ψ z * f z) ∈ zeroSpace S :=
  ⟨hψ.mul hf.1, hf.2.1.mul_left, fun _ hz =>
    hs ⟨tsupport_mul_subset_left hz, tsupport_mul_subset_right hz⟩⟩

/-- **Cutoffs of tests are bounded in the Green form.** -/
theorem gc_mul (hA : Anch A) (hAne : (A : Set ℂ).Nonempty) (hB : Anch B)
    (hBne : (B : Set ℂ).Nonempty) {ψ : ℂ → ℝ} (hψ : Mult ψ)
    (hBA : ∀ f ∈ zeroSpace (B : Set ℂ), (fun z => ψ z * f z) ∈ zeroSpace (A : Set ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : TestC,
      greenCov B (mulT ψ hψ.smooth ζ) (mulT ψ hψ.smooth ζ) ≤ C * greenCov A ζ ζ := by
  obtain ⟨C, hC, hE⟩ := hψ.energy hB
  refine ⟨C, hC, fun ζ => gc_le hB hBne (mul_nonneg hC (gc_nonneg hA hAne ζ)) fun f => ?_⟩
  have h1 := sq_int_le hA hAne ζ ⟨_, hBA f.1 f.2⟩
  have e : ∫ z, (ψ z * f.1 z) * ζ z = ∫ z, f.1 z * mulT ψ hψ.smooth ζ z :=
    integral_congr_ae (Eventually.of_forall fun z => by
      show ψ z * f.1 z * ζ z = f.1 z * (ψ z * ζ z); ring)
  rw [← e]
  refine h1.trans ?_
  rw [mul_comm C, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (gc_nonneg hA hAne ζ)
  rw [en_eq_grad (hBA f.1 f.2)]
  exact hE f.1 f.2

/-- A smooth cutoff between a compact set and an open set. -/
theorem exists_mult {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ ψ : ℂ → ℝ, Mult ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O ∧
      ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ z ∈ W, ψ z = 1 := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨L', hL', hKL', hLL'⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨f, hf, hr, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) (s := (interior L)ᶜ) (t := L') isOpen_interior.isClosed_compl
    hL'.isClosed (disjoint_compl_left_iff_subset.2 hLL')
  have hts : tsupport f ⊆ L := closure_minimal (fun z hz => by
    by_contra hzL
    exact hz ((h0 z).1 fun h => hzL (interior_subset h))) hL.isClosed
  have hc : HasCompactSupport f := hL.of_isClosed_subset (isClosed_tsupport f) hts
  exact ⟨f, Mult.of_compact hf (fun z => hr (mem_range_self z)) hc, hc, hts.trans hLO,
    interior L', isOpen_interior, hKL', fun z hz => (h1 z).1 (interior_subset hz)⟩

end IGBlueprint.Lib.N22_1Fin

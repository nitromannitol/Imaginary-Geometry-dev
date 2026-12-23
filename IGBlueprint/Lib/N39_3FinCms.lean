import IGBlueprint.Lib.N39_3FinCm

/-!
# Node 39.3: the step of Cameron and Martin

`dual_exists`: a shift with a dual bound `L` is the function of a vector of norm at most `|L|`. `cmStep : CMStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3

variable {D : Window}

theorem dual_exists (hD : Bornology.IsBounded (points D)) (hne : (points D).Nonempty) {f : ℂ → ℝ} {L : ℝ} (hf : Dual D f L) :
    ∃ v : EH D, FnOf D f v ∧ ‖v‖ ≤ |L| := by
  have hA := adm_bdd hD
  let ℓ : Test D →ₗ[ℝ] ℝ := (regular D f).toLinearMap
  have h1 : ∀ φ, ‖ℓ φ‖ ≤ |L| * ‖rzL hA hne φ‖ := fun φ => by
    have h2 := hf.2 φ
    rw [← N25_2.regular_apply hf.1, cov_eq hA, real_inner_self_eq_norm_sq, ← mul_pow] at h2
    have h3 := sq_le_sq.1 h2
    rw [abs_mul, abs_norm] at h3
    exact h3
  let T : EH D →L[ℝ] ℝ := ℓ.extendOfNorm (rzL hA hne)
  refine ⟨(InnerProductSpace.toDual ℝ (EH D)).symm T, ⟨hf.1, fun φ => ?_⟩, ?_⟩
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    refine Eq.trans ?_ (LinearMap.extendOfNorm_eq (dense_rz hA hne) ⟨_, h1⟩ φ).symm
    exact (N25_2.regular_apply hf.1 φ).symm
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le (dense_rz hA hne) (abs_nonneg L) h1

section

variable (hD : Bornology.IsBounded (points D)) (hne : (points D).Nonempty)
include hD hne

theorem cs_test (φ : Test D) {S : Set (Fld D)} (hS : MeasurableSet S) :
    (gffLaw D 0).real S ^ 2 ≤ Real.exp (‖rz φ‖ ^ 2) * (∫ h in S, dn φ h ∂gffLaw D 0) * ∫ h in S, dn (-φ) h ∂gffLaw D 0 := by
  have hA := adm_bdd hD
  have hp := prob_zero hA
  have hneg : rz (-φ) = -rz φ := (rzL hA hne).map_neg φ
  have h0 : ∀ h : Fld D, Real.exp (‖rz φ‖ ^ 2) * (dn φ h * dn (-φ) h) = 1 := fun h => by
    rw [dn_mul hD hne, hneg, inner_neg_right, real_inner_self_eq_norm_sq, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul, add_neg_cancel]
    unfold dn
    rw [map_zero, cov_eq hA, show rz (0 : Test D) = 0 from (rzL hA hne).map_zero, inner_zero_left]
    simp
  set c := Real.exp (‖rz φ‖ ^ 2) with hc
  have i1 := (dn_int hD hne φ).1.integrableOn (s := S)
  have i2 := (dn_int hD hne (-φ)).1.integrableOn (s := S)
  have h1 : ∀ t : ℝ, 0 ≤ (∫ h in S, dn φ h ∂gffLaw D 0) * (t * t) + (-2 * (gffLaw D 0).real S) * t +
      c * ∫ h in S, dn (-φ) h ∂gffLaw D 0 := fun t => by
    have h2 : 0 ≤ ∫ h in S, (dn φ h * (t * t) + -2 * t + c * dn (-φ) h) ∂gffLaw D 0 := by
      refine setIntegral_nonneg hS fun h _ => ?_
      have h3 := h0 h
      have h4 : 0 < dn φ h := Real.exp_pos _
      have h5 : dn φ h * (t * t) + -2 * t + c * dn (-φ) h = dn φ h * (t - c * dn (-φ) h) ^ 2 := by
        linear_combination (2 * t - c * dn (-φ) h) * h3
      rw [h5]; positivity
    have e : ∫ h in S, (dn φ h * (t * t) + -2 * t + c * dn (-φ) h) ∂gffLaw D 0 =
        (∫ h in S, dn φ h ∂gffLaw D 0) * (t * t) + (-2 * (gffLaw D 0).real S) * t + c * ∫ h in S, dn (-φ) h ∂gffLaw D 0 := by
      refine ((integral_add ((i1.mul_const _).add (integrable_const _)) (i2.const_mul _)).trans
        (congrArg (· + _) (integral_add (i1.mul_const _) (integrable_const _)))).trans ?_
      rw [integral_mul_const, integral_const_mul c]
      simp; ring
    rwa [e] at h2
  have h2 := discrim_le_zero h1
  unfold discrim at h2
  nlinarith

theorem set_lim {φ : ℕ → Test D} {ρ : Lp ℝ 2 (gffLaw D 0)} (h : Tendsto (fun n => dv hD hne (φ n)) atTop (𝓝 ρ)) {S : Set (Fld D)}
    (hS : MeasurableSet S) : Tendsto (fun n => ∫ h in S, dn (φ n) h ∂gffLaw D 0) atTop (𝓝 (∫ h in S, ρ h ∂gffLaw D 0)) := by
  have hp := prob_zero (adm_bdd hD)
  have hT := (tendsto_const_nhds (x := indicatorConstLp 2 hS (measure_ne_top (gffLaw D 0) S) (1 : ℝ))).inner (𝕜 := ℝ) h
  rw [L2.inner_indicatorConstLp_one] at hT
  refine hT.congr fun n => ?_
  rw [L2.inner_indicatorConstLp_one]
  exact setIntegral_congr_ae hS ((dn_memLp hD hne (φ n)).coeFn_toLp.mono fun h hh _ => hh)

end

theorem cmStep : CMStep := by
  intro D hD hne f L hf
  have hA := adm_bdd hD
  have hp := prob_zero hA
  obtain ⟨v, hv, hvL⟩ := dual_exists hD hne hf
  have hv' : FnOf D (-f) (-v) := ⟨hv.1.neg, fun φ => by
    rw [inner_neg_right, ← hv.2, ← integral_neg]
    exact integral_congr_ae (.of_forall fun z => neg_mul _ _)⟩
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 (dense_rz hA hne v)
  choose φ hφ using hx
  have hl' : Tendsto (fun n => rz (φ n)) atTop (𝓝 v) := hl.congr fun n => (hφ n).symm
  have hln : Tendsto (fun n => rz (-φ n)) atTop (𝓝 (-v)) := hl'.neg.congr fun n => ((rzL hA hne).map_neg (φ n)).symm
  obtain ⟨ρ, a0, a1, -, -, a3⟩ := cm_seq hD hne hl' hv
  obtain ⟨ρ', b0, b1, -, -, b3⟩ := cm_seq hD hne hln hv'
  have hw : ∀ {ρ : Lp ℝ 2 (gffLaw D 0)} {S : Set (Fld D)}, (∀ᵐ h ∂gffLaw D 0, 0 ≤ ρ h) → MeasurableSet S →
      weight (gffLaw D 0) ρ S = ENNReal.ofReal (∫ h in S, ρ h ∂gffLaw D 0) := fun {ρ S} h0 hS => by
    rw [weight, withDensity_apply _ hS, ofReal_integral_eq_lintegral_ofReal ((Lp.memLp ρ).integrable one_le_two).integrableOn
      (ae_restrict_of_ae h0)]
  refine ⟨by rw [a3]; exact withDensity_absolutelyContinuous _ _, fun S B hS _ hSB => ?_⟩
  refine le_trans ?_ (mul_le_mul_right (measure_mono hSB) _)
  have h1 : (gffLaw D 0).real S ^ 2 ≤ Real.exp (‖v‖ ^ 2) * (∫ h in S, ρ h ∂gffLaw D 0) * ∫ h in S, ρ' h ∂gffLaw D 0 := by
    refine ge_of_tendsto (((((Real.continuous_exp.tendsto _).comp (hl'.norm.pow 2))).mul (set_lim hD hne a0 hS)).mul
      (set_lim hD hne b0 hS)) (.of_forall fun n => cs_test hD hne (φ n) hS)
  have p1 : 0 ≤ ∫ h in S, ρ h ∂gffLaw D 0 := integral_nonneg_of_ae (ae_restrict_of_ae a1)
  have p2 : 0 ≤ ∫ h in S, ρ' h ∂gffLaw D 0 := integral_nonneg_of_ae (ae_restrict_of_ae b1)
  have h2 : Real.exp (‖v‖ ^ 2) ≤ Real.exp (L ^ 2) := Real.exp_le_exp.2 (by rw [← sq_abs L]; gcongr)
  have h3 : (gffLaw D 0).real S ^ 2 ≤ Real.exp (L ^ 2) * (∫ h in S, ρ h ∂gffLaw D 0) * ∫ h in S, ρ' h ∂gffLaw D 0 :=
    h1.trans (by gcongr)
  rw [a3, b3, hw a1 hS, hw b1 hS, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← ofReal_measureReal,
    ← ENNReal.ofReal_pow measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal h3

end IGBlueprint.Lib.N39_3Fin

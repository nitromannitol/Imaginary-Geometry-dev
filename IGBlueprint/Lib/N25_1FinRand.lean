import IGBlueprint.Lib.N22_1FinIdxB
import LQGMetric.Field.StandardBorelRange

/-!
# Node 25.1: conditionally Gaussian fields read by random tests

If every fixed test of a random plane distribution is conditionally Gaussian given `G` with the
Green variance of a random domain, then so is a test chosen from `G` (`CG.rand`). The proof uses
the conditional law and the density of a countable list of tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real Distributions

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric N22_1Fin

/-- A sequence of generators converges to a test, for all distributions and all Green forms. -/
theorem exists_gen_seq (φ : TestC) : ∃ j : ℕ → ℕ × ℕ,
    (∀ g : PlaneField, Tendsto (fun k => g (distGen ⊤ (j k))) atTop (𝓝 (g φ))) ∧
    ∀ A : Set ℂ, Pit A → Tendsto (fun k => greenCov A (distGen ⊤ (j k)) (distGen ⊤ (j k))) atTop
      (𝓝 (greenCov A φ φ)) := by
  obtain ⟨n, hn⟩ := exists_exhaustK_superset ⊤ φ.hasCompactSupport.isCompact φ.tsupport_subset
  set K : Compacts ℂ := exhaustK ⊤ n with hK
  let ψ : 𝓓^{⊤}_{K}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn h)⟩
  have hψ : TestFunction.ofSupportedIn (exhaustK_subset ⊤ n) ψ = φ := by ext; rfl
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeqK ⊤ n ψ)
  choose k hk using hu
  have hut' : Tendsto (fun i => denseSeqK ⊤ n (k i)) atTop (𝓝 ψ) := by
    refine hut.congr fun i => (hk i).symm
  refine ⟨fun i => (n, k i), fun g => ?_, fun A hA => ?_⟩
  · have hc : Continuous fun χ : 𝓓^{⊤}_{K}(ℂ, ℝ) =>
        g (TestFunction.ofSupportedIn (exhaustK_subset ⊤ n) χ) :=
      (map_continuous g).comp (TestFunction.ofSupportedInCLM ℝ (exhaustK_subset ⊤ n)).continuous
    have h1 := (hc.tendsto ψ).comp hut'
    rw [hψ] at h1
    exact h1
  · set ι := ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ (E := ℂ) (F := ℝ) (n := ⊤)
      (K := K) with hι
    have h0 : Tendsto (fun i => ‖ι (denseSeqK ⊤ n (k i) - ψ)‖) atTop (𝓝 0) := by
      have hc : Continuous fun χ : 𝓓^{⊤}_{K}(ℂ, ℝ) => ‖ι (χ - ψ)‖ :=
        continuous_norm.comp (ι.continuous.comp (continuous_id.sub continuous_const))
      have h1 := (hc.tendsto ψ).comp hut'
      have h2 : ‖ι (ψ - ψ)‖ = 0 := by rw [sub_self, map_zero, norm_zero]
      rw [h2] at h1
      exact h1
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨C, hC, hCb⟩ := hA.anch.local_bound R
    -- the difference has small variance
    set V : ℝ := (volume (Metric.closedBall (0 : ℂ) R)).toReal with hV
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    have hbound : ∀ i, ‖rz hA.op (distGen ⊤ (n, k i)) - rz hA.op φ‖ ^ 2 ≤
        ‖ι (denseSeqK ⊤ n (k i) - ψ)‖ ^ 2 * V * C := by
      intro i
      set e := ‖ι (denseSeqK ⊤ n (k i) - ψ)‖ with he
      set d : TestC := distGen ⊤ (n, k i) - φ with hd
      have hdv : ∀ z, |d z| ≤ e := fun z => by
        rw [← Real.norm_eq_abs]
        exact BoundedContinuousFunction.norm_coe_le_norm (ι (denseSeqK ⊤ n (k i) - ψ)) z
      have hd0 : ∀ z ∉ Metric.closedBall (0 : ℂ) R, d z = 0 := fun z hz => by
        have hzK : z ∉ (K : Set ℂ) := fun h => hz (hR h)
        show denseSeqK ⊤ n (k i) z - φ z = 0
        have h1 : denseSeqK ⊤ n (k i) z = 0 := (denseSeqK ⊤ n (k i)).zero_on_compl hzK
        have h2 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzK (hn h)
        rw [h1, h2, sub_self]
      rw [← rz_sub hA.anch hA.ne, ← gc_self hA.anch]
      refine gc_le hA.anch hA.ne (by positivity) fun f => ?_
      have hf2 := hCb f.1 f.2
      have hfc : Continuous f.1 := f.2.1.continuous
      have hB : MeasurableSet (Metric.closedBall (0 : ℂ) R) := Metric.isClosed_closedBall.measurableSet
      have hBc : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
      have h1 : ∫ z, f.1 z * d z = ∫ z in Metric.closedBall (0 : ℂ) R, f.1 z * d z := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
        rw [hd0 z hz, mul_zero]
      have i1 : IntegrableOn (fun z => f.1 z ^ 2) (Metric.closedBall (0 : ℂ) R) :=
        (hfc.pow 2).continuousOn.integrableOn_compact hBc
      have i2 : IntegrableOn (fun z => d z ^ 2) (Metric.closedBall (0 : ℂ) R) :=
        (d.continuous.pow 2).continuousOn.integrableOn_compact hBc
      have h2 : (∫ z in Metric.closedBall (0 : ℂ) R, f.1 z * d z) ^ 2 ≤
          (∫ z in Metric.closedBall (0 : ℂ) R, f.1 z ^ 2) *
            ∫ z in Metric.closedBall (0 : ℂ) R, d z ^ 2 := by
        refine MarkovVer2.sq_integral_mul_le ?_ ?_ ?_
        · exact i1
        · exact i2
        · exact (hfc.mul d.continuous).continuousOn.integrableOn_compact hBc
      have h3 : ∫ z in Metric.closedBall (0 : ℂ) R, d z ^ 2 ≤ e ^ 2 * V := by
        have := setIntegral_mono_on (g := fun _ => e ^ 2) i2
          (integrableOn_const hBc.measure_lt_top.ne) hB fun z _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdv z) 2
        refine this.trans (le_of_eq ?_)
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      rw [h1]
      calc _ ≤ _ := h2
        _ ≤ (C * En hA.op f.1) * (e ^ 2 * V) := by
          refine mul_le_mul hf2 h3 (integral_nonneg fun _ => sq_nonneg _) ?_
          exact mul_nonneg hC (en_nonneg _ _)
        _ = e ^ 2 * V * C * En hA.op f.1 := by ring
    have h1 : Tendsto (fun i => ‖rz hA.op (distGen ⊤ (n, k i)) - rz hA.op φ‖ ^ 2) atTop (𝓝 0) := by
      have h2 : Tendsto (fun i => ‖ι (denseSeqK ⊤ n (k i) - ψ)‖ ^ 2 * V * C) atTop (𝓝 0) := by
        have := ((h0.pow 2).mul_const V).mul_const C
        simpa using this
      exact squeeze_zero (fun _ => sq_nonneg _) hbound h2
    have h2 : Tendsto (fun i => rz hA.op (distGen ⊤ (n, k i))) atTop (𝓝 (rz hA.op φ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have := h1.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    have h3 := (h2.norm).pow 2
    refine (h3.congr fun i => ?_).trans (le_of_eq ?_)
    · exact (gc_self (A := hA.op) hA.anch (distGen ⊤ (n, k i))).symm
    · rw [← gc_self hA.anch]; rfl

/-- `Ω` with a smaller σ-algebra. -/
def Cp {Ω : Type} (_ : MeasurableSpace Ω) : Type := Ω

instance {Ω : Type} (G : MeasurableSpace Ω) : MeasurableSpace (Cp G) := G

def toCp {Ω : Type} (G : MeasurableSpace Ω) : Ω → Cp G := id

section Rand

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem measurable_toCp (hG : G ≤ mΩ) : Measurable (toCp G) := fun s hs => hG s hs

omit mΩ in
theorem comap_toCp : MeasurableSpace.comap (toCp G) inferInstance = G := MeasurableSpace.comap_id

theorem _root_.IGBlueprint.Lib.N22_1Fin.CG.rand (hG : G ≤ mΩ) {R : Ω → PlaneField}
    (hR : AEMeasurable R P) {A : Ω → Set ℂ} (hA : ∀ᵐ x ∂P, Pit (A x))
    (h : ∀ φ : TestC, CG P G (fun x => R x φ) fun x => greenCov (A x) φ φ)
    {β : Cp G × PlaneField → ℝ} (hβ : Measurable β) {Φ : Ω → TestC}
    (hΦ : ∀ᵐ x ∂P, ∀ g, β (toCp G x, g) = g (Φ x)) :
    CG P G (fun x => β (toCp G x, R x)) fun x => greenCov (A x) (Φ x) (Φ x) := by
  have hX := measurable_toCp hG
  set κ := condDistrib R (toCp G) P with hκ
  have hYm : AEMeasurable (fun x => β (toCp G x, R x)) P :=
    hβ.comp_aemeasurable (hX.aemeasurable.prodMk hR)
  have h1 : ∀ φ : TestC, ∀ᵐ x ∂P, ∫ g : PlaneField, cis (g φ) ∂κ (toCp G x) =
      ((Real.exp (-(greenCov (A x) φ φ / 2)) : ℝ) : ℂ) := fun φ => by
    have hm : Measurable fun g : PlaneField => cis (g φ) :=
      continuous_cis'.measurable.comp (LQGMetric.GFFInv.measurable_pair φ)
    have e1 := condExp_ae_eq_integral_condDistrib (μ := P) hX hR hm.stronglyMeasurable
      (Integrable.of_bound (hm.comp_aemeasurable hR).aestronglyMeasurable 1
        (Eventually.of_forall fun x => (norm_cis1 _).le))
    rw [comap_toCp] at e1
    filter_upwards [e1, (h φ).condExp hG 1] with x h2 h3
    simp only [one_mul, one_pow] at h3
    exact h2.symm.trans h3
  have h2 : ∀ᵐ x ∂P, ∀ φ : TestC, ∫ g : PlaneField, cis (g φ) ∂κ (toCp G x) =
      ((Real.exp (-(greenCov (A x) φ φ / 2)) : ℝ) : ℂ) := by
    filter_upwards [hA, ae_all_iff.2 fun j => h1 (distGen ⊤ j)] with x h3 h4 φ
    obtain ⟨j, hj1, hj2⟩ := exists_gen_seq φ
    refine tendsto_nhds_unique (f := fun k => ∫ g : PlaneField, cis (g (distGen ⊤ (j k)))
      ∂κ (toCp G x)) (l := atTop) ?_ ?_
    · refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_)
        (integrable_const _) (fun k => Eventually.of_forall fun g => (norm_cis1 _).le)
        (Eventually.of_forall fun g => (continuous_cis'.tendsto _).comp (hj1 g))
      exact (continuous_cis'.measurable.comp
        (LQGMetric.GFFInv.measurable_pair _)).aestronglyMeasurable
    · simp only [h4]
      have hc : Continuous fun v : ℝ => ((Real.exp (-(v / 2)) : ℝ) : ℂ) := by fun_prop
      exact (hc.tendsto _).comp (hj2 _ h3)
  have h3 : ∀ s : ℝ, P[fun x => cis (s * β (toCp G x, R x)) | G] =ᵐ[P]
      fun x => ((Real.exp (-(s ^ 2 * greenCov (A x) (Φ x) (Φ x) / 2)) : ℝ) : ℂ) := fun s => by
    have hm : Measurable fun y : Cp G × PlaneField => cis (s * β y) :=
      continuous_cis'.measurable.comp (hβ.const_mul s)
    have e1 := condExp_prod_ae_eq_integral_condDistrib (μ := P) hX hR hm.stronglyMeasurable
      (Integrable.of_bound (hm.comp_aemeasurable (hX.aemeasurable.prodMk hR)).aestronglyMeasurable 1
        (Eventually.of_forall fun x => (norm_cis1 _).le))
    rw [comap_toCp] at e1
    filter_upwards [e1, h2, hΦ, hA] with x h4 h5 h6 h7
    rw [h4]
    have h8 := h5 (s • Φ x)
    rw [gc_smul' h7] at h8
    rw [← h8]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show cis (s * β (toCp G x, g)) = cis (g (s • Φ x))
    rw [h6, map_smul, smul_eq_mul]
  refine ⟨hYm, ?_, ?_, fun s S hS => ?_⟩
  · have h4 : StronglyMeasurable[G] (P[fun x => cis (1 * β (toCp G x, R x)) | G]) :=
      stronglyMeasurable_condExp
    refine ⟨fun x => -2 * Real.log ‖(P[fun x => cis (1 * β (toCp G x, R x)) | G]) x‖,
      ((Real.measurable_log.comp h4.norm.measurable).const_mul (-2)).stronglyMeasurable, ?_⟩
    filter_upwards [h3 1] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]
    ring
  · filter_upwards [hA] with x hx using gc_nonneg (A := hx.op) hx.anch hx.ne _
  · have hi : Integrable (fun x => cis (s * β (toCp G x, R x))) P :=
      Integrable.of_bound (continuous_cis'.measurable.comp_aemeasurable
        (hYm.const_mul s)).aestronglyMeasurable 1 (Eventually.of_forall fun x => (norm_cis1 _).le)
    rw [← setIntegral_condExp hG hi hS]
    exact integral_congr_ae (ae_restrict_of_ae (h3 s))

end Rand

end IGBlueprint.Lib.N25_1Fin

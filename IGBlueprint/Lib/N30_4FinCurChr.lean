import IGBlueprint.Lib.N30_4FinCurDec
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N25_1FinRand

/-!
# Node 30.4: the characters of the field in the fibres of an observation

`gen_seq`: the Green form of an open set with an anchor is continuous along a sequence of generating tests. `chr_of`: a Green
conditional law gives `Chr`, for every background.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Distributions

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin LQGMetric

/-- A sequence of generators converges to a test, for all distributions and all Green forms. -/
theorem gen_seq (φ : TestC) : ∃ j : ℕ → ℕ × ℕ,
    (∀ g : PlaneField, Tendsto (fun k => g (distGen ⊤ (j k))) atTop (𝓝 (g φ))) ∧
    ∀ A : Window, Anch A → (points A).Nonempty → Tendsto (fun k => greenCov (points A) (distGen ⊤ (j k)) (distGen ⊤ (j k))) atTop
      (𝓝 (greenCov (points A) φ φ)) := by
  obtain ⟨n, hn⟩ := exists_exhaustK_superset ⊤ φ.hasCompactSupport.isCompact φ.tsupport_subset
  set K : Compacts ℂ := exhaustK ⊤ n with hK
  let ψ : 𝓓^{⊤}_{K}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn h)⟩
  have hψ : TestFunction.ofSupportedIn (exhaustK_subset ⊤ n) ψ = φ := by ext; rfl
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeqK ⊤ n ψ)
  choose k hk using hu
  have hut' : Tendsto (fun i => denseSeqK ⊤ n (k i)) atTop (𝓝 ψ) := by
    refine hut.congr fun i => (hk i).symm
  refine ⟨fun i => (n, k i), fun g => ?_, fun A hA hne => ?_⟩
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
    obtain ⟨C, hC, hCb⟩ := hA.local_bound R
    -- the difference has small variance
    set V : ℝ := (volume (Metric.closedBall (0 : ℂ) R)).toReal with hV
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    have hbound : ∀ i, ‖rz A (distGen ⊤ (n, k i)) - rz A φ‖ ^ 2 ≤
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
      rw [← rz_sub hA hne, ← gc_self hA]
      refine gc_le hA hne (by positivity) fun f => ?_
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
        _ ≤ (C * En A f.1) * (e ^ 2 * V) := by
          refine mul_le_mul hf2 h3 (integral_nonneg fun _ => sq_nonneg _) ?_
          exact mul_nonneg hC (en_nonneg _ _)
        _ = e ^ 2 * V * C * En A f.1 := by ring
    have h1 : Tendsto (fun i => ‖rz A (distGen ⊤ (n, k i)) - rz A φ‖ ^ 2) atTop (𝓝 0) := by
      have h2 : Tendsto (fun i => ‖ι (denseSeqK ⊤ n (k i) - ψ)‖ ^ 2 * V * C) atTop (𝓝 0) := by
        have := ((h0.pow 2).mul_const V).mul_const C
        simpa using this
      exact squeeze_zero (fun _ => sq_nonneg _) hbound h2
    have h2 : Tendsto (fun i => rz A (distGen ⊤ (n, k i))) atTop (𝓝 (rz A φ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have := h1.sqrt
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    have h3 := (h2.norm).pow 2
    refine (h3.congr fun i => ?_).trans (le_of_eq ?_)
    · exact (gc_self (A := A) hA (distGen ⊤ (n, k i))).symm
    · rw [← gc_self hA]; rfl

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The characters in the fibres, in the plane.** -/
theorem fib_plane {F : Ω → X} {K : X → Measure PlaneField} {h M : Ω → PlaneField} (hK : Given P F h K)
    {A : Ω → Window} (hA : ∀ᵐ x ∂P, ZBAdmissible (A x) ∧ (points (A x)).Nonempty)
    (hG : GreenGiven P (readSigma P F) h M (points ∘ A)) :
    ∀ᵐ x ∂P, ∀ φ : TestC, ∫ T, cis (T φ) ∂K (F x) = charGaussian (M x φ) (greenCov (points (A x)) φ φ) := by
  have hc : Continuous cis := N22_1Fin.continuous_cis
  have hm : ∀ φ : TestC, Measurable fun T : PlaneField => cis (T φ) := fun φ =>
    hc.measurable.comp (measurable_distOn_apply φ)
  have h1 : ∀ᵐ x ∂P, ∀ j : ℕ × ℕ, ∫ T, cis (T (distGen ⊤ j)) ∂K (F x) =
      charGaussian (M x (distGen ⊤ j)) (greenCov (points (A x)) (distGen ⊤ j) (distGen ⊤ j)) := by
    rw [ae_all_iff]; intro j
    filter_upwards [N27_3K1.fib_condExp hK (hm (distGen ⊤ j)) fun x => (N22_1Fin.norm_cis _).le, hG.2.2 (distGen ⊤ j)]
      with x h2 h3
    rw [← h2, h3]; rfl
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (F x)) := ae_of_ae_map hK.1 hK.2.2.2.1
  filter_upwards [h1, hA, hp] with x h2 h3 h4 φ
  obtain ⟨j, hj, hj'⟩ := gen_seq φ
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp ((hj (M x)).prodMk_nhds (hj' (A x) (anch_of_adm h3.1 h3.2) h3.2))
  refine tendsto_nhds_unique ?_ (h7.congr fun i => (h2 (j i)).symm)
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
    (integrable_const _) (fun k => ae_of_all _ fun h => (N22_1Fin.norm_cis _).le) (ae_of_all _ fun T => ?_)
  · exact (hm _).aestronglyMeasurable
  · exact (hc.tendsto _).comp (hj T)

/-- **A Green conditional law gives the characters in the fibres.** -/
theorem chr_of {U : Window} (hU : U = ⊤ ∨ ZBAdmissible U) {R : Ω → X} {H : Ω → Fld U} {N : Ω → Fld U} {A : Ω → Window}
    (hG : GreenGiven P (readSigma P R) H N (points ∘ A)) (hA : ∀ᵐ x ∂P, A x ≤ U ∧ ZBAdmissible (A x))
    (hne : U = ⊤ → ∀ᵐ x ∂P, (points (A x)).Nonempty) {M : X → Fld U} {W : X → Window} (hM : ∀ᵐ x ∂P, M (R x) = N x)
    (hW : ∀ᵐ x ∂P, W (R x) = A x) : Chr P R H M W := by
  intro K hK
  have h1 : ∀ᵐ x ∂P, ∀ φ : Test U, ∫ h, cis (h φ) ∂K (R x) = charGaussian (N x φ) (greenCov (points (A x)) φ φ) := by
    rcases hU with rfl | hU
    · refine fib_plane hK ?_ hG
      filter_upwards [hA, hne rfl] with x h2 h3 using ⟨h2.2, h3⟩
    · exact N27_3K1.fib_char hU hK (hA.mono fun x hx => ⟨(A x).isOpen, hx.1⟩) hG
  filter_upwards [h1, hM, hW] with x h2 h3 h4
  rw [h3, h4]
  exact h2

end IGBlueprint.Lib.N30_4Fin

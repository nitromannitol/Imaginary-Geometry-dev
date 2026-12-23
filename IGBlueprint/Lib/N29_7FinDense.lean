import IGBlueprint.Lib.N25_1FinRand
import IGBlueprint.Lib.N4_1KernelMean

/-! A countable family of tests which approximates every test inside a prescribed open set, together
with the values of distributions, of means and of the Green forms. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real Distributions

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint LQGMetric IGBlueprint.Lib.N22_1Fin

/-- Uniform convergence with supports in a ball gives convergence of the Green forms. -/
theorem green_of_unif {A : Set ℂ} (hA : Pit A) {χ : ℕ → TestC} {φ : TestC} {b : ℕ → ℝ} {R : ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hdv : ∀ i z, |χ i z - φ z| ≤ b i)
    (hoff : ∀ i, ∀ z ∉ Metric.closedBall (0 : ℂ) R, χ i z = 0) (hφ : ∀ z ∉ Metric.closedBall (0 : ℂ) R, φ z = 0) :
    Tendsto (fun i => greenCov A (χ i) (χ i)) atTop (𝓝 (greenCov A φ φ)) := by
  obtain ⟨C, hC, hCb⟩ := hA.anch.local_bound R
  set V : ℝ := (volume (Metric.closedBall (0 : ℂ) R)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hbound : ∀ i, ‖rz hA.op (χ i) - rz hA.op φ‖ ^ 2 ≤ b i ^ 2 * V * C := by
    intro i
    set d : TestC := χ i - φ with hd
    have hdv' : ∀ z, |d z| ≤ b i := hdv i
    have hd0 : ∀ z ∉ Metric.closedBall (0 : ℂ) R, d z = 0 := fun z hz => by
      show χ i z - φ z = 0
      rw [hoff i z hz, hφ z hz, sub_self]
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
    have h3 : ∫ z in Metric.closedBall (0 : ℂ) R, d z ^ 2 ≤ b i ^ 2 * V := by
      have := setIntegral_mono_on (g := fun _ => b i ^ 2) i2
        (integrableOn_const hBc.measure_lt_top.ne) hB fun z _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdv' z) 2
      refine this.trans (le_of_eq ?_)
      rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    rw [h1]
    calc _ ≤ _ := h2
      _ ≤ (C * En hA.op f.1) * (b i ^ 2 * V) := by
        refine mul_le_mul hf2 h3 (integral_nonneg fun _ => sq_nonneg _) ?_
        exact mul_nonneg hC (en_nonneg _ _)
      _ = b i ^ 2 * V * C * En hA.op f.1 := by ring
  have h1 : Tendsto (fun i => ‖rz hA.op (χ i) - rz hA.op φ‖ ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun i => b i ^ 2 * V * C) atTop (𝓝 0) := by
      have := ((hb.pow 2).mul_const V).mul_const C
      simpa using this
    exact squeeze_zero (fun _ => sq_nonneg _) hbound h2
  have h2 : Tendsto (fun i => rz hA.op (χ i)) atTop (𝓝 (rz hA.op φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := h1.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have h3 := (h2.norm).pow 2
  refine (h3.congr fun i => ?_).trans (le_of_eq ?_)
  · exact (gc_self (A := hA.op) hA.anch (χ i)).symm
  · rw [← gc_self hA.anch]; rfl

/-- The plane tests listed with supports in compact subsets of `V`. -/
def gen (V : Opens ℂ) (j : ℕ × ℕ) : TestC :=
  TestFunction.ofSupportedIn (K := exhaustK V j.1) (fun _ _ => trivial) (denseSeqK V j.1 j.2)

/-- **Every test supported in `V` is approximated by the listed tests.** -/
theorem exists_gen_in (V : Opens ℂ) (φ : TestC) (hφ : tsupport (φ : ℂ → ℝ) ⊆ V) :
    ∃ (n : ℕ) (k : ℕ → ℕ) (b : ℕ → ℝ), Tendsto b atTop (𝓝 0) ∧ (∀ z ∉ (exhaustK V n : Set ℂ), φ z = 0) ∧
      (∀ i, ∀ z ∉ (exhaustK V n : Set ℂ), gen V (n, k i) z = 0) ∧ (∀ i z, |gen V (n, k i) z - φ z| ≤ b i) ∧
      ∀ g : PlaneField, Tendsto (fun i => g (gen V (n, k i))) atTop (𝓝 (g φ)) := by
  obtain ⟨n, hn⟩ := exists_exhaustK_superset V φ.hasCompactSupport.isCompact hφ
  set K : Compacts ℂ := exhaustK V n with hK
  let ψ : 𝓓^{⊤}_{K}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn h)⟩
  have hKt : (K : Set ℂ) ⊆ (⊤ : Opens ℂ) := fun _ _ => trivial
  have hψ : TestFunction.ofSupportedIn hKt ψ = φ := by ext; rfl
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeqK V n ψ)
  choose k hk using hu
  have hut' : Tendsto (fun i => denseSeqK V n (k i)) atTop (𝓝 ψ) := by
    refine hut.congr fun i => (hk i).symm
  set ι := ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ (E := ℂ) (F := ℝ) (n := ⊤)
    (K := K) with hι
  refine ⟨n, k, fun i => ‖ι (denseSeqK V n (k i) - ψ)‖, ?_, fun z hz => ?_, fun i z hz => ?_, fun i z => ?_, fun g => ?_⟩
  · have hc : Continuous fun χ : 𝓓^{⊤}_{K}(ℂ, ℝ) => ‖ι (χ - ψ)‖ :=
      continuous_norm.comp (ι.continuous.comp (continuous_id.sub continuous_const))
    have h1 := (hc.tendsto ψ).comp hut'
    have h2 : ‖ι (ψ - ψ)‖ = 0 := by rw [sub_self, map_zero, norm_zero]
    rw [h2] at h1
    exact h1
  · exact image_eq_zero_of_notMem_tsupport fun h => hz (hn h)
  · exact (denseSeqK V n (k i)).zero_on_compl hz
  · rw [← Real.norm_eq_abs]
    exact BoundedContinuousFunction.norm_coe_le_norm (ι (denseSeqK V n (k i) - ψ)) z
  · have hc : Continuous fun χ : 𝓓^{⊤}_{K}(ℂ, ℝ) => g (TestFunction.ofSupportedIn hKt χ) :=
      (map_continuous g).comp (TestFunction.ofSupportedInCLM ℝ hKt).continuous
    have h1 := (hc.tendsto ψ).comp hut'
    rw [hψ] at h1
    exact h1

/-- Finite unions of a countable basis. -/
def piece (s : Finset (countableBasis ℂ)) : Opens ℂ :=
  ⟨⋃ B ∈ s, (B : Set ℂ), isOpen_biUnion fun B _ => isOpen_of_mem_countableBasis B.2⟩

instance : Countable (Finset (countableBasis ℂ)) := by
  have : Countable (countableBasis ℂ) := (countable_countableBasis ℂ).to_subtype
  infer_instance

theorem exists_piece {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ s, K ⊆ piece s ∧ (piece s : Set ℂ) ⊆ W := by
  classical
  let U : {B : countableBasis ℂ // (B : Set ℂ) ⊆ W} → Set ℂ := fun B => (B.1 : Set ℂ)
  have hcov : K ⊆ ⋃ B, U B := fun x hx => by
    obtain ⟨B, hB, hxB, hBW⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open (hKW hx) hW
    exact mem_iUnion.2 ⟨⟨⟨B, hB⟩, hBW⟩, hxB⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun B => isOpen_of_mem_countableBasis B.1.2) hcov
  refine ⟨t.image Subtype.val, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨B.1, Finset.mem_image_of_mem _ hB, hxB⟩
  · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
    obtain ⟨B', -, rfl⟩ := Finset.mem_image.1 hB
    exact B'.2 hxB

end IGBlueprint.Lib.N29_7Fin

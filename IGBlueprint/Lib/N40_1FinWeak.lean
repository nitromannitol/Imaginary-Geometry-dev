import IGBlueprint.Switches

/-!
# Node 40.1: weak limits in `L²`

`exists_weak`: a sequence bounded in `L²` has a weak limit along the hyperfilter.
`tendsto_mul`: a weak limit against a bounded sequence converging almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem inner_toLp {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem norm_toLp_sq {f : Ω → ℝ} (hf : MemLp f 2 P) : ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  simp only [pow_two]

/-- **Weak limits.** -/
theorem exists_weak {Z : ℕ → Ω → ℝ} (hZ : ∀ n, MemLp (Z n) 2 P) {M : ℝ}
    (hb : ∀ n, ∫ ω, Z n ω ^ 2 ∂P ≤ M) :
    ∃ D : Ω → ℝ, MemLp D 2 P ∧ ∀ Y : Ω → ℝ, MemLp Y 2 P →
      Tendsto (fun n => ∫ ω, Z n ω * Y ω ∂P) (hyperfilter ℕ : Filter ℕ)
        (𝓝 (∫ ω, D ω * Y ω ∂P)) := by
  let E := Lp ℝ 2 P
  let z : ℕ → E := fun n => (hZ n).toLp (Z n)
  have hz : ∀ n, ‖z n‖ ≤ √M := fun n => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_toLp_sq]; exact hb n
  let φ : ℕ → WeakDual ℝ E := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (z n))
  have hc := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 (√M)
  obtain ⟨f, -, hf⟩ := hc.ultrafilter_le_nhds ((hyperfilter ℕ).map φ) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    refine Filter.mem_map.2 (Filter.univ_mem' fun n => ?_)
    simp only [mem_preimage, φ]
    rw [mem_closedBall_zero_iff]
    simpa using hz n)
  let d : E := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f)
  refine ⟨d, Lp.memLp d, fun Y hY => ?_⟩
  have h1 := (WeakDual.eval_continuous (𝕜 := ℝ) (hY.toLp Y)).continuousAt (x := f)
  have h2 : Tendsto (fun n => φ n (hY.toLp Y)) (hyperfilter ℕ : Filter ℕ) (𝓝 (f (hY.toLp Y))) := by
    have : Tendsto φ (hyperfilter ℕ : Filter ℕ) (𝓝 f) := hf
    exact h1.tendsto.comp this
  have e1 : ∀ n, φ n (hY.toLp Y) = ∫ ω, Z n ω * Y ω ∂P := fun n => by
    rw [← inner_toLp (hZ n) hY]; rfl
  have e2 : f (hY.toLp Y) = ∫ ω, d ω * Y ω ∂P := by
    have : f (hY.toLp Y) = inner ℝ d (hY.toLp Y) := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
      simp [d]
    rw [this, ← inner_toLp (Lp.memLp d) hY, Lp.toLp_coeFn]
  rw [← e2]
  exact h2.congr e1

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem abs_integral_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := by
  rw [← inner_toLp hf hg, ← norm_toLp_sq hf, ← norm_toLp_sq hg, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

/-- A weakly convergent sequence against a bounded sequence converging almost surely. -/
theorem tendsto_mul {Z : ℕ → Ω → ℝ} (hZ : ∀ n, MemLp (Z n) 2 P) {M : ℝ}
    (hb : ∀ n, ∫ ω, Z n ω ^ 2 ∂P ≤ M) {D : Ω → ℝ}
    (hD : ∀ Y : Ω → ℝ, MemLp Y 2 P → Tendsto (fun n => ∫ ω, Z n ω * Y ω ∂P)
      (hyperfilter ℕ : Filter ℕ) (𝓝 (∫ ω, D ω * Y ω ∂P)))
    {Y : ℕ → Ω → ℝ} {Y₀ : Ω → ℝ} (hY : ∀ n, AEStronglyMeasurable (Y n) P)
    (hY₀ : AEStronglyMeasurable Y₀ P) {C : ℝ} (hYb : ∀ n ω, |Y n ω| ≤ C) (hY₀b : ∀ ω, |Y₀ ω| ≤ C)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y₀ ω))) :
    Tendsto (fun n => ∫ ω, Z n ω * Y n ω ∂P) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (∫ ω, D ω * Y₀ ω ∂P)) := by
  have mY : ∀ n, MemLp (Y n) 2 P := fun n =>
    MemLp.of_bound (hY n) C (ae_of_all _ fun ω => by simpa using hYb n ω)
  have mY₀ : MemLp Y₀ 2 P := MemLp.of_bound hY₀ C (ae_of_all _ fun ω => by simpa using hY₀b ω)
  have h0 : Tendsto (fun n => ∫ ω, (Y n ω - Y₀ ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => (Y n ω - Y₀ ω) ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (2 * C) ^ 2)
      (fun n => ((hY n).sub hY₀).pow 2) (integrable_const _)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have := abs_sub (Y n ω) (Y₀ ω)
        linarith [hYb n ω, hY₀b ω])
      (hlim.mono fun ω h => by
        have := (h.sub_const (Y₀ ω)).pow 2
        simpa using this)
    simpa using this
  have h1 : Tendsto (fun n => ∫ ω, Z n ω * (Y n ω - Y₀ ω) ∂P) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => √M * √(∫ ω, (Y n ω - Y₀ ω) ^ 2 ∂P)) (fun n => ?_) ?_
    · refine (abs_integral_mul_le (hZ n) ((mY n).sub mY₀)).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hb n)) (Real.sqrt_nonneg _)
    · have := (Real.continuous_sqrt.tendsto _).comp h0
      simpa using this.const_mul (√M)
  have h2 := (h1.mono_left (Nat.hyperfilter_le_atTop)).add (hD Y₀ mY₀)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  rw [← integral_add]
  · congr 1; funext ω; ring
  · exact (hZ n).integrable_mul ((mY n).sub mY₀)
  · exact (hZ n).integrable_mul mY₀

end IGBlueprint.Lib.N40_1Fin

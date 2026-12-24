import Mathlib.Probability.Kernel.Disintegration.Density
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Node 11.4: densities with good versions

* `canon`: a bounded density along a kernel has a version for which "close almost everywhere" is "close everywhere", for
  every two parameters with the same reference measure at once. No good set is needed. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped ENNReal

namespace IGBlueprint.Lib.N11_4Rdd2

section canon
variable {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] [CountablyGenerated Ω]

private theorem canon01 (ν : Kernel S Ω) [IsFiniteKernel ν] (f : S × Ω → ℝ) (hf : Measurable f)
    (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1) :
    ∃ d : S × Ω → ℝ, Measurable d ∧ (∀ z, 0 ≤ d z ∧ d z ≤ 1) ∧ (∀ s, ∀ᵐ x ∂ν s, d (s, x) = f (s, x)) ∧
      ∀ s s' (ε : ℝ), 0 ≤ ε → ν s = ν s' → (∀ᵐ x ∂ν s, |f (s, x) - f (s', x)| ≤ ε) →
        ∀ x, |d (s, x) - d (s', x)| ≤ ε := by
  set F : S → Ω → ℝ≥0∞ := fun s x => ENNReal.ofReal (f (s, x)) with hF
  have Fm : Measurable (Function.uncurry F) := ENNReal.measurable_ofReal.comp hf
  have F1 : ∀ s x, F s x ≤ 1 := fun s x => ENNReal.ofReal_le_one.2 (h1 _)
  have : IsFiniteKernel (ν.withDensity F) :=
    Kernel.isFiniteKernel_withDensity_of_bounded ν (B := 1) ENNReal.one_ne_top F1
  have um : Measurable fun x : Ω => (x, ()) := by fun_prop
  set κ : Kernel S (Ω × Unit) := (ν.withDensity F).map fun x => (x, ()) with hκ
  have : IsFiniteKernel κ := Kernel.IsFiniteKernel.map _ _
  have val : ∀ s (A : Set Ω), MeasurableSet A → κ s (A ×ˢ univ) = ∫⁻ x in A, F s x ∂ν s := by
    intro s A hA
    rw [hκ, Kernel.map_apply' _ um _ (hA.prod MeasurableSet.univ), Kernel.withDensity_apply' _ Fm]
    congr 2
    ext x; simp
  have le : ∀ s (A : Set Ω), MeasurableSet A → κ s (A ×ˢ univ) ≤ ν s A := by
    intro s A hA
    rw [val s A hA]
    exact (lintegral_mono fun x => F1 s x).trans (by simp)
  have hκν : κ.fst ≤ ν := by
    intro s
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Kernel.fst_apply' _ _ hA]
    have e : {p : Ω × Unit | p.1 ∈ A} = A ×ˢ univ := by ext p; simp
    rw [e]
    exact le s A hA
  have fi : ∀ s, Integrable (fun x => f (s, x)) (ν s) := fun s =>
    Integrable.of_bound (hf.comp measurable_prodMk_left).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 _)]; exact h1 _)
  have real : ∀ s (A : Set Ω), MeasurableSet A → (κ s (A ×ˢ univ)).toReal = ∫ x in A, f (s, x) ∂ν s := by
    intro s A hA
    rw [val s A hA, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => h0 _)
      (hf.comp measurable_prodMk_left).aestronglyMeasurable]
  refine ⟨fun z => Kernel.density κ ν z.1 z.2 univ, Kernel.measurable_density κ ν MeasurableSet.univ,
    fun z => ⟨Kernel.density_nonneg hκν _ _ _, Kernel.density_le_one hκν _ _ _⟩, fun s => ?_, ?_⟩
  · refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (Kernel.integrable_density hκν s MeasurableSet.univ) (fi s)
      fun A hA _ => ?_
    rw [Kernel.setIntegral_density hκν s MeasurableSet.univ hA, measureReal_def, real s A hA]
  · intro s s' ε hε hs hc x
    have step : ∀ t t', ν t = ν t' → (∀ᵐ x ∂ν t, |f (t, x) - f (t', x)| ≤ ε) → ∀ n,
        Kernel.densityProcess κ ν n t x univ ≤ Kernel.densityProcess κ ν n t' x univ + ε := by
      intro t t' ht hc n
      unfold Kernel.densityProcess
      set A := countablePartitionSet n x
      have hA : MeasurableSet A := measurableSet_countablePartitionSet n x
      rw [ENNReal.toReal_div, ENNReal.toReal_div, real t A hA, real t' A hA, ← ht]
      rcases (ENNReal.toReal_nonneg (a := ν t A)).eq_or_lt with h | h
      · rw [← h]; simpa using hε
      rw [div_add' _ _ _ h.ne', div_le_div_iff_of_pos_right h]
      have i' : Integrable (fun x => f (t', x)) (ν t) := ht ▸ fi t'
      have e : ∫ x in A, (f (t', x) + ε) ∂ν t = ∫ x in A, f (t', x) ∂ν t + ε * (ν t A).toReal := by
        rw [integral_add i'.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul, measureReal_def, mul_comm ε]
      rw [← e]
      refine integral_mono_ae (fi t).integrableOn (i'.integrableOn.add (integrable_const _)) (ae_restrict_of_ae ?_)
      filter_upwards [hc] with y hy
      show f (t, y) ≤ f (t', y) + ε
      linarith [(abs_le.1 hy).2]
    have lim : ∀ t t', (∀ n, Kernel.densityProcess κ ν n t x univ ≤ Kernel.densityProcess κ ν n t' x univ + ε) →
        Kernel.density κ ν t x univ ≤ Kernel.density κ ν t' x univ + ε := by
      intro t t' h
      have b : ∀ t, IsBoundedUnder (· ≤ ·) atTop fun n => Kernel.densityProcess κ ν n t x univ := fun t =>
        isBoundedUnder_of ⟨1, fun n => Kernel.densityProcess_le_one hκν _ _ _ _⟩
      have c : ∀ t, IsCoboundedUnder (· ≤ ·) atTop fun n => Kernel.densityProcess κ ν n t x univ := fun t =>
        isCoboundedUnder_le_of_le atTop fun n => Kernel.densityProcess_nonneg _ _ _ _ _ _
      unfold Kernel.density
      rw [← limsup_add_const atTop _ ε (b t') (c t')]
      refine limsup_le_limsup (Eventually.of_forall h) (c t) ?_
      exact isBoundedUnder_of ⟨1 + ε, fun n => add_le_add (Kernel.densityProcess_le_one hκν _ _ _ _) le_rfl⟩
    have a1 := lim s s' (step s s' hs hc)
    have a2 := lim s' s (step s' s hs.symm (by rw [← hs]; filter_upwards [hc] with y hy; rwa [abs_sub_comm]))
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A bounded density along a kernel has a version for which "close almost everywhere" is "close everywhere".** -/
theorem canon (ν : Kernel S Ω) [IsFiniteKernel ν] (g : S × Ω → ℝ) (hg : Measurable g) {M : ℝ} (hM : 0 < M)
    (hb : ∀ z, |g z| ≤ M) :
    ∃ d : S × Ω → ℝ, Measurable d ∧ (∀ z, |d z| ≤ M) ∧ (∀ s, ∀ᵐ x ∂ν s, d (s, x) = g (s, x)) ∧
      ∀ s s' (ε : ℝ), 0 ≤ ε → ν s = ν s' → (∀ᵐ x ∂ν s, |g (s, x) - g (s', x)| ≤ ε) →
        ∀ x, |d (s, x) - d (s', x)| ≤ ε := by
  have h2 : 0 < 2 * M := by linarith
  obtain ⟨d, dm, d1, d2, d3⟩ := canon01 ν (fun z => (g z + M) / (2 * M)) ((hg.add_const M).div_const _)
    (fun z => div_nonneg (by linarith [(abs_le.1 (hb z)).1]) h2.le)
    (fun z => (div_le_one h2).2 (by linarith [(abs_le.1 (hb z)).2]))
  refine ⟨fun z => 2 * M * d z - M, (dm.const_mul _).sub_const _, fun z => abs_le.2 ⟨?_, ?_⟩, fun s => ?_,
    fun s s' ε hε hs hc x => ?_⟩
  · nlinarith [(d1 z).1]
  · nlinarith [(d1 z).2]
  · filter_upwards [d2 s] with x hx
    show 2 * M * d (s, x) - M = _
    rw [hx]; field_simp; ring
  · have := d3 s s' (ε / (2 * M)) (div_nonneg hε h2.le) hs (by
      filter_upwards [hc] with y hy
      show |(g (s, y) + M) / (2 * M) - (g (s', y) + M) / (2 * M)| ≤ _
      rw [← sub_div, abs_div, abs_of_pos h2, add_sub_add_right_eq_sub]
      exact div_le_div_of_nonneg_right hy h2.le) x
    show |2 * M * d (s, x) - M - (2 * M * d (s', x) - M)| ≤ ε
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos h2]
    rwa [le_div_iff₀ h2, mul_comm] at this

end canon


end IGBlueprint.Lib.N11_4Rdd2

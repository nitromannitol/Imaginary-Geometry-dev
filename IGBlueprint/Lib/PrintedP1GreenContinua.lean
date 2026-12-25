import IGBlueprint.Lib.N30_5FinMkCov

/-!
# The Green form along domains whose holes are increasing continua

`R n` are increasing connected sets, `W n = V \ R n`, and `W' = V \ closure (⋃ n, R n)`.
Then the Green forms of `W n` tend to the Green form of `W'` (`tendsto_green_continua`).
The argument is elementary: a function which vanishes on a connected set through the centre of a
disc and leaving it has a Poincaré inequality on the disc; a cutoff near the limit set then costs
a bounded multiple of the energy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped Real RealInnerProductSpace ContDiff

namespace IGBlueprint.PrintedIV.Holes

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5FinMkCov LQGMetric LQGMetric.MarkovHarm
  LQGMetric.MarkovZB LQGMetric.MarkovGerm LQGMetric.MarkovExt LQGMetric.MarkovAsm QuantumZipper
  QuantumZipper.K3

/-! ### The Poincaré inequality on a disc -/

theorem sq_intervalIntegral_le {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, h x) ^ 2 ≤ (b - a) * ∫ x in a..b, h x ^ 2 := by
  set I := ∫ x in a..b, h x with hI
  set m := I / (b - a) with hm
  have hL : 0 < b - a := sub_pos.2 hab
  have h0 : 0 ≤ ∫ x in a..b, (h x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have e : ∫ x in a..b, (h x - m) ^ 2 = (∫ x in a..b, h x ^ 2) - 2 * m * I + (b - a) * m ^ 2 := by
    have e1 : (fun x => (h x - m) ^ 2) = fun x => h x ^ 2 - 2 * m * h x + m ^ 2 := by
      funext x; ring
    have i1 : IntervalIntegrable (fun x => h x ^ 2) volume a b := (hh.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => 2 * m * h x) volume a b :=
      (continuous_const.mul hh).intervalIntegrable _ _
    rw [e1, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, hI]
  have e2 : (b - a) * m = I := by rw [hm]; field_simp
  nlinarith [mul_nonneg hL.le h0]

/-- The disc integral in polar coordinates round its centre. -/
theorem integral_ball_polar {g : ℂ → ℝ} (hg : Continuous g) (p : ℂ) {S : ℝ} (hS : 0 ≤ S) :
    ∫ z in ball p S, g z =
      ∫ s in (0:ℝ)..S, s * ∫ θ in (-π)..π, g (p + s * Complex.exp (θ * Complex.I)) := by
  set F : ℝ × ℝ → ℝ := fun q => q.1 * g (p + q.1 * Complex.exp (q.2 * Complex.I)) with hF
  have hFc : Continuous F := by
    refine continuous_fst.mul (hg.comp (continuous_const.add ?_))
    exact (Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have h1 : ∫ z in ball p S, g z = ∫ z, (ball (0:ℂ) S).indicator (fun z => g (p + z)) z := by
    rw [← integral_indicator measurableSet_ball, ← integral_add_left_eq_self _ p]
    congr 1
    funext z
    simp only [indicator, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  have h2 : ∫ q in polarCoord.target, q.1 • (ball (0:ℂ) S).indicator (fun z => g (p + z))
        (Complex.polarCoord.symm q) = ∫ q in Ioo 0 S ×ˢ Ioo (-π) π, F q := by
    rw [← integral_indicator polarCoord.open_target.measurableSet,
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1
    funext q
    have hsym : Complex.polarCoord.symm q = q.1 * Complex.exp (q.2 * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
      push_cast; ring
    by_cases hq : q ∈ polarCoord.target
    · have hq' : 0 < q.1 ∧ q.2 ∈ Ioo (-π) π := by simpa [polarCoord_target] using hq
      have hn : ‖Complex.polarCoord.symm q‖ = q.1 := by
        rw [hsym, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hq'.1.le]
      rw [indicator_of_mem hq]
      by_cases h : q.1 < S
      · rw [indicator_of_mem (by rw [mem_ball_zero_iff, hn]; exact h),
          indicator_of_mem (show q ∈ Ioo 0 S ×ˢ Ioo (-π) π from ⟨⟨hq'.1, h⟩, hq'.2⟩), hsym]
        rfl
      · rw [indicator_of_notMem (by rw [mem_ball_zero_iff, hn]; exact h),
          indicator_of_notMem (show q ∉ Ioo 0 S ×ˢ Ioo (-π) π from fun c => h c.1.2), smul_zero]
    · rw [indicator_of_notMem hq, indicator_of_notMem]
      intro c
      exact hq (by rw [polarCoord_target]; exact ⟨c.1.1, c.2⟩)
  rw [h1, ← Complex.integral_comp_polarCoord_symm, h2]
  have hFi : IntegrableOn F (Ioo 0 S ×ˢ Ioo (-π) π) (volume.prod volume) :=
    (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod F hFi, intervalIntegral.integral_of_le hS,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  exact integral_const_mul _ _

theorem continuous_fderiv_norm_sq {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 :=
  ((hf.continuous_fderiv one_ne_zero).norm).pow 2

/-- **Poincaré on a disc**: the function vanishes on a connected set through the centre which
leaves the disc. -/
theorem poincare_disc {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {R : Set ℂ} (hR : IsPreconnected R) {p q : ℂ}
    (hp : p ∈ R) (hq : q ∈ R) {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ ‖q - p‖) (hf0 : ∀ z ∈ R, f z = 0) :
    ∫ z in ball p S, f z ^ 2 ≤ 4 * π ^ 2 * S ^ 2 * ∫ z in ball p S, ‖fderiv ℝ f z‖ ^ 2 := by
  have hpi := Real.pi_pos
  set c : ℝ → ℝ → ℂ := fun s θ => p + s * Complex.exp (θ * Complex.I) with hc
  have hcc : Continuous fun q : ℝ × ℝ => c q.1 q.2 := by
    refine continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul ?_)
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hcθ : ∀ s, Continuous (c s) := fun s => hcc.comp (Continuous.prodMk_right s)
  have key : ∀ s ∈ Ioo 0 S, (∫ θ in (-π)..π, f (c s θ) ^ 2) ≤
      4 * π ^ 2 * S ^ 2 * ∫ θ in (-π)..π, ‖fderiv ℝ f (c s θ)‖ ^ 2 := by
    intro s hs
    have hcont : ContinuousOn (fun z => ‖z - p‖) R := (continuous_id.sub continuous_const).norm.continuousOn
    obtain ⟨z0, hz0, hn⟩ : s ∈ (fun z => ‖z - p‖) '' R :=
      hR.intermediate_value hp hq hcont ⟨by rw [sub_self, norm_zero]; exact hs.1.le, hs.2.le.trans hS⟩
    set θ0 := Complex.arg (z0 - p) with hθ0
    have hθm : θ0 ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hz : c s θ0 = z0 := by
      have h := Complex.norm_mul_exp_arg_mul_I (z0 - p)
      simp only at hn
      rw [hn] at h
      show p + s * Complex.exp (θ0 * Complex.I) = z0
      rw [hθ0, h, add_sub_cancel]
    set d : ℝ → ℝ := fun θ => fderiv ℝ f (c s θ) (s * (Complex.exp (θ * Complex.I) * Complex.I)) with hd
    have hdd : ∀ θ, HasDerivAt (fun θ => f (c s θ)) (d θ) θ := by
      intro θ
      have h1 : HasDerivAt (c s) (s * (Complex.exp (θ * Complex.I) * Complex.I)) θ := by
        have h0 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I θ := by
          simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I
        exact (h0.cexp.const_mul (s : ℂ)).const_add p
      exact ((hf.differentiable one_ne_zero) (c s θ)).hasFDerivAt.comp_hasDerivAt θ h1
    have hdc : Continuous d := by
      refine ((hf.continuous_fderiv one_ne_zero).comp (hcθ s)).clm_apply ?_
      exact continuous_const.mul ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)
    have hle : ∀ θ, |d θ| ≤ s * ‖fderiv ℝ f (c s θ)‖ := by
      intro θ
      rw [← Real.norm_eq_abs, mul_comm]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one,
        Complex.norm_of_nonneg hs.1.le]
    set J := ∫ θ in (-π)..π, |d θ| with hJ
    have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
    have hfJ : ∀ θ ∈ Icc (-π) π, f (c s θ) ^ 2 ≤ J ^ 2 := by
      intro θ hθ
      have h1 : ∫ t in θ0..θ, d t = f (c s θ) - f (c s θ0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdd t) (hdc.intervalIntegrable _ _)
      rw [hz, hf0 z0 hz0, sub_zero] at h1
      have h2 : |f (c s θ)| ≤ J := by
        rw [← h1, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
        rw [hJ, intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_mono_set (hdc.abs.integrableOn_Ioc) (ae_of_all _ fun _ => abs_nonneg _) ?_
        refine HasSubset.Subset.eventuallyLE fun t ht => ?_
        exact ⟨lt_of_le_of_lt (le_min hθm.1 hθ.1) ht.1, ht.2.trans (max_le hθm.2 hθ.2)⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hgc : Continuous fun θ => ‖fderiv ℝ f (c s θ)‖ := ((hf.continuous_fderiv one_ne_zero).comp (hcθ s)).norm
    have hJ2 : J ^ 2 ≤ (π - -π) * (s ^ 2 * ∫ θ in (-π)..π, ‖fderiv ℝ f (c s θ)‖ ^ 2) := by
      refine (sq_intervalIntegral_le hdc.abs (by linarith)).trans
        (mul_le_mul_of_nonneg_left ?_ (by linarith))
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) ((hdc.abs.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul (hgc.pow 2)).intervalIntegrable _ _) fun θ _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle θ) 2
    set G := ∫ θ in (-π)..π, ‖fderiv ℝ f (c s θ)‖ ^ 2 with hG
    have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have h3 : (∫ θ in (-π)..π, f (c s θ) ^ 2) ≤ (π - -π) * J ^ 2 := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on (by linarith)
        (((hf.continuous.comp (hcθ s)).pow 2).intervalIntegrable _ _) intervalIntegrable_const hfJ
    have h4 : s ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs.1.le hs.2.le 2
    calc (∫ θ in (-π)..π, f (c s θ) ^ 2) ≤ (π - -π) * J ^ 2 := h3
      _ ≤ (π - -π) * ((π - -π) * (s ^ 2 * G)) := mul_le_mul_of_nonneg_left hJ2 (by linarith)
      _ = 4 * π ^ 2 * s ^ 2 * G := by ring
      _ ≤ 4 * π ^ 2 * S ^ 2 * G := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) hG0
  rw [integral_ball_polar (g := fun z => f z ^ 2) (hf.continuous.pow 2) p hS0, integral_ball_polar (continuous_fderiv_norm_sq hf) p hS0,
    ← intervalIntegral.integral_const_mul]
  have hco : ∀ g : ℂ → ℝ, Continuous g → Continuous fun s => s * ∫ θ in (-π)..π, g (c s θ) := fun g hg =>
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s θ => g (c s θ)) (hg.comp hcc) _ _)
  refine intervalIntegral.integral_mono_ae_restrict hS0
    ((hco _ (hf.continuous.pow 2)).intervalIntegrable _ _)
    ((continuous_const.mul (hco _ (continuous_fderiv_norm_sq hf))).intervalIntegrable _ _) ?_
  rw [Filter.EventuallyLE, ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := S)),
    ae_restrict_iff' measurableSet_Ioo]
  refine ae_of_all _ fun s hs => ?_
  have := mul_le_mul_of_nonneg_left (key s hs) hs.1.le
  simpa only [mul_left_comm] using this

/-! ### Separated centres -/

theorem exists_separated {M A : Set ℂ} (hM : IsCompact M) (hMA : M ⊆ closure A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finset ℂ, ↑P ⊆ A ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ dist p q) ∧ ∀ z ∈ M, ∃ p ∈ P, dist z p < 2 * δ := by
  classical
  have hcov : M ⊆ ⋃ a ∈ A, ball a (δ / 2) := fun z hz => by
    obtain ⟨a, ha, h⟩ := Metric.mem_closure_iff.1 (hMA hz) (δ / 2) (by positivity)
    exact mem_iUnion₂.2 ⟨a, ha, h⟩
  obtain ⟨t, htA, htf, ht⟩ := hM.elim_finite_subcover_image (fun a _ => isOpen_ball) hcov
  set t' := htf.toFinset with ht'
  set S := t'.powerset.filter fun P => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ dist p q with hS
  have hSn : S.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨P, hP, hmax⟩ := S.exists_max_image Finset.card hSn
  obtain ⟨hPt, hPs⟩ := Finset.mem_filter.1 hP
  rw [Finset.mem_powerset] at hPt
  refine ⟨P, fun p hp => htA (htf.mem_toFinset.1 (hPt hp)), hPs, fun z hz => ?_⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (ht hz)
  have : ∃ p ∈ P, dist a p < δ := by
    by_contra h
    push Not at h
    have haP : a ∉ P := fun c => absurd (h a c) (by simp [hδ])
    have hm : insert a P ∈ S := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset (htf.mem_toFinset.2 ha) hPt),
        fun p hp q hq hpq => ?_⟩
      rcases Finset.mem_insert.1 hp with hpa | hpP <;> rcases Finset.mem_insert.1 hq with hqa | hqP
      · exact absurd (hpa.trans hqa.symm) hpq
      · rw [hpa]; exact h q hqP
      · rw [hqa, dist_comm]; exact h p hpP
      · exact hPs p hpP q hqP hpq
    have := hmax _ hm
    rw [Finset.card_insert_of_notMem haP] at this
    omega
  obtain ⟨p, hp, hap⟩ := this
  refine ⟨p, hp, (dist_triangle z a p).trans_lt ?_⟩
  have : dist z a < δ / 2 := hza
  linarith

theorem overlap {P : Finset ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ dist p q) (z : ℂ) :
    (P.filter fun p => dist z p < 5 * δ).card ≤ 121 := by
  set Q := P.filter fun p => dist z p < 5 * δ with hQ
  have hd : (Q : Set ℂ).PairwiseDisjoint fun p => ball p (δ / 2) := fun p hp q hq hpq => by
    refine ball_disjoint_ball ?_
    have := hs p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq
    linarith
  have hsub : (⋃ p ∈ Q, ball p (δ / 2)) ⊆ ball z (11 * (δ / 2)) := iUnion₂_subset fun p hp => by
    refine ball_subset_ball' ?_
    have := (Finset.mem_filter.1 hp).2
    rw [dist_comm]; linarith
  have h := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hd fun _ _ => measurableSet_ball] at h
  simp only [Complex.volume_ball, Finset.sum_const, nsmul_eq_mul] at h
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 11), mul_pow, mul_assoc] at h
  have h0 : ENNReal.ofReal (δ / 2) ^ 2 * (NNReal.pi : ENNReal) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity))
      (by exact_mod_cast NNReal.pi_ne_zero)
  have ht : ENNReal.ofReal (δ / 2) ^ 2 * (NNReal.pi : ENNReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have := (ENNReal.mul_le_mul_iff_left h0 ht).1 h
  rw [show ENNReal.ofReal 11 ^ 2 = ((121 : ℕ) : ENNReal) by norm_num] at this
  exact_mod_cast this

theorem sum_ball_le {P : Finset ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ dist p q)
    {g : ℂ → ℝ} (hg : Integrable g) (h0 : ∀ z, 0 ≤ g z) :
    ∑ p ∈ P, ∫ z in ball p (5 * δ), g z ≤ 121 * ∫ z, g z := by
  simp only [← fun p => integral_indicator (f := g) (μ := volume) (measurableSet_ball (x := p) (ε := 5 * δ))]
  rw [← integral_finsetSum _ fun p _ => hg.indicator measurableSet_ball, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun p _ => hg.indicator measurableSet_ball) (hg.const_mul _) fun z => ?_
  simp only [indicator, mem_ball]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap hδ hs z) (h0 z)

/-! ### The cutoff -/

theorem exists_cut : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ > 0, ∀ P : Finset ℂ, (∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ dist p q) →
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧ (∀ p ∈ P, ∀ z, dist z p < 3 * δ → χ z = 0) ∧
      (∀ z, (∀ p ∈ P, 4 * δ < dist z p) → χ z = 1) ∧ ∀ z, ‖fderiv ℝ χ z‖ ≤ C / δ := by
  classical
  set b : ContDiffBump (0:ℂ) := ⟨3, 4, by norm_num, by norm_num⟩ with hb
  have hbs : ContDiff ℝ ∞ (b : ℂ → ℝ) := b.contDiff
  obtain ⟨C, hC⟩ := (hbs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨121 * C, by positivity, fun δ hδ P hs => ?_⟩
  set β : ℂ → ℂ → ℝ := fun p z => 1 - b (δ⁻¹ • (z - p)) with hβ
  have hβs : ∀ p, ContDiff ℝ ∞ (β p) := fun p =>
    contDiff_const.sub (hbs.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹))
  have hβm : ∀ p z, β p z ∈ Icc (0:ℝ) 1 := fun p z =>
    ⟨sub_nonneg.2 b.le_one, sub_le_self _ b.nonneg⟩
  have hn : ∀ p z : ℂ, dist (δ⁻¹ • (z - p)) 0 = dist z p / δ := fun p z => by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, dist_eq_norm, div_eq_inv_mul]
  have hfd : ∀ p z, ‖fderiv ℝ (β p) z‖ ≤ if dist z p < 5 * δ then C / δ else 0 := by
    intro p z
    have h1 : HasFDerivAt (fun z => δ⁻¹ • (z - p)) (δ⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).sub_const p).const_smul δ⁻¹
    have h2 := ((hbs.differentiable (by simp)) (δ⁻¹ • (z - p))).hasFDerivAt.comp z h1
    have h3 : fderiv ℝ (β p) z = -((fderiv ℝ b (δ⁻¹ • (z - p))).comp (δ⁻¹ • ContinuousLinearMap.id ℝ ℂ)) :=
      (h2.const_sub 1).fderiv
    rw [h3, norm_neg]
    split_ifs with h
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    · have h4 : δ⁻¹ • (z - p) ∉ tsupport (b : ℂ → ℝ) := by
        rw [b.tsupport_eq, mem_closedBall, hn, not_le]
        show (4:ℝ) < dist z p / δ
        rw [lt_div_iff₀ hδ]; linarith [not_lt.1 h]
      rw [fderiv_of_notMem_tsupport ℝ h4, ContinuousLinearMap.zero_comp, norm_zero]
  refine ⟨fun z => ∏ p ∈ P, β p z, contDiff_prod fun p _ => hβs p, fun z => ⟨Finset.prod_nonneg fun p _ => (hβm p z).1,
    Finset.prod_le_one₀ (fun p _ => (hβm p z).1) fun p _ => (hβm p z).2⟩, fun p hp z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · refine Finset.prod_eq_zero hp (sub_eq_zero.2 (b.one_of_mem_closedBall ?_).symm)
    show dist (δ⁻¹ • (z - p)) 0 ≤ 3
    rw [hn, div_le_iff₀ hδ]; exact hz.le
  · refine Finset.prod_eq_one fun p hp => ?_
    have : b (δ⁻¹ • (z - p)) = 0 := b.zero_of_le_dist (by
      show (4:ℝ) ≤ dist (δ⁻¹ • (z - p)) 0
      rw [hn, le_div_iff₀ hδ]; exact (hz p hp).le)
    show 1 - b (δ⁻¹ • (z - p)) = 1
    rw [this, sub_zero]
  · have h1 := HasFDerivAt.finsetProd (u := P) (g := β) (g' := fun p => fderiv ℝ (β p) z) (x := z)
      fun p _ => ((hβs p).differentiable (by simp) z).hasFDerivAt
    rw [h1.fderiv]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ P, ‖(∏ j ∈ P.erase p, β j z) • fderiv ℝ (β p) z‖
        ≤ ∑ p ∈ P, if dist z p < 5 * δ then C / δ else 0 := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => (hβm j z).1)]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (Finset.prod_le_one₀ (fun j _ => (hβm j z).1) fun j _ => (hβm j z).2)).trans (hfd p z)
      _ = (P.filter fun p => dist z p < 5 * δ).card * (C / δ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 121 * (C / δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast overlap hδ hs z) (by positivity)
      _ = 121 * C / δ := by ring

/-! ### The limit domain -/

set_option maxHeartbeats 1000000 in
theorem eq_zero_of_forall {W : ℕ → Opens ℂ} {W' : Opens ℂ} {V : Set ℂ} {R : ℕ → Set ℂ}
    (hW : ZBAdmissible (W 0)) (hR : ∀ n, IsPreconnected (R n)) (hmono : Monotone R) (hnt : (R 0).Nontrivial)
    (hWn : ∀ n, (W n : Set ℂ) = V \ R n) (hW' : (W' : Set ℂ) = V \ closure (⋃ n, R n)) {v : HH}
    (hv : ∀ n, v ∈ rg (W n)) (ho : v ∈ (rg W')ᗮ) : v = 0 := by
  have happ : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ f : zsSub (W n : Set ℂ), ‖v - gd (up f)‖ ≤ ε := fun n ε hε => by
    obtain ⟨f, hf⟩ := exists_seq_rg (hv n)
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hf) ε hε
    refine ⟨f k, ?_⟩
    rw [← dist_eq_norm, dist_comm]; exact (hk k le_rfl).le
  rcases (W 0 : Set ℂ).eq_empty_or_nonempty with h0 | hne
  · obtain ⟨f, hf⟩ := exists_seq_rg (hv 0)
    refine tendsto_nhds_unique hf (tendsto_const_nhds.congr fun n => ?_)
    have h1 : f n = 0 := Subtype.ext (funext fun z => image_eq_zero_of_notMem_tsupport fun hz => by
      have := (f n).2.2.2 hz
      rw [h0] at this; exact this)
    rw [h1]; exact (map_zero gd).symm
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  set r0 := ‖a - b‖ with hr0
  have hr : 0 < r0 := norm_pos_iff.2 (sub_ne_zero.2 hab)
  obtain ⟨C, hC, hcut⟩ := exists_cut
  have hpi := Real.pi_pos
  set C1 : ℝ := 121 * (100 * π ^ 2) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set K0 : ℝ := 4 * √(2 + 2 * C ^ 2 * C1) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set M := ‖v‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg v
  have key : ∀ ε > 0, M ^ 2 ≤ ε * ((1 + K0) * M) := by
    intro ε hε
    obtain ⟨f, hf⟩ := happ 0 ε hε
    set ψ : TestC := (cmTest0 (zsTest (up f).2)).1 with hψ
    have hpair : ∀ h : zsSub ((⊤ : Opens ℂ) : Set ℂ), ⟪gd (up f), gd h⟫ = ∫ z, ψ z * h.1 z := fun h => by
      rw [← pr_lap (up f), inner_pr_gd]
    obtain ⟨Cf, hCf, hCb⟩ := int_abs_le hW hne ψ
    set I := ∫ z, |ψ z| with hI
    set Q := ∫ z, ψ z ^ 2 with hQ
    have hQ0 : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
    set D := √(Q * (C1 * (32 * π))) with hD
    have hstep : ∀ η > 0, η ≤ r0 / 10 →
        M ^ 2 ≤ M * η + (ε * ((1 + K0) * (M + η)) + (2 * (Cf * (2 * η)) + η * I + D * η * (M + η))) := by
      intro δ hδ hδr
      obtain ⟨g, hg⟩ := happ 0 δ hδ
      -- the centres
      obtain ⟨ρ, hρ⟩ := (g.2.2.1.isCompact).isBounded.subset_closedBall (0 : ℂ)
      set N := closure (⋃ n, R n) ∩ closedBall (0 : ℂ) ρ with hN
      have hNc : IsCompact N := (isCompact_closedBall _ _).inter_left isClosed_closure
      obtain ⟨P, hPA, hPs, hPc⟩ := exists_separated hNc (A := ⋃ n, R n) inter_subset_left hδ
      obtain ⟨k, hk⟩ : ∃ k, (P : Set ℂ) ⊆ R k := by
        have hd : Directed (· ⊆ ·) R := hmono.directed_le
        exact hd.exists_mem_subset_of_finset_subset_biUnion hPA
      obtain ⟨u, hu⟩ := happ k δ hδ
      have hsub : tsupport (up u).1 ∩ tsupport (up g).1 ⊆ (W k : Set ℂ) ∩ tsupport g.1 :=
        fun z hz => ⟨u.2.2.2 hz.1, hz.2⟩
      set w0 := cutF hδ (up u) (up g) hsub with hw0
      obtain ⟨χ, hχs, hχm, hχ0, hχ1, hχd⟩ := hcut δ hδ P hPs
      have h00 : ContDiff ℝ ∞ w0.1 := w0.2.1
      have h01 : ContDiff ℝ 1 w0.1 := h00.of_le (by exact_mod_cast le_top)
      have hwc : HasCompactSupport w0.1 := w0.2.2.1
      -- the new function
      have hsupp : tsupport (fun z => χ z * w0.1 z) ⊆ (W' : Set ℂ) := by
        intro z hz
        have h1 : z ∈ tsupport w0.1 := tsupport_mul_subset_right hz
        have h2 := w0.2.2.2 h1
        rw [hW']
        rw [hWn] at h2
        refine ⟨h2.1.1, fun hzK => ?_⟩
        have hzN : z ∈ N := ⟨hzK, hρ h2.2⟩
        obtain ⟨p, hp, hzp⟩ := hPc z hzN
        have h3 : z ∈ tsupport χ := tsupport_mul_subset_left hz
        refine (notMem_tsupport_iff_eventuallyEq.2 ?_) h3
        filter_upwards [ball_mem_nhds z hδ] with y hy
        refine hχ0 p hp y ((dist_triangle y z p).trans_lt ?_)
        have : dist y z < δ := hy
        linarith
      set w : zsSub (W' : Set ℂ) := ⟨fun z => χ z * w0.1 z, hχs.mul h00, hwc.mul_left, hsupp⟩ with hw
      -- the neighbourhood of the centres
      set Z := ⋃ p ∈ P, closedBall p (4 * δ) with hZ
      have hZm : MeasurableSet Z := P.measurableSet_biUnion fun _ _ => measurableSet_closedBall
      set E := ∫ z, ‖fderiv ℝ w0.1 z‖ ^ 2 with hE
      have hE0 : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
      have hEi : Integrable fun z => ‖fderiv ℝ w0.1 z‖ ^ 2 := MarkovGermVer.integrable_norm_fderiv_sq h00 hwc
      have h2i : Integrable fun z => w0.1 z ^ 2 :=
        (h00.continuous.pow 2).integrable_of_hasCompactSupport (by
          simpa only [sq] using hwc.mul_left (f := w0.1))
      have hstrip : ∫ z in Z, w0.1 z ^ 2 ≤ C1 * δ ^ 2 * E := by
        have hzero : ∀ z ∈ R k, w0.1 z = 0 := fun z hz =>
          image_eq_zero_of_notMem_tsupport fun c => by
            have h2 := (w0.2.2.2 c).1
            rw [hWn] at h2
            exact h2.2 hz
        have hb1 : ∀ p ∈ P, ∫ z in ball p (5 * δ), w0.1 z ^ 2 ≤
            100 * π ^ 2 * δ ^ 2 * ∫ z in ball p (5 * δ), ‖fderiv ℝ w0.1 z‖ ^ 2 := by
          intro p hp
          obtain ⟨q, hq, hqp⟩ : ∃ q ∈ R k, 5 * δ ≤ ‖q - p‖ := by
            have h1 : r0 ≤ ‖a - p‖ + ‖b - p‖ := by
              rw [hr0]
              have := norm_sub_le (a - p) (b - p)
              rwa [sub_sub_sub_cancel_right] at this
            rcases le_total (‖a - p‖) (‖b - p‖) with h | h
            · exact ⟨b, hmono (Nat.zero_le k) hb, by linarith⟩
            · exact ⟨a, hmono (Nat.zero_le k) ha, by linarith⟩
          refine (poincare_disc h01 (hR k) (hk hp) hq (by positivity) hqp hzero).trans (le_of_eq (by ring))
        have h1 : ∫ z in Z, w0.1 z ^ 2 ≤ ∑ p ∈ P, ∫ z in ball p (5 * δ), w0.1 z ^ 2 := by
          simp only [← fun p => integral_indicator (f := fun z => w0.1 z ^ 2) (μ := volume)
            (measurableSet_ball (x := p) (ε := 5 * δ))]
          rw [← integral_indicator hZm, ← integral_finsetSum _ fun p _ => h2i.indicator measurableSet_ball]
          refine integral_mono (h2i.indicator hZm) (integrable_finsetSum _ fun p _ => h2i.indicator measurableSet_ball)
            fun z => ?_
          have hnn : ∀ p ∈ P, 0 ≤ (ball p (5 * δ)).indicator (fun z => w0.1 z ^ 2) z :=
            fun p _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
          by_cases hz : z ∈ Z
          · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
            have hzp' : z ∈ ball p (5 * δ) := (mem_closedBall.1 hzp).trans_lt (by linarith)
            rw [indicator_of_mem hz]
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hp)
            rw [indicator_of_mem hzp']
          · rw [indicator_of_notMem hz]; exact Finset.sum_nonneg hnn
        refine h1.trans ((Finset.sum_le_sum hb1).trans ?_)
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (sum_ball_le hδ hPs hEi fun _ => sq_nonneg _)
          (by positivity)).trans (le_of_eq (by rw [hC1, hE]; ring))
      have hout : ∀ z ∉ Z, χ z = 1 ∧ fderiv ℝ χ z = 0 := by
        intro z hz
        have h1 : ∀ p ∈ P, 4 * δ < dist z p := fun p hp => by
          by_contra h
          exact hz (mem_iUnion₂.2 ⟨p, hp, not_lt.1 h⟩)
        refine ⟨hχ1 z h1, ?_⟩
        have hZc : IsClosed Z := P.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall
        have he : χ =ᶠ[𝓝 z] fun _ => 1 := by
          filter_upwards [hZc.isOpen_compl.mem_nhds hz] with y hy
          refine hχ1 y fun p hp => ?_
          by_contra h
          exact hy (mem_iUnion₂.2 ⟨p, hp, not_lt.1 h⟩)
        rw [he.fderiv_eq]; exact fderiv_const_apply _
      -- energies
      have hng : ‖gd (up g)‖ ≤ M + δ := by
        have h1 := norm_sub_norm_le (gd (up g)) v
        rw [norm_sub_rev] at h1; linarith
      have hnu : ‖gd (up u)‖ ≤ M + δ := by
        have h1 := norm_sub_norm_le (gd (up u)) v
        rw [norm_sub_rev] at h1; linarith
      have hn0 : ‖gd (up w0)‖ ≤ 4 * (M + δ) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have h1 := norm_cutF hδ (up u) (up g) hsub
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hng 2, pow_le_pow_left₀ (norm_nonneg _) hnu 2]
      have hn0' : ‖gd (up w0)‖ ^ 2 = (2 * π)⁻¹ * E := by rw [norm_gd_sq]; rfl
      have hnw : ‖gd (up w)‖ ≤ K0 * (M + δ) := by
        have hwi : Integrable fun z => ‖fderiv ℝ w.1 z‖ ^ 2 :=
          MarkovGermVer.integrable_norm_fderiv_sq w.2.1 w.2.2.1
        have h1 : ∫ z, ‖fderiv ℝ w.1 z‖ ^ 2 ≤ 2 * E + 2 * (C / δ) ^ 2 * ∫ z in Z, w0.1 z ^ 2 := by
          rw [← integral_indicator hZm, hE, ← integral_const_mul, ← integral_const_mul,
            ← integral_add (hEi.const_mul 2) ((h2i.indicator hZm).const_mul _)]
          refine integral_mono hwi ((hEi.const_mul 2).add ((h2i.indicator hZm).const_mul _)) fun z => ?_
          have hd : fderiv ℝ w.1 z = χ z • fderiv ℝ w0.1 z + w0.1 z • fderiv ℝ χ z :=
            (((hχs.differentiable (by simp)) z).hasFDerivAt.mul
              ((h00.differentiable (by simp)) z).hasFDerivAt).fderiv
          have h2 : ‖χ z • fderiv ℝ w0.1 z‖ ≤ ‖fderiv ℝ w0.1 z‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hχm z).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hχm z).2
          have h3 : ‖w0.1 z • fderiv ℝ χ z‖ ^ 2 ≤ (C / δ) ^ 2 * Z.indicator (fun z => w0.1 z ^ 2) z := by
            by_cases hz : z ∈ Z
            · rw [indicator_of_mem hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hχd z) 2) (sq_nonneg _)
            · rw [indicator_of_notMem hz, (hout z hz).2, smul_zero, norm_zero, mul_zero]
              norm_num
          show ‖fderiv ℝ w.1 z‖ ^ 2 ≤ 2 * ‖fderiv ℝ w0.1 z‖ ^ 2 +
            2 * (C / δ) ^ 2 * Z.indicator (fun z => w0.1 z ^ 2) z
          have h4 := norm_add_le (χ z • fderiv ℝ w0.1 z) (w0.1 z • fderiv ℝ χ z)
          rw [← hd] at h4
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h4.trans (add_le_add h2 le_rfl)) 2,
            sq_nonneg (‖fderiv ℝ w0.1 z‖ - ‖w0.1 z • fderiv ℝ χ z‖)]
        have h5 : ∫ z, ‖fderiv ℝ w.1 z‖ ^ 2 ≤ (2 + 2 * C ^ 2 * C1) * E := by
          refine h1.trans ?_
          have := mul_le_mul_of_nonneg_left hstrip (by positivity : 0 ≤ 2 * (C / δ) ^ 2)
          have e : 2 * (C / δ) ^ 2 * (C1 * δ ^ 2 * E) = 2 * C ^ 2 * C1 * E := by field_simp
          linarith
        have h6 : ‖gd (up w)‖ ^ 2 ≤ (2 + 2 * C ^ 2 * C1) * ‖gd (up w0)‖ ^ 2 := by
          rw [norm_gd_sq, hn0']
          unfold gradEnergy
          have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (2 * π)⁻¹)
          refine this.trans (le_of_eq (by ring))
        refine le_of_sq_le_sq (h6.trans ?_) (by positivity)
        rw [hK0, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn0 2)
          (by positivity : 0 ≤ 2 + 2 * C ^ 2 * C1)
        refine this.trans (le_of_eq (by ring))
      have h0 : ⟪v, gd (up w)⟫ = 0 := (Submodule.mem_orthogonal' _ _).1 ho _ (gd_mem w)
      have e : M ^ 2 = ⟪v, v - gd (up g)⟫ + (⟪v - gd (up f), gd (up g) - gd (up w)⟫ +
          ⟪gd (up f), gd (up g) - gd (up w)⟫) := by
        rw [← inner_add_left, sub_add_cancel, inner_sub_right, inner_sub_right, h0, real_inner_self_eq_norm_sq]; ring
      have i1 : ⟪v, v - gd (up g)⟫ ≤ M * δ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hg hM0)
      have i2 : ⟪v - gd (up f), gd (up g) - gd (up w)⟫ ≤ ε * ((1 + K0) * (M + δ)) := by
        refine (real_inner_le_norm _ _).trans (mul_le_mul hf ?_ (norm_nonneg _) hε.le)
        have := norm_sub_le (gd (up g)) (gd (up w))
        linarith
      have i3 : ⟪gd (up f), gd (up g) - gd (up w)⟫ ≤ 2 * (Cf * (2 * δ)) + δ * I + D * δ * (M + δ) := by
        obtain ⟨u', hu'⟩ := up_mono (W' := W 0) (show W k ≤ W 0 from by
          show (W k : Set ℂ) ⊆ W 0
          rw [hWn, hWn]; exact sdiff_subset_sdiff_right (hmono (Nat.zero_le k))) u
        have h1 := hCb (u' - g)
        have h2 : ‖gd (up (u' - g))‖ ≤ 2 * δ := by
          have h3 : gd (up (u' - g)) = (gd (up u) - v) + (v - gd (up g)) := by
            rw [sub_add_sub_cancel, ← hu', ← map_sub]; rfl
          rw [h3]
          refine (norm_add_le _ _).trans ?_
          rw [norm_sub_rev (gd (up u))]; linarith
        have h3 : ∀ z, (u' - g).1 z = u.1 z - g.1 z := fun z => by
          show u'.1 z - g.1 z = _
          rw [show u'.1 = u.1 from congrArg Subtype.val hu']
        have h4 : Integrable fun z => |ψ z| * |(u' - g).1 z| :=
          (ψ.continuous.abs.mul (u' - g).2.1.continuous.abs).integrable_of_hasCompactSupport
            (ψ.hasCompactSupport.abs.mul_right)
        have h5 : Integrable fun z => |ψ z| :=
          ψ.continuous.abs.integrable_of_hasCompactSupport ψ.hasCompactSupport.abs
        set k0 : ℂ → ℝ := Z.indicator fun z => |w0.1 z| with hk0
        have hk0i : Integrable k0 :=
          (h00.continuous.abs.integrable_of_hasCompactSupport hwc.abs).indicator hZm
        have h6 : Integrable fun z => |ψ z| * k0 z := by
          have : (fun z => |ψ z| * k0 z) = Z.indicator fun z => |ψ z| * |w0.1 z| := by
            funext z; simp only [hk0, indicator]; split_ifs <;> simp
          rw [this]
          exact ((ψ.continuous.abs.mul h00.continuous.abs).integrable_of_hasCompactSupport
            (ψ.hasCompactSupport.abs.mul_right)).indicator hZm
        have h7 : ∫ z, |ψ z| * k0 z ≤ D * δ * (M + δ) := by
          have hm1 : MemLp (fun z => |ψ z|) 2 volume :=
            (ψ.continuous.abs).memLp_of_hasCompactSupport ψ.hasCompactSupport.abs
          have hm2 : MemLp k0 2 volume :=
            (h00.continuous.abs.memLp_of_hasCompactSupport hwc.abs).indicator hZm
          have hcs := MarkovVer2.sq_integral_mul_le (μ := volume) (ρ := fun z => |ψ z|) (f := k0)
            (hm1.integrable_sq) (hm2.integrable_sq) h6
          have e1 : ∫ z, |ψ z| ^ 2 = Q := by simp only [sq_abs, hQ]
          have e2 : ∫ z, k0 z ^ 2 = ∫ z in Z, w0.1 z ^ 2 := by
            rw [← integral_indicator hZm]
            congr 1; funext z; simp only [hk0, indicator]; split_ifs <;> simp [sq_abs]
          rw [e1, e2] at hcs
          have hE16 : E ≤ 32 * π * (M + δ) ^ 2 := by
            have h8 := pow_le_pow_left₀ (norm_nonneg _) hn0 2
            rw [hn0', inv_mul_le_iff₀ (by positivity)] at h8
            linarith
          refine le_of_sq_le_sq (hcs.trans ?_) (by positivity)
          rw [mul_pow, mul_pow, hD, Real.sq_sqrt (by positivity)]
          have := mul_le_mul_of_nonneg_left (hstrip.trans (mul_le_mul_of_nonneg_left hE16 (by positivity))) hQ0
          refine this.trans (le_of_eq (by ring))
        rw [← map_sub, hpair]
        refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
        have i45 : Integrable fun z => 2 * (|ψ z| * |(u' - g).1 z|) + δ * |ψ z| :=
          (h4.const_mul 2).add (h5.const_mul δ)
        calc ∫ z, |ψ z * (up g - up w).1 z|
            ≤ ∫ z, (2 * (|ψ z| * |(u' - g).1 z|) + δ * |ψ z| + |ψ z| * k0 z) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) (i45.add h6)
                (ae_of_all _ fun z => ?_)
              show |ψ z * (g.1 z - χ z * w0.1 z)| ≤ 2 * (|ψ z| * |(u' - g).1 z|) + δ * |ψ z| + |ψ z| * k0 z
              have t1 : |g.1 z - w0.1 z| ≤ 2 * |u.1 z - g.1 z| + δ := tr_sub hδ (u.1 z) (g.1 z)
              have t2 : |w0.1 z - χ z * w0.1 z| ≤ k0 z := by
                by_cases hz : z ∈ Z
                · rw [hk0, indicator_of_mem hz, ← one_sub_mul, abs_mul,
                    abs_of_nonneg (sub_nonneg.2 (hχm z).2)]
                  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hχm z).1)
                · rw [hk0, indicator_of_notMem hz, (hout z hz).1, one_mul, sub_self, abs_zero]
              have t3 := abs_sub_le (g.1 z) (w0.1 z) (χ z * w0.1 z)
              rw [abs_mul, h3]
              have := mul_le_mul_of_nonneg_left (t3.trans (add_le_add t1 t2)) (abs_nonneg (ψ z))
              linarith
          _ = 2 * (∫ z, |ψ z| * |(u' - g).1 z|) + δ * I + ∫ z, |ψ z| * k0 z := by
              rw [integral_add i45 h6, integral_add (h4.const_mul 2) (h5.const_mul δ), integral_const_mul,
                integral_const_mul]
          _ ≤ _ := by
              have := h1.trans (mul_le_mul_of_nonneg_left h2 hCf)
              linarith
      linarith
    have hc : Tendsto (fun η : ℝ => M * η + (ε * ((1 + K0) * (M + η)) + (2 * (Cf * (2 * η)) + η * I + D * η * (M + η))))
        (𝓝[>] 0) (𝓝 (M * 0 + (ε * ((1 + K0) * (M + 0)) + (2 * (Cf * (2 * 0)) + 0 * I + D * 0 * (M + 0))))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ η in 𝓝[>] (0:ℝ), M ^ 2 ≤
        M * η + (ε * ((1 + K0) * (M + η)) + (2 * (Cf * (2 * η)) + η * I + D * η * (M + η))) := by
      have : ∀ᶠ η in 𝓝[>] (0:ℝ), η ≤ r0 / 10 :=
        (eventually_le_nhds (by positivity : (0:ℝ) < r0 / 10)).filter_mono nhdsWithin_le_nhds
      filter_upwards [this, self_mem_nhdsWithin] with η h1 h2 using hstep η h2 h1
    refine (ge_of_tendsto hc hev).trans (le_of_eq (by ring))
  have hz : M ^ 2 ≤ 0 := by
    have hc : Tendsto (fun ε : ℝ => ε * ((1 + K0) * M)) (𝓝[>] 0) (𝓝 (0 * ((1 + K0) * M))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    refine (ge_of_tendsto hc (eventually_mem_nhdsWithin.mono key)).trans (le_of_eq (by ring))
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hz (sq_nonneg M)))

/-- **The Green forms along domains whose holes are increasing continua.** -/
theorem tendsto_green_continua {U : Window} {W : ℕ → Window} {W' : Window} {V : Set ℂ} {R : ℕ → Set ℂ}
    (hW : ZBAdmissible (W 0)) (hR : ∀ n, IsPreconnected (R n)) (hmono : Monotone R) (hnt : (R 0).Nontrivial)
    (hWn : ∀ n, points (W n) = V \ R n) (hW' : points W' = V \ closure (⋃ n, R n)) (φ : Test U) :
    Tendsto (fun n => greenCov (points (W n)) φ φ) atTop (𝓝 (greenCov (points W') φ φ)) := by
  have hanti : Antitone W := fun i j h => by
    show points (W j) ⊆ points (W i)
    rw [hWn, hWn]; exact sdiff_subset_sdiff_right (hmono h)
  have hle : ∀ n, W' ≤ W n := fun n => by
    show points W' ⊆ points (W n)
    rw [hWn, hW']
    exact sdiff_subset_sdiff_right ((subset_iUnion R n).trans subset_closure)
  have ha : ∀ n, ZBAdmissible (W n) := fun n => InteractingSLE.GFF.zbAdmissible_mono (hanti (Nat.zero_le n)) hW
  have h := IGBlueprint.Lib.N4_5O.tendsto_starProjection_anti (fun n => rg (W n)) (fun _ _ h => rg_mono (hanti h))
    (fun n => isClosed_rg (W n)) (rg W') (fun n => rg_mono (hle n))
    (fun v hv ho => eq_zero_of_forall hW hR hmono hnt hWn hW' hv ho) (rv (W 0) (extC U φ))
  rw [starProjection_rv (hle 0) hW (extC U φ)] at h
  have h' : Tendsto (fun n => rv (W n) (extC U φ)) atTop (𝓝 (rv W' (extC U φ))) :=
    h.congr fun n => starProjection_rv (hanti (Nat.zero_le n)) hW (extC U φ)
  rw [green_sq (InteractingSLE.GFF.zbAdmissible_mono (hle 0) hW)]
  simp only [fun n => green_sq (ha n) φ]
  exact h'.norm.pow 2

end IGBlueprint.PrintedIV.Holes

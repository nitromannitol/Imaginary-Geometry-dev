import IGBlueprint.Lib.N12_2FinOscKer
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Node 12.2: small changes of an integral

`tv_lint`: integrals of a function with values in `[0,1]` under two laws which are close. `ends_close`: the same for two functions which
agree on sets of full measure. `avg_diff`: averages over a parameter. `quot_close`: quotients. `rep_set`: values attained at good points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N12_2Fin.Osc

open IGBlueprint

section Tv

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem tv_apply {ε : ℝ} (h : tv μ ν < ε) {A : Set X} (hA : MeasurableSet A) : |(μ A).toReal - (ν A).toReal| ≤ ε := by
  refine le_trans ?_ h.le
  refine le_csSup ⟨(μ univ).toReal + (ν univ).toReal, ?_⟩ ⟨A, hA, rfl⟩
  rintro _ ⟨B, -, rfl⟩
  have h1 : (μ B).toReal ≤ (μ univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  have h2 : (ν B).toReal ≤ (ν univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  have h3 := ENNReal.toReal_nonneg (a := μ B)
  have h4 := ENNReal.toReal_nonneg (a := ν B)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tv_le {ε : ℝ} (h : tv μ ν < ε) {A : Set X} (hA : MeasurableSet A) : μ A ≤ ν A + ENNReal.ofReal ε := by
  have h1 := (abs_le.1 (tv_apply h hA)).2
  have h2 : 0 ≤ ε := (abs_nonneg _).trans (tv_apply h hA)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_toReal (measure_ne_top ν A), ← ENNReal.ofReal_add ENNReal.toReal_nonneg h2]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem tv_lint {ε : ℝ} (h : tv μ ν < ε) {f : X → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + ENNReal.ofReal ε := by
  have h0 : ∀ x, f x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (h1 x)
  have key : ∀ m : Measure X, ∫⁻ x, f x ∂m = ∫⁻ t in Ioc (0 : ℝ) 1, m {x | t < (f x).toReal} := fun m => by
    have e1 : ∫⁻ x, f x ∂m = ∫⁻ x, ENNReal.ofReal (f x).toReal ∂m := lintegral_congr fun x => (ENNReal.ofReal_toReal (h0 x)).symm
    rw [e1, lintegral_eq_lintegral_meas_lt m (.of_forall fun x => ENNReal.toReal_nonneg) hf.ennreal_toReal.aemeasurable,
      ← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have e2 : ∫⁻ t in Ioi (1 : ℝ), m {x | t < (f x).toReal} = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans lintegral_zero
      have : {x | t < (f x).toReal} = ∅ := eq_empty_of_forall_notMem fun x hx => by
        have h3 := ENNReal.toReal_mono ENNReal.one_ne_top (h1 x)
        rw [ENNReal.toReal_one] at h3
        exact absurd (lt_trans (show (1 : ℝ) < t from ht) hx) (not_lt.2 h3)
      show m _ = 0
      rw [this, measure_empty]
    rw [e2, add_zero]
  rw [key μ, key ν]
  calc _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, (ν {x | t < (f x).toReal} + ENNReal.ofReal ε) :=
        lintegral_mono fun t => tv_le h (measurableSet_lt measurable_const hf.ennreal_toReal)
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- **Two functions which agree on sets of full measure**, and two laws which are close. -/
theorem ends_le {ε : ℝ} (h : tv μ ν < ε) {f g : X → ℝ≥0∞} (hg : Measurable g) (h1 : ∀ x, f x ≤ 1) (h2 : ∀ x, g x ≤ 1)
    {U V : Set X} (hU : ∀ᵐ x ∂μ, x ∈ U) (hV : ∀ᵐ x ∂ν, x ∈ V) (he : ∀ x ∈ U, x ∈ V → f x = g x) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂ν + 2 * ENNReal.ofReal ε := by
  obtain ⟨N, a1, mN, a2⟩ := exists_measurable_superset_of_null (ae_iff.1 hV)
  have h3 : μ N ≤ ENNReal.ofReal ε := by simpa [a2] using tv_le h mN
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, (g x + N.indicator 1 x) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hU] with x hx
        by_cases hN : x ∈ N
        · rw [indicator_of_mem hN]; exact (h1 x).trans (le_add_left le_rfl)
        · rw [he x hx (by_contra fun hv => hN (a1 hv))]; exact le_add_right le_rfl
    _ = ∫⁻ x, g x ∂μ + μ N := by rw [lintegral_add_left hg, lintegral_indicator_one mN]
    _ ≤ (∫⁻ x, g x ∂ν + ENNReal.ofReal ε) + ENNReal.ofReal ε := add_le_add (tv_lint h hg h2) h3
    _ = _ := by rw [two_mul, add_assoc]

theorem tv_comm' : tv μ ν = tv ν μ := by unfold tv; simp only [abs_sub_comm (μ _).toReal]

theorem lint_fin {f : X → ℝ≥0∞} (h1 : ∀ x, f x ≤ 1) : ∫⁻ x, f x ∂μ ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_ne_top μ univ) ((lintegral_mono h1).trans (by simp))

theorem ends_close {ε : ℝ} (h : tv μ ν < ε) {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (h1 : ∀ x, f x ≤ 1) (h2 : ∀ x, g x ≤ 1)
    {U V : Set X} (hU : ∀ᵐ x ∂μ, x ∈ U) (hV : ∀ᵐ x ∂ν, x ∈ V) (he : ∀ x ∈ U, x ∈ V → f x = g x) :
    |(∫⁻ x, f x ∂μ).toReal - (∫⁻ x, g x ∂ν).toReal| ≤ 2 * ε := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (tv_apply h MeasurableSet.univ)
  have e : (2 * ENNReal.ofReal ε).toReal = 2 * ε := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h0]; rfl
  have h' : tv ν μ < ε := by rw [tv_comm' (μ := ν) (ν := μ)]; exact h
  have t : 2 * ENNReal.ofReal ε ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have a := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨lint_fin (μ := ν) h2, t⟩) (ends_le h hg h1 h2 hU hV he)
  have b := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨lint_fin (μ := μ) h1, t⟩)
    (ends_le h' hf h2 h1 hV hU fun x a b => (he x b a).symm)
  rw [ENNReal.toReal_add (lint_fin h2) t, e] at a
  rw [ENNReal.toReal_add (lint_fin h1) t, e] at b
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Tv

/-- Averages over a parameter. -/
theorem int_diff {Y : Type} [MeasurableSpace Y] {θ : Measure Y} [IsProbabilityMeasure θ] {f g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {M e : ℝ} (h : ∀ᵐ y ∂θ, f y ≤ ENNReal.ofReal M ∧ g y ≤ ENNReal.ofReal M ∧ |(f y).toReal - (g y).toReal| ≤ e) :
    |(∫⁻ y, f y ∂θ).toReal - (∫⁻ y, g y ∂θ).toReal| ≤ e := by
  have i1 : Integrable (fun y => (f y).toReal) θ := by
    refine Integrable.of_bound hf.ennreal_toReal.aestronglyMeasurable (ENNReal.ofReal M).toReal ?_
    filter_upwards [h] with y hy
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hy.1
  have i2 : Integrable (fun y => (g y).toReal) θ := by
    refine Integrable.of_bound hg.ennreal_toReal.aestronglyMeasurable (ENNReal.ofReal M).toReal ?_
    filter_upwards [h] with y hy
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hy.2.1
  rw [← integral_toReal hf.aemeasurable (h.mono fun y hy => hy.1.trans_lt ENNReal.ofReal_lt_top),
    ← integral_toReal hg.aemeasurable (h.mono fun y hy => hy.2.1.trans_lt ENNReal.ofReal_lt_top), ← integral_sub i1 i2]
  have h2 := norm_integral_le_of_norm_le_const (μ := θ) (f := fun y => (f y).toReal - (g y).toReal) (C := e) (h.mono fun y hy => hy.2.2)
  simpa using h2

variable {X S O : Type} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace O] [StandardBorelSpace X] [StandardBorelSpace S]
  [StandardBorelSpace O] [Nonempty O]

/-- **Averages over a parameter** change little between good samples. -/
theorem avg_diff {ρ : Kernel X O} [IsFiniteKernel ρ] {τ : Kernel (X × S) O} [IsMarkovKernel τ] {s : O → S} (hs : Measurable s) {x : X}
    {Y : Type} [MeasurableSpace Y] {θ : Measure Y} [IsProbabilityMeasure θ] {f : Y × O → ℝ≥0∞} (hf : Measurable f) {M e : ℝ} {B : Set O}
    (mB : MeasurableSet B) (h : ∀ᵐ y ∂θ, ∀ᵐ q ∂twin ρ τ hs x, f (y, q.1) ≤ ENNReal.ofReal M ∧ f (y, q.2) ≤ ENNReal.ofReal M ∧
      (q.1 ∉ B → q.2 ∉ B → |(f (y, q.1)).toReal - (f (y, q.2)).toReal| ≤ e)) :
    ∀ᵐ q ∂twin ρ τ hs x, q.1 ∉ B → q.2 ∉ B → |(∫⁻ y, f (y, q.1) ∂θ).toReal - (∫⁻ y, f (y, q.2) ∂θ).toReal| ≤ e := by
  have m1 : Measurable fun q : Y × (O × O) => f (q.1, q.2.1) := hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have m2 : Measurable fun q : Y × (O × O) => f (q.1, q.2.2) := hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have b1 : MeasurableSet {q : Y × (O × O) | q.2.1 ∈ B} := (measurable_fst.comp measurable_snd) mB
  have b2 : MeasurableSet {q : Y × (O × O) | q.2.2 ∈ B} := (measurable_snd.comp measurable_snd) mB
  have b3 : MeasurableSet {q : Y × (O × O) | |(f (q.1, q.2.1)).toReal - (f (q.1, q.2.2)).toReal| ≤ e} :=
    measurableSet_le (continuous_abs.measurable.comp (m1.ennreal_toReal.sub m2.ennreal_toReal)) measurable_const
  have mE : MeasurableSet {q : Y × (O × O) | f (q.1, q.2.1) ≤ ENNReal.ofReal M ∧ f (q.1, q.2.2) ≤ ENNReal.ofReal M ∧
      (q.2.1 ∉ B → q.2.2 ∉ B → |(f (q.1, q.2.1)).toReal - (f (q.1, q.2.2)).toReal| ≤ e)} := by
    refine (measurableSet_le m1 measurable_const).inter ((measurableSet_le m2 measurable_const).inter ?_)
    refine (b1.union (b2.union b3)).congr (Set.ext fun q => ?_)
    show (q.2.1 ∈ B ∨ q.2.2 ∈ B ∨ _) ↔ (q.2.1 ∉ B → q.2.2 ∉ B → _)
    tauto
  filter_upwards [twin_swap hs mE h] with q hq h1 h2
  exact int_diff (hf.comp measurable_prodMk_right) (hf.comp measurable_prodMk_right) (hq.mono fun y hy => ⟨hy.1, hy.2.1, hy.2.2 h1 h2⟩)

/-- Quotients. -/
theorem quot_close {N N' d d' M e c : ℝ} (hM : 0 < M) (hc : 0 < c) (hN : 0 ≤ N') (hN' : N' ≤ M) (hd : 1 / M ^ 2 ≤ d) (hd' : 1 / M ^ 2 ≤ d')
    (h1 : |N - N'| ≤ e) (h2 : |d - d'| ≤ e) : |N / (c * d) - N' / (c * d')| ≤ (M ^ 2 + M ^ 5) * e / c := by
  have p : 0 < 1 / M ^ 2 := by positivity
  have q := p.trans_le hd
  have q' := p.trans_le hd'
  have he : 0 ≤ e := (abs_nonneg _).trans h1
  have i1 : 1 / d ≤ M ^ 2 := by rw [div_le_iff₀ q]; rw [div_le_iff₀ (by positivity)] at hd; linarith
  have i2 : 1 / d' ≤ M ^ 2 := by rw [div_le_iff₀ q']; rw [div_le_iff₀ (by positivity)] at hd'; linarith
  have e1 : N / (c * d) - N' / (c * d') = ((N - N') * (1 / d) - N' * (d - d') * (1 / d) * (1 / d')) / c := by field_simp; ring
  rw [e1, abs_div, abs_of_pos hc]
  refine div_le_div_of_nonneg_right ?_ hc.le
  have a1 : |(N - N') * (1 / d)| ≤ e * M ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / d)]
    exact mul_le_mul h1 i1 (by positivity) he
  have a2 : |N' * (d - d') * (1 / d) * (1 / d')| ≤ M * e * M ^ 2 * M ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / d), abs_of_pos (by positivity : 0 < 1 / d'), abs_of_nonneg hN]
    refine mul_le_mul (mul_le_mul (mul_le_mul hN' h2 (abs_nonneg _) hM.le) i1 (by positivity) (by positivity)) i2 (by positivity) (by positivity)
  calc _ ≤ _ := abs_sub _ _
    _ ≤ e * M ^ 2 + M * e * M ^ 2 * M ^ 2 := add_le_add a1 a2
    _ = _ := by ring

/-- **Values attained at good points.** -/
theorem rep_set {μ : Measure O} [IsFiniteMeasure μ] {o : O → X} (ho : Measurable o) (N : Set O) :
    ∃ B : Set X, MeasurableSet B ∧ μ (o ⁻¹' B) ≤ μ N ∧ ∀ v ∉ B, ∃ u, u ∉ N ∧ o u = v := by
  set N' := toMeasurable μ N
  have mN : MeasurableSet N' := measurableSet_toMeasurable _ _
  set κ := condDistrib id o μ
  have hc : μ.map o ⊗ₘ κ = μ.map fun u => (o u, u) := compProd_map_condDistrib ho.aemeasurable aemeasurable_id
  have h1 : ∀ᵐ v ∂μ.map o, ∀ᵐ u ∂κ v, o u = v := by
    have hs : MeasurableSet {q : X × O | o q.2 = q.1} := measurableSet_eq_fun (ho.comp measurable_snd) measurable_fst
    refine (Measure.ae_compProd_iff hs).1 ?_
    rw [hc]
    exact (ae_map_iff (ho.prodMk measurable_id).aemeasurable hs).2 (.of_forall fun u => rfl)
  obtain ⟨Z, z1, mZ, z2⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have mκ : Measurable fun v => κ v N' := κ.measurable_coe mN
  have mB : MeasurableSet {v | κ v N' = 1} := mκ (measurableSet_singleton 1)
  refine ⟨Z ∪ {v | κ v N' = 1}, mZ.union mB, ?_, fun v hv => ?_⟩
  · rw [← Measure.map_apply ho (mZ.union mB)]
    refine (measure_union_le _ _).trans ?_
    rw [z2, zero_add, ← measure_toMeasurable N]
    calc _ = ∫⁻ v in {v | κ v N' = 1}, κ v N' ∂μ.map o := by
          rw [setLIntegral_congr_fun mB (g := fun _ => 1) fun v hv => hv, setLIntegral_one]
      _ ≤ ∫⁻ v, κ v N' ∂μ.map o := setLIntegral_le_lintegral _ _
      _ = μ N' := by
          have h3 : (μ.map o ⊗ₘ κ) (Prod.snd ⁻¹' N') = ∫⁻ v, κ v N' ∂μ.map o := Measure.compProd_apply (measurable_snd mN)
          have mp : Measurable fun u => (o u, u) := ho.prodMk measurable_id
          rw [← h3, hc, Measure.map_apply mp (measurable_snd mN)]; rfl
  · have a1 : ∀ᵐ u ∂κ v, o u = v := by_contra fun h => hv (Or.inl (z1 h))
    have a2 : κ v N' ≠ 1 := fun h => hv (Or.inr h)
    by_contra hn
    push Not at hn
    refine a2 ?_
    have a3 : ∀ᵐ u ∂κ v, u ∈ N' := a1.mono fun u hu => by_contra fun h => hn u (fun hN => h (subset_toMeasurable _ _ hN)) hu
    exact (mem_ae_iff_prob_eq_one mN).1 a3

end IGBlueprint.Lib.N12_2Fin.Osc

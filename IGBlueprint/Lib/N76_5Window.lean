import IGBlueprint.Laws

/-! The window of the disk law: its scaling and positivity under the weight in the added constant,
and the choice of a shift which puts the ratio of two shore lengths into a window. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.N765

/-- Shapes with lengths `a`, `b` and constants `c` for which the lengths lie in `δ(4,5) × δ(8,9)`. -/
def windowSet {Z : Type*} (γ : ℝ) (a b : Z → ℝ) (δ : ℝ) : Set (Z × ℝ) :=
  {z | Real.exp (γ * z.2 / 2) * a z.1 / δ ∈ Ioo 4 5 ∧ Real.exp (γ * z.2 / 2) * b z.1 / δ ∈ Ioo 8 9}

theorem measurableSet_windowSet {Z : Type*} [MeasurableSpace Z] (γ : ℝ) {a b : Z → ℝ}
    (ha : Measurable a) (hb : Measurable b) (δ : ℝ) : MeasurableSet (windowSet γ a b δ) := by
  have h : ∀ f : Z → ℝ, Measurable f →
      Measurable fun z : Z × ℝ => Real.exp (γ * z.2 / 2) * f z.1 / δ := fun f hf => by
    have h1 : Measurable fun z : Z × ℝ => Real.exp (γ * z.2 / 2) := by fun_prop
    exact (h1.mul (hf.comp measurable_fst)).div_const δ
  exact (h a ha measurableSet_Ioo).inter (h b hb measurableSet_Ioo)

/-- **Scaling of the window.** -/
theorem window_scaling {Z : Type*} [MeasurableSpace Z] (G : Measure Z) [SFinite G] {γ m : ℝ}
    (hγ : 0 < γ) {a b : Z → ℝ} (ha : Measurable a) (hb : Measurable b) {δ : ℝ} (hδ : 0 < δ) :
    (G.prod (weight volume fun c => γ / 2 * Real.exp (-m * c))) (windowSet γ a b δ) =
      ENNReal.ofReal (δ ^ (-(2 * m / γ))) *
        (G.prod (weight volume fun c => γ / 2 * Real.exp (-m * c))) (windowSet γ a b 1) := by
  set f : ℝ → ℝ≥0∞ := fun c => ENNReal.ofReal (γ / 2 * Real.exp (-m * c)) with hf
  have hfm : Measurable f := by rw [hf]; fun_prop
  have : SFinite (weight volume fun c => γ / 2 * Real.exp (-m * c)) := by
    unfold weight; infer_instance
  rw [Measure.prod_apply (measurableSet_windowSet γ ha hb δ),
    Measure.prod_apply (measurableSet_windowSet γ ha hb 1),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  set t := 2 / γ * Real.log δ with ht
  set B : ℝ → Set ℝ := fun d => Prod.mk z ⁻¹' windowSet γ a b d with hB
  have hBm : ∀ d, MeasurableSet (B d) := fun d =>
    measurable_prodMk_left (measurableSet_windowSet γ ha hb d)
  have hshift : ∀ c, c + t ∈ B δ ↔ c ∈ B 1 := by
    intro c
    have e : Real.exp (γ * (c + t) / 2) = Real.exp (γ * c / 2) * δ := by
      have : γ * (c + t) / 2 = γ * c / 2 + Real.log δ := by
        rw [ht]; field_simp
      rw [this, Real.exp_add, Real.exp_log hδ]
    have e' : ∀ x : ℝ, Real.exp (γ * c / 2) * δ * x / δ = Real.exp (γ * c / 2) * x / 1 := by
      intro x; field_simp
    simp only [hB, windowSet, mem_preimage, mem_setOf_eq, e, e']
  have hexp : Real.exp (-m * t) = δ ^ (-(2 * m / γ)) := by
    rw [Real.rpow_def_of_pos hδ, ht]; congr 1; field_simp
  have hft : ∀ c, f (c + t) = ENNReal.ofReal (δ ^ (-(2 * m / γ))) * f c := by
    intro c
    simp only [hf]
    rw [← hexp, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_add, Real.exp_add]; ring
  change weight volume _ (B δ) = _ * weight volume _ (B 1)
  unfold weight
  rw [withDensity_apply _ (hBm δ), withDensity_apply _ (hBm 1), ← lintegral_indicator (hBm δ),
    ← lintegral_indicator (hBm 1), ← lintegral_add_right_eq_self ((B δ).indicator f) t,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun c => ?_
  by_cases h : c ∈ B 1
  · rw [indicator_of_mem h, indicator_of_mem ((hshift c).2 h), hft]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt (hshift c).1 h), mul_zero]

/-- **Positivity of the window**, when the shapes with ratio of lengths in `(4/9, 5/8)` have mass. -/
theorem window_pos {Z : Type*} [MeasurableSpace Z] (G : Measure Z) [SFinite G] {γ m : ℝ}
    (hγ : 0 < γ) {a b : Z → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hG : G {z | 0 < a z ∧ 0 < b z ∧ a z / b z ∈ Ioo (4 / 9) (5 / 8)} ≠ 0) :
    (G.prod (weight volume fun c => γ / 2 * Real.exp (-m * c))) (windowSet γ a b 1) ≠ 0 := by
  set w := weight volume fun c => γ / 2 * Real.exp (-m * c) with hw
  have : SFinite w := by rw [hw]; unfold weight; infer_instance
  have hS := measurableSet_windowSet γ ha hb 1
  rw [Measure.prod_apply hS]
  refine ((lintegral_pos_iff_support (measurable_measure_prodMk_left hS)).2 ?_).ne'
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hG) (measure_mono fun z hz => ?_)
  obtain ⟨haz, hbz, h1, h2⟩ := hz
  have r1 := (lt_div_iff₀ hbz).1 h1
  have r2 := (div_lt_iff₀ hbz).1 h2
  set lo := max (4 / a z) (8 / b z) with hlo
  set hi := min (5 / a z) (9 / b z) with hhi
  have hlo0 : 0 < lo := lt_max_of_lt_left (div_pos (by norm_num) haz)
  have hlt : lo < hi := by
    refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)
    · exact div_lt_div_of_pos_right (by norm_num) haz
    · rw [div_lt_div_iff₀ haz hbz]; linarith
    · rw [div_lt_div_iff₀ hbz haz]; linarith
    · exact div_lt_div_of_pos_right (by norm_num) hbz
  have hint : Ioo (2 / γ * Real.log lo) (2 / γ * Real.log hi) ⊆
      Prod.mk z ⁻¹' windowSet γ a b 1 := by
    intro c hc
    have e : γ * (2 / γ * Real.log lo) / 2 = Real.log lo := by field_simp
    have e' : γ * (2 / γ * Real.log hi) / 2 = Real.log hi := by field_simp
    have h3 : lo < Real.exp (γ * c / 2) := by
      rw [← Real.exp_log hlo0, Real.exp_lt_exp, ← e]
      have := mul_lt_mul_of_pos_left hc.1 hγ
      linarith
    have h4 : Real.exp (γ * c / 2) < hi := by
      rw [← Real.exp_log (hlo0.trans hlt), Real.exp_lt_exp, ← e']
      have := mul_lt_mul_of_pos_left hc.2 hγ
      linarith
    have a1 := (div_lt_iff₀ haz).1 (lt_of_le_of_lt (le_max_left _ _) h3)
    have a2 := (div_lt_iff₀ hbz).1 (lt_of_le_of_lt (le_max_right _ _) h3)
    have a3 := (lt_div_iff₀ haz).1 (lt_of_lt_of_le h4 (min_le_left _ _))
    have a4 := (lt_div_iff₀ hbz).1 (lt_of_lt_of_le h4 (min_le_right _ _))
    change _ ∧ _
    simp only [div_one]
    exact ⟨⟨a1, a3⟩, a2, a4⟩
  have hne : 2 / γ * Real.log lo < 2 / γ * Real.log hi :=
    mul_lt_mul_of_pos_left (Real.log_lt_log hlo0 hlt) (div_pos two_pos hγ)
  change w (Prod.mk z ⁻¹' windowSet γ a b 1) ≠ 0
  refine fun h0 => ?_
  have h5 : w (Ioo (2 / γ * Real.log lo) (2 / γ * Real.log hi)) = 0 := measure_mono_null hint h0
  have hm : Measurable fun c => ENNReal.ofReal (γ / 2 * Real.exp (-m * c)) := by fun_prop
  rw [hw] at h5
  unfold weight at h5
  rw [withDensity_apply_eq_zero hm] at h5
  have h6 : {c : ℝ | ENNReal.ofReal (γ / 2 * Real.exp (-m * c)) ≠ 0} = univ := by
    refine eq_univ_of_forall fun c => ?_
    exact (ENNReal.ofReal_pos.2 (mul_pos (half_pos hγ) (Real.exp_pos _))).ne'
  rw [h6, univ_inter, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h5
  linarith

/-- **A shift puts the ratio into the window.** Two nonzero finite measures, one weighted up and one
weighted down by exponentials of positive bounded functions: some rational parameter gives a ratio of
masses in `(p, q)`. -/
theorem exists_rat_ratio {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ ≠ 0) (hν : ν ≠ 0) {f g : X → ℝ} {B : ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf0 : ∀ x, 0 < f x) (hg0 : ∀ x, 0 < g x) (hfB : ∀ x, f x ≤ B)
    (hgB : ∀ x, g x ≤ B) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ∃ s : ℚ, (∫ x, Real.exp (s * f x) ∂μ) / (∫ x, Real.exp (-s * g x) ∂ν) ∈ Ioo p q := by
  have hint : ∀ (μ : Measure X) [IsFiniteMeasure μ] (h : X → ℝ), Measurable h → (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ B) → ∀ s : ℝ, Integrable (fun x => Real.exp (s * h x)) μ := by
    intro μ _ h hh h0 hB s
    refine Integrable.of_bound (by fun_prop) (Real.exp (|s| * B)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (h0 x)]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _))
  have hcont : ∀ (μ : Measure X) [IsFiniteMeasure μ] (h : X → ℝ), Measurable h → (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ B) → Continuous fun s : ℝ => ∫ x, Real.exp (s * h x) ∂μ := by
    intro μ _ h hh h0 hB
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    refine continuousAt_of_dominated (bound := fun _ => Real.exp ((|s₀| + 1) * B))
      (Eventually.of_forall fun s => (hint μ h hh h0 hB s).aestronglyMeasurable) ?_
      (integrable_const _) (Eventually.of_forall fun x => by fun_prop)
    filter_upwards [Metric.ball_mem_nhds s₀ one_pos] with s hs
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    have h1 : |s| ≤ |s₀| + 1 := by
      have h2 := abs_sub_abs_le_abs_sub s s₀
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith
    exact (mul_le_mul_of_nonneg_right ((le_abs_self s).trans h1) (h0 x)).trans
      (mul_le_mul_of_nonneg_left (hB x) (by positivity))
  have hpos : ∀ (μ : Measure X) [IsFiniteMeasure μ], μ ≠ 0 → ∀ (h : X → ℝ), Measurable h →
      (∀ x, 0 < h x) → (∀ x, h x ≤ B) → 0 < ∫ x, h x ∂μ := by
    intro μ _ hμ h hh h0 hB
    have hi : Integrable h μ := Integrable.of_bound hh.aestronglyMeasurable B
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (h0 x)]; exact hB x)
    rw [integral_pos_iff_support_of_nonneg (fun x => (h0 x).le) hi]
    have : Function.support h = univ := eq_univ_of_forall fun x => (h0 x).ne'
    rw [this]
    exact pos_iff_ne_zero.2 (Measure.measure_univ_eq_zero.not.2 hμ)
  set L := fun s : ℝ => ∫ x, Real.exp (s * f x) ∂μ with hL
  set R := fun s : ℝ => ∫ x, Real.exp (s * g x) ∂ν with hR
  have hLc : Continuous L := hcont μ f hf (fun x => (hf0 x).le) hfB
  have hRc : Continuous R := hcont ν g hg (fun x => (hg0 x).le) hgB
  have : NeZero μ := ⟨hμ⟩
  have : NeZero ν := ⟨hν⟩
  have hLp : ∀ s, 0 < L s := fun s => integral_exp_pos (hint μ f hf (fun x => (hf0 x).le) hfB s)
  have hRp : ∀ s, 0 < R s := fun s => integral_exp_pos (hint ν g hg (fun x => (hg0 x).le) hgB s)
  have hgrow : ∀ (μ : Measure X) [IsFiniteMeasure μ] (h : X → ℝ), Measurable h → (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ B) → ∀ s : ℝ, s * ∫ x, h x ∂μ ≤ ∫ x, Real.exp (s * h x) ∂μ := by
    intro μ _ h hh h0 hB s
    have hi : Integrable h μ := Integrable.of_bound hh.aestronglyMeasurable B
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hB x)
    rw [← integral_const_mul]
    refine integral_mono (hi.const_mul s) (hint μ h hh h0 hB s) fun x => ?_
    have := Real.add_one_le_exp (s * h x)
    linarith
  set F := fun s : ℝ => L s / R (-s) with hF
  have hFc : Continuous F := hLc.div (hRc.comp continuous_neg) fun s => (hRp _).ne'
  set r := (p + q) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hκ := hpos μ hμ f hf hf0 hfB
  have hκ' := hpos ν hν g hg hg0 hgB
  have hhigh : ∃ s, r ≤ F s := by
    set s := max 0 (r * R 0 / ∫ x, f x ∂μ) with hs
    have hs0 : 0 ≤ s := le_max_left _ _
    refine ⟨s, (le_div_iff₀ (hRp _)).2 ?_⟩
    have h1 : R (-s) ≤ R 0 := by
      refine integral_mono (hint ν g hg (fun x => (hg0 x).le) hgB _)
        (hint ν g hg (fun x => (hg0 x).le) hgB _) fun x => Real.exp_le_exp.2 ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (hg0 x).le
    have h2 := (div_le_iff₀ hκ).1 (le_max_right 0 (r * R 0 / ∫ x, f x ∂μ))
    exact (mul_le_mul_of_nonneg_left h1 hr0.le).trans
      (h2.trans (hgrow μ f hf (fun x => (hf0 x).le) hfB s))
  have hlow : ∃ s, F s ≤ r := by
    set s := max 0 (L 0 / r / ∫ x, g x ∂ν) with hs
    have hs0 : 0 ≤ s := le_max_left _ _
    refine ⟨-s, (div_le_iff₀ (hRp _)).2 ?_⟩
    have h1 : L (-s) ≤ L 0 := by
      refine integral_mono (hint μ f hf (fun x => (hf0 x).le) hfB _)
        (hint μ f hf (fun x => (hf0 x).le) hfB _) fun x => Real.exp_le_exp.2 ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (hf0 x).le
    have h2 := (div_le_iff₀ hκ').1 (le_max_right 0 (L 0 / r / ∫ x, g x ∂ν))
    have h3 := (div_le_iff₀' hr0).1 (h2.trans (hgrow ν g hg (fun x => (hg0 x).le) hgB s))
    rw [neg_neg]
    exact h1.trans h3
  obtain ⟨s₁, h₁⟩ := hhigh
  obtain ⟨s₀, h₀⟩ := hlow
  obtain ⟨s, hs⟩ : r ∈ range F := mem_range_of_exists_le_of_exists_ge hFc ⟨s₀, h₀⟩ ⟨s₁, h₁⟩
  have hopen : IsOpen (F ⁻¹' Ioo p q) := isOpen_Ioo.preimage hFc
  have hne : (F ⁻¹' Ioo p q).Nonempty := ⟨s, by
    rw [mem_preimage, hs, hr]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨t, ht⟩ := Rat.denseRange_cast.exists_mem_open hopen hne
  exact ⟨t, ht⟩

end IGBlueprint.N765

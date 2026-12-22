import Mathlib

/-!
# Families of functions with values in `[0,1]` that are close off a small event
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.ExtYuOne

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `g` and `h` differ by at most `η` off an event of mass at most `η`. -/
def Near (μ : Measure Ω) (η : ℝ) (g h : Ω → ℝ) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ μ.real Eᶜ ≤ η ∧ ∀ f ∈ E, |g f - h f| ≤ η

/-- Two families get close. -/
def Small {ι : Type*} (μ : Measure Ω) (F : Filter ι) (g h : ι → Ω → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i in F, Near μ η (g i) (h i)

variable [IsProbabilityMeasure μ] {η : ℝ} {g h g' h' : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem Near.mono {η' : ℝ} (H : Near μ η g h) (hη : η ≤ η') : Near μ η' g h := by
  obtain ⟨E, h1, h2, h3⟩ := H
  exact ⟨E, h1, h2.trans hη, fun f hf => (h3 f hf).trans hη⟩

theorem union_le {A B : Set Ω} {a b : ℝ} (ha : μ.real Aᶜ ≤ a) (hb : μ.real Bᶜ ≤ b) :
    μ.real (A ∩ B)ᶜ ≤ a + b := by
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add ha hb)

/-- A null set may be added. -/
theorem null_inter {A G : Set Ω} {a : ℝ} (ha : μ.real Aᶜ ≤ a) (hG : μ Gᶜ = 0) :
    μ.real (A ∩ G)ᶜ ≤ a := by
  have := union_le (μ := μ) ha (show μ.real Gᶜ ≤ 0 by simp [Measure.real, hG])
  linarith

theorem Near.mul (H : Near μ η g h) (H' : Near μ η g' h') (hh : ∀ f, h f ∈ Icc (0 : ℝ) 1)
    (hg' : ∀ f, g' f ∈ Icc (0 : ℝ) 1) : Near μ (2 * η) (fun f => g f * g' f) fun f => h f * h' f := by
  obtain ⟨E, h1, h2, h3⟩ := H
  obtain ⟨E', h1', h2', h3'⟩ := H'
  refine ⟨E ∩ E', h1.inter h1', by linarith [union_le (μ := μ) h2 h2'], fun f hf => ?_⟩
  have e : g f * g' f - h f * h' f = (g f - h f) * g' f + h f * (g' f - h' f) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hg' f).1, abs_of_nonneg (hh f).1]
  have a1 := mul_le_mul_of_nonneg_left (hg' f).2 (abs_nonneg (g f - h f))
  have a2 := mul_le_mul_of_nonneg_right (hh f).2 (abs_nonneg (g' f - h' f))
  have a3 := h3 f hf.1
  have a4 := h3' f hf.2
  linarith

/-- Close functions have close means. -/
theorem Near.int (H : Near μ η g h) (hg : ∀ f, g f ∈ Icc (0 : ℝ) 1) (hh : ∀ f, h f ∈ Icc (0 : ℝ) 1)
    (mg : AEStronglyMeasurable g μ) (mh : AEStronglyMeasurable h μ) :
    |∫ f, g f ∂μ - ∫ f, h f ∂μ| ≤ 2 * η := by
  obtain ⟨E, h1, h2, h3⟩ := H
  have hη : 0 ≤ η := measureReal_nonneg.trans h2
  have ig : Integrable g μ := Integrable.of_bound mg 1 (ae_of_all _ fun f => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg f).1]; exact (hg f).2)
  have ih : Integrable h μ := Integrable.of_bound mh 1 (ae_of_all _ fun f => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hh f).1]; exact (hh f).2)
  rw [← integral_sub ig ih]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∀ f, |g f - h f| ≤ η + Eᶜ.indicator (fun _ => (1 : ℝ)) f := fun f => by
    by_cases hf : f ∈ E
    · rw [indicator_of_notMem (by simpa using hf)]
      have := h3 f hf; linarith
    · rw [indicator_of_mem (by simpa using hf)]
      have : |g f - h f| ≤ 1 := abs_le.2 ⟨by linarith [(hg f).1, (hh f).2], by linarith [(hg f).2, (hh f).1]⟩
      linarith
  have i2 : Integrable (fun f => η + Eᶜ.indicator (fun _ => (1 : ℝ)) f) μ :=
    (integrable_const _).add ((integrable_const _).indicator h1.compl)
  refine (integral_mono (ig.sub ih).abs i2 hb).trans ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator h1.compl),
    integral_indicator h1.compl]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one, measureReal_restrict_apply_univ]
  linarith

variable {ι : Type*} {F : Filter ι} {G H G' H' : ι → Ω → ℝ}

theorem Small.mul (h1 : Small μ F G H) (h2 : Small μ F G' H') (hh : ∀ i f, H i f ∈ Icc (0 : ℝ) 1)
    (hg' : ∀ i f, G' i f ∈ Icc (0 : ℝ) 1) :
    Small μ F (fun i f => G i f * G' i f) fun i f => H i f * H' i f := fun η hη => by
  filter_upwards [h1 (η / 2) (by linarith), h2 (η / 2) (by linarith)] with i a b
  exact (a.mul b (hh i) (hg' i)).mono (by linarith)

theorem mem_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩

theorem mem_prod {α : Type*} {l : List α} {φ : α → ℝ} (h : ∀ a ∈ l, φ a ∈ Icc (0 : ℝ) 1) :
    (l.map φ).prod ∈ Icc (0 : ℝ) 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mem_mul (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Finite products of close families are close. -/
theorem Small.prod {α : Type*} (l : List α) {φ ψ : α → ι → Ω → ℝ}
    (h : ∀ a ∈ l, Small μ F (φ a) (ψ a)) (h1 : ∀ a ∈ l, ∀ i f, φ a i f ∈ Icc (0 : ℝ) 1)
    (h2 : ∀ a ∈ l, ∀ i f, ψ a i f ∈ Icc (0 : ℝ) 1) :
    Small μ F (fun i f => (l.map fun a => φ a i f).prod) fun i f => (l.map fun a => ψ a i f).prod := by
  induction l with
  | nil =>
    intro η hη
    refine Eventually.of_forall fun i => ⟨univ, MeasurableSet.univ, by simpa using hη.le, fun f _ => ?_⟩
    simpa using hη.le
  | cons a l ih =>
    have := (h a List.mem_cons_self).mul (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) fun b hb => h2 b (List.mem_cons_of_mem _ hb))
      (h2 a List.mem_cons_self) fun i f => mem_prod fun b hb => h1 b (List.mem_cons_of_mem _ hb) i f
    simpa only [List.map_cons, List.prod_cons] using this

/-- Powers of close families are close. -/
theorem Small.rpow (h : Small μ F G H) {θ : ℝ} (hθ : 0 ≤ θ) (h1 : ∀ i f, G i f ∈ Icc (0 : ℝ) 1)
    (h2 : ∀ i f, H i f ∈ Icc (0 : ℝ) 1) :
    Small μ F (fun i f => G i f ^ θ) fun i f => H i f ^ θ := fun η hη => by
  have hc : UniformContinuousOn (fun x : ℝ => x ^ θ) (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (Real.continuous_rpow_const hθ).continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hc η hη
  filter_upwards [h (min (δ / 2) η) (by positivity)] with i ⟨E, e1, e2, e3⟩
  refine ⟨E, e1, e2.trans (min_le_right _ _), fun f hf => ?_⟩
  have := hd (G i f) (h1 i f) (H i f) (h2 i f) (by
    rw [Real.dist_eq]; exact (e3 f hf).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  rw [Real.dist_eq] at this
  exact this.le

/-- The means of close families have the same limit. -/
theorem Small.tendsto (h : Small μ F G H) (h1 : ∀ i f, G i f ∈ Icc (0 : ℝ) 1)
    (h2 : ∀ i f, H i f ∈ Icc (0 : ℝ) 1) (m1 : ∀ i, AEStronglyMeasurable (G i) μ)
    (m2 : ∀ i, AEStronglyMeasurable (H i) μ) :
    Tendsto (fun i => ∫ f, G i f ∂μ - ∫ f, H i f ∂μ) F (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [h (η / 4) (by linarith)] with i hi
  rw [Real.dist_eq, sub_zero]
  have := hi.int (h1 i) (h2 i) (m1 i) (m2 i)
  linarith

end IGBlueprint.Lib.ExtYuOne

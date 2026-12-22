import Mathlib

/-!
# Node 13.3: exchange of the two outer coordinates

`Sg`: the law of a point, a pair of shields drawn from it, and a new point drawn from both. `Sym`: a measure does not
change when the two points are exchanged. `Sym.density`, `Sym.unique`: symmetric densities.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace IGBlueprint.Lib.N13_3Fin

variable {X S : Type} [MeasurableSpace X] [MeasurableSpace S]

/-- A point, shields drawn from it, and a new point drawn from both. -/
def Sg (ks : Kernel X S) (kg : Kernel (X × S) X) (μ : Measure X) : Measure ((X × S) × X) := (μ ⊗ₘ ks) ⊗ₘ kg

/-- The exchange of the two points. -/
def sw (z : (X × S) × X) : (X × S) × X := ((z.2, z.1.2), z.1.1)

omit [MeasurableSpace X] [MeasurableSpace S] in
theorem sw_sw (z : (X × S) × X) : sw (sw z) = z := rfl

theorem measurable_sw : Measurable (sw : (X × S) × X → (X × S) × X) :=
  (measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_fst)

/-- The measure does not change under the exchange. -/
def Sym (m : Measure ((X × S) × X)) : Prop :=
  ∀ Λ : (X × S) × X → ℝ≥0∞, Measurable Λ → ∫⁻ z, Λ z ∂m = ∫⁻ z, Λ (sw z) ∂m

theorem wd_lint {Y : Type} [MeasurableSpace Y] {m : Measure Y} {r Λ : Y → ℝ≥0∞} (hr : Measurable r)
    (hΛ : Measurable Λ) : ∫⁻ z, Λ z ∂m.withDensity r = ∫⁻ z, r z * Λ z ∂m :=
  lintegral_withDensity_eq_lintegral_mul _ hr hΛ

section Sigma

variable {ks : Kernel X S} {kg : Kernel (X × S) X} [IsMarkovKernel ks] [IsMarkovKernel kg]

theorem Sg_lint (μ : Measure X) [SFinite μ] {Λ : (X × S) × X → ℝ≥0∞} (hΛ : Measurable Λ) :
    ∫⁻ z, Λ z ∂Sg ks kg μ = ∫⁻ x, ∫⁻ s, ∫⁻ y, Λ ((x, s), y) ∂kg (x, s) ∂ks x ∂μ := by
  unfold Sg
  rw [Measure.lintegral_compProd hΛ, Measure.lintegral_compProd hΛ.lintegral_kernel_prod_right']

/-- The inner integral is measurable. -/
theorem measurable_inner {Λ : (X × S) × X → ℝ≥0∞} (hΛ : Measurable Λ) :
    Measurable fun x => ∫⁻ s, ∫⁻ y, Λ ((x, s), y) ∂kg (x, s) ∂ks x :=
  (hΛ.lintegral_kernel_prod_right' (κ := kg)).lintegral_kernel_prod_right' (κ := ks)

instance (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (Sg ks kg μ) := by
  unfold Sg; infer_instance

instance (μ : Measure X) [SFinite μ] : SFinite (Sg ks kg μ) := by
  unfold Sg; infer_instance

theorem Sg_wd (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f) :
    Sg ks kg (μ.withDensity f) = (Sg ks kg μ).withDensity fun z => f z.1.1 := by
  refine Measure.ext_of_lintegral _ fun Λ hΛ => ?_
  have h1 : Measurable fun z : (X × S) × X => f z.1.1 := hf.comp (measurable_fst.comp measurable_fst)
  rw [wd_lint h1 hΛ, Sg_lint _ hΛ, Sg_lint _ (Λ := fun z => f z.1.1 * Λ z) (h1.mul hΛ), wd_lint hf (measurable_inner hΛ)]
  refine lintegral_congr fun x => ?_
  have h2 : Measurable fun s => ∫⁻ y, Λ ((x, s), y) ∂kg (x, s) :=
    (hΛ.lintegral_kernel_prod_right' (κ := kg)).comp measurable_prodMk_left
  rw [← lintegral_const_mul _ h2]
  refine lintegral_congr fun s => ?_
  exact (lintegral_const_mul _ (hΛ.comp measurable_prodMk_left)).symm

theorem Sg_bind (μ : Measure X) [SFinite μ] (kb : Kernel X X) [IsMarkovKernel kb] {Λ : (X × S) × X → ℝ≥0∞}
    (hΛ : Measurable Λ) : ∫⁻ z, Λ z ∂Sg ks kg (μ.bind kb) = ∫⁻ x, ∫⁻ z, Λ z ∂Sg ks kg (kb x) ∂μ := by
  rw [Sg_lint _ hΛ, Measure.lintegral_bind kb.aemeasurable (measurable_inner hΛ).aemeasurable]
  exact lintegral_congr fun x => (Sg_lint _ hΛ).symm

theorem measurable_Sg (kb : Kernel X X) [IsMarkovKernel kb] {Λ : (X × S) × X → ℝ≥0∞} (hΛ : Measurable Λ) :
    Measurable fun x => ∫⁻ z, Λ z ∂Sg ks kg (kb x) := by
  simp only [fun x => Sg_lint (ks := ks) (kg := kg) (kb x) hΛ]
  exact (measurable_inner hΛ).lintegral_kernel

/-- A measurable property holds almost everywhere if it does in every coordinate. -/
theorem Sg_ae (μ : Measure X) [SFinite μ] {p : (X × S) × X → Prop} (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂Sg ks kg μ, p z) ↔ ∀ᵐ x ∂μ, ∀ᵐ s ∂ks x, ∀ᵐ y ∂kg (x, s), p ((x, s), y) := by
  unfold Sg
  rw [Measure.ae_compProd_iff hp, Measure.ae_compProd_iff]
  have h : Measurable fun w : X × S => kg w {y | ¬ p (w, y)} :=
    Kernel.measurable_kernel_prodMk_left (κ := kg) hp.compl
  exact h (measurableSet_singleton 0)

theorem Sg_ae_bind (μ : Measure X) [SFinite μ] (kb : Kernel X X) [IsMarkovKernel kb] {p : (X × S) × X → Prop}
    (hp : MeasurableSet {z | p z}) (h : ∀ᵐ z ∂Sg ks kg (μ.bind kb), p z) : ∀ᵐ x ∂μ, ∀ᵐ z ∂Sg ks kg (kb x), p z := by
  have h1 : ∫⁻ z, {z | ¬ p z}.indicator 1 z ∂Sg ks kg (μ.bind kb) = 0 := by
    exact (lintegral_indicator_one hp.compl).trans (ae_iff.1 h)
  have hm : Measurable ({z | ¬ p z}.indicator (1 : (X × S) × X → ℝ≥0∞)) := measurable_one.indicator hp.compl
  rw [Sg_bind _ _ hm, lintegral_eq_zero_iff (measurable_Sg kb hm)] at h1
  filter_upwards [h1] with x hx
  exact ae_iff.2 ((lintegral_indicator_one hp.compl).symm.trans hx)

end Sigma

section Sym

variable {m : Measure ((X × S) × X)}

theorem Sym.density (h : Sym m) {r : (X × S) × X → ℝ≥0∞} (hr : Measurable r) (hs : ∀ᵐ z ∂m, r (sw z) = r z) :
    Sym (m.withDensity r) := fun Λ hΛ => by
  have h1 : Measurable fun z => Λ (sw z) := hΛ.comp measurable_sw
  rw [wd_lint hr hΛ, wd_lint hr h1, h (fun z => r z * Λ z) (hr.mul hΛ)]
  refine lintegral_congr_ae (hs.mono fun z hz => ?_)
  show r (sw z) * Λ (sw z) = r z * Λ (sw z)
  rw [hz]

/-- **A symmetric measure has symmetric densities only.** -/
theorem Sym.unique [SigmaFinite m] (h : Sym m) {r : (X × S) × X → ℝ≥0∞} (hr : Measurable r)
    (h' : Sym (m.withDensity r)) : ∀ᵐ z ∂m, r z = r (sw z) := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hr (hr.comp measurable_sw) fun D hD _ => ?_
  have hi : Measurable (D.indicator (1 : (X × S) × X → ℝ≥0∞)) := measurable_one.indicator hD
  have h1 := h' _ hi
  have hi' : Measurable fun z => D.indicator (1 : (X × S) × X → ℝ≥0∞) (sw z) := hi.comp measurable_sw
  rw [wd_lint hr hi, wd_lint hr hi', h (fun z => r z * D.indicator 1 (sw z)) (hr.mul hi')] at h1
  rw [← lintegral_indicator hD, ← lintegral_indicator hD]
  refine Eq.trans (lintegral_congr fun z => ?_) (h1.trans (lintegral_congr fun z => ?_))
  · by_cases hz : z ∈ D <;> simp [hz]
  · by_cases hz : z ∈ D <;> simp [hz, sw_sw]

theorem Sym.ae (h : Sym m) {p : (X × S) × X → Prop} (hp : MeasurableSet {z | p z}) (ha : ∀ᵐ z ∂m, p z) :
    ∀ᵐ z ∂m, p (sw z) := by
  have h1 := h _ (measurable_one.indicator hp.compl)
  rw [lintegral_indicator_one hp.compl, show m {z | p z}ᶜ = 0 from ha] at h1
  have h2 := (lintegral_eq_zero_iff ((measurable_one.indicator hp.compl).comp measurable_sw)).1 h1.symm
  filter_upwards [h2] with z hz
  by_contra hn
  have h3 : ({z | p z}ᶜ.indicator (1 : (X × S) × X → ℝ≥0∞)) (sw z) = 0 := hz
  rw [indicator_of_mem (show sw z ∈ {z | p z}ᶜ from hn)] at h3
  exact one_ne_zero h3

end Sym

/-- Two functions with the same integral over the two sets where they are ordered are equal. -/
theorem ae_eq_of_order {μ : Measure X} {F G : X → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (h1 : ∫⁻ x in {x | F x < G x}, F x ∂μ = ∫⁻ x in {x | F x < G x}, G x ∂μ)
    (h2 : ∫⁻ x in {x | G x < F x}, F x ∂μ = ∫⁻ x in {x | G x < F x}, G x ∂μ)
    (f1 : ∫⁻ x in {x | F x < G x}, F x ∂μ ≠ ⊤) (f2 : ∫⁻ x in {x | G x < F x}, G x ∂μ ≠ ⊤) :
    ∀ᵐ x ∂μ, F x = G x := by
  have key : ∀ {F G : X → ℝ≥0∞}, Measurable F → Measurable G →
      ∫⁻ x in {x | F x < G x}, F x ∂μ = ∫⁻ x in {x | F x < G x}, G x ∂μ →
      ∫⁻ x in {x | F x < G x}, F x ∂μ ≠ ⊤ → ∀ᵐ x ∂μ, ¬ F x < G x := fun {F G} hF hG h f => by
    have hD : MeasurableSet {x | F x < G x} := measurableSet_lt hF hG
    have h3 := ae_eq_of_ae_le_of_lintegral_le (μ := μ.restrict {x | F x < G x}) (f := F) (g := G)
      ((ae_restrict_mem hD).mono fun x hx => le_of_lt hx) f hG.aemeasurable h.ge
    have h4 := (ae_restrict_iff' hD).1 h3
    filter_upwards [h4] with x hx hlt
    exact hlt.ne (hx hlt)
  filter_upwards [key hF hG h1 f1, key hG hF h2.symm f2] with x a1 a2
  exact le_antisymm (not_lt.1 a2) (not_lt.1 a1)

end IGBlueprint.Lib.N13_3Fin

import IGBlueprint.Lib.N11_4Rdd2Pack
import IGBlueprint.Lib.N11_4Rdd2Can

/-!
# Node 11.4, the walk side: a law in four pieces

`(q, o)` is drawn with the density `G₁` from `β ⊗ E₁`, then `m` with the density `G₂` from `R q`, then `t` with the density `G₃` from
`E₃ (q, m)`. The record is `gl (q, m)`, the rest is `en (o, t)`.

* `four_law`: on the event `(q, m) ∈ Ch` the law of both is `B ⊗ L`, where `B` is the law of the record under the references.
  Nothing is asked of the masses of `E₁` and `E₃`; `gl` has to be one-to-one on `Ch`.
* `four_ae`: what holds almost surely for the true pieces holds almost surely for the references.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N11_4Sde

variable {Q O M C Y W : Type} [MeasurableSpace Q] [MeasurableSpace O] [MeasurableSpace M] [MeasurableSpace C]
  [MeasurableSpace Y] [MeasurableSpace W]

/-- The true pieces `fr`, `md`, `ar` and their references. -/
structure Four (β : Measure Q) (E₁ : Kernel Q O) (R : Kernel Q M) (E₃ : Kernel (Q × M) C) (G₁ : Q × O → ℝ≥0∞)
    (G₂ : (Q × O) × M → ℝ≥0∞) (G₃ : ((Q × O) × M) × C → ℝ≥0∞) (fr : Measure (Q × O)) (md : Kernel (Q × O) M)
    (ar : Kernel ((Q × O) × M) C) : Prop where
  m₁ : Measurable G₁
  m₂ : Measurable G₂
  m₃ : Measurable G₃
  p₁ : ∀ x, G₁ x ≠ 0
  p₂ : ∀ x, G₂ x ≠ 0
  front : fr = (β ⊗ₘ E₁).withDensity G₁
  mid : ∀ u, md u = (R u.1).withDensity fun m => G₂ (u, m)
  arr : ∀ z, ar z = (E₃ (z.1.1, z.2)).withDensity fun c => G₃ (z, c)

variable {β : Measure Q} {E₁ : Kernel Q O} {R : Kernel Q M} {E₃ : Kernel (Q × M) C} {G₁ : Q × O → ℝ≥0∞}
  {G₂ : (Q × O) × M → ℝ≥0∞} {G₃ : ((Q × O) × M) × C → ℝ≥0∞} {fr : Measure (Q × O)} {md : Kernel (Q × O) M}
  {ar : Kernel ((Q × O) × M) C}

/-- What holds almost surely for the true pieces holds almost surely for the references. -/
theorem Four.four_ae [SFinite β] [IsSFiniteKernel E₁] [IsSFiniteKernel R] [SFinite fr] [IsSFiniteKernel md]
    (h : Four β E₁ R E₃ G₁ G₂ G₃ fr md ar) {T : Set ((Q × O) × M)} (hT : MeasurableSet T)
    (ha : ∀ᵐ z ∂fr ⊗ₘ md, z ∈ T) : ∀ᵐ q ∂β, ∀ᵐ m ∂R q, ∀ᵐ o ∂E₁ q, ((q, o), m) ∈ T := by
  have h0 := Measure.ae_ae_of_ae_compProd ha
  rw [h.front, ae_withDensity_iff h.m₁] at h0
  have h1 : ∀ᵐ x ∂β ⊗ₘ E₁, ∀ᵐ m ∂R x.1, (x, m) ∈ T := by
    filter_upwards [h0] with x hx
    have h2 := hx (h.p₁ x)
    rw [h.mid, ae_withDensity_iff (show Measurable fun m => G₂ (x, m) from h.m₂.comp measurable_prodMk_left)] at h2
    filter_upwards [h2] with m hm using hm (h.p₂ _)
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with q hq
  have hm : MeasurableSet {t : O × M | ((q, t.1), t.2) ∈ T} := hT.preimage (by fun_prop)
  exact (Measure.ae_ae_comm hm).1 hq

/-- **The record and the rest of a law in four pieces.** -/
theorem Four.four_law [SFinite β] [IsSFiniteKernel E₁] [IsSFiniteKernel R] [IsSFiniteKernel E₃] [SFinite fr]
    [IsSFiniteKernel md] [IsSFiniteKernel ar]
    (h : Four β E₁ R E₃ G₁ G₂ G₃ fr md ar) {gl : Q × M → Y} (hgl : Measurable gl) {ps : Y → Q × M}
    {en : O × C → W} (hen : Measurable en) {Ch : Set (Q × M)} (hCh : MeasurableSet Ch)
    (hr : ∀ t ∈ Ch, ps (gl t) = t) (L : Kernel Y W) [IsSFiniteKernel L]
    (hL : ∀ y, ∀ f : W → ℝ≥0∞, Measurable f → ∫⁻ e, f e ∂L y =
      ∫⁻ o, ∫⁻ c, G₁ ((ps y).1, o) * G₂ (((ps y).1, o), (ps y).2) * G₃ ((((ps y).1, o), (ps y).2), c) *
        f (en (o, c)) ∂E₃ (ps y) ∂E₁ (ps y).1) :
    (((fr ⊗ₘ md) ⊗ₘ ar).restrict {z | (z.1.1.1, z.1.2) ∈ Ch}).map
        (fun z => (gl (z.1.1.1, z.1.2), en (z.1.1.2, z.2))) =
      (((β ⊗ₘ R).restrict Ch).map gl) ⊗ₘ L := by
  have m₁ := h.m₁
  have m₂ := h.m₂
  have m₃ := h.m₃
  have hS : MeasurableSet {z : ((Q × O) × M) × C | (z.1.1.1, z.1.2) ∈ Ch} := hCh.preimage (by fun_prop)
  have mI : Measurable (Ch.indicator (1 : Q × M → ℝ≥0∞)) := measurable_one.indicator hCh
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have mt : Measurable fun z : ((Q × O) × M) × C => (gl (z.1.1.1, z.1.2), en (z.1.1.2, z.2)) := by fun_prop
  -- the integrand of the last piece
  have mF : Measurable fun z : ((Q × O) × M) × C =>
      Ch.indicator (1 : Q × M → ℝ≥0∞) (z.1.1.1, z.1.2) * f (gl (z.1.1.1, z.1.2), en (z.1.1.2, z.2)) := by fun_prop
  set Ψ : (Q × O) × M → ℝ≥0∞ := fun w => ∫⁻ c, G₃ (w, c) * f (gl (w.1.1, w.2), en (w.1.2, c)) ∂E₃ (w.1.1, w.2) with hΨ
  have mΨ : Measurable Ψ :=
    Measurable.lintegral_kernel_prod_right' (κ := E₃.comap (fun w : (Q × O) × M => (w.1.1, w.2)) (by fun_prop))
      (f := fun z : ((Q × O) × M) × C => G₃ z * f (gl (z.1.1.1, z.1.2), en (z.1.1.2, z.2))) (by fun_prop)
  set Φ : Q × O → ℝ≥0∞ := fun u => ∫⁻ m, G₂ (u, m) * (Ch.indicator 1 (u.1, m) * Ψ (u, m)) ∂R u.1 with hΦ
  have mΦ : Measurable Φ :=
    Measurable.lintegral_kernel_prod_right' (κ := R.comap (fun u : Q × O => u.1) (by fun_prop))
      (f := fun w : (Q × O) × M => G₂ w * (Ch.indicator (1 : Q × M → ℝ≥0∞) (w.1.1, w.2) * Ψ w)) (by fun_prop)
  have lhs : ∫⁻ z, f z ∂(((fr ⊗ₘ md) ⊗ₘ ar).restrict {z | (z.1.1.1, z.1.2) ∈ Ch}).map
      (fun z => (gl (z.1.1.1, z.1.2), en (z.1.1.2, z.2))) = ∫⁻ x, G₁ x * Φ x ∂β ⊗ₘ E₁ := by
    rw [lintegral_map hf mt, ← lintegral_indicator hS]
    have e1 : ∀ z : ((Q × O) × M) × C, {z : ((Q × O) × M) × C | (z.1.1.1, z.1.2) ∈ Ch}.indicator
        (fun z => f (gl (z.1.1.1, z.1.2), en (z.1.1.2, z.2))) z =
        Ch.indicator (1 : Q × M → ℝ≥0∞) (z.1.1.1, z.1.2) * f (gl (z.1.1.1, z.1.2), en (z.1.1.2, z.2)) := fun z => by
      by_cases hz : (z.1.1.1, z.1.2) ∈ Ch
      · rw [indicator_of_mem (show z ∈ {z : ((Q × O) × M) × C | (z.1.1.1, z.1.2) ∈ Ch} from hz), indicator_of_mem hz,
          Pi.one_apply, one_mul]
      · rw [indicator_of_notMem (show z ∉ {z : ((Q × O) × M) × C | (z.1.1.1, z.1.2) ∈ Ch} from hz),
          indicator_of_notMem hz, zero_mul]
    simp only [e1]
    rw [Measure.lintegral_compProd mF]
    have e2 : ∀ w : (Q × O) × M, ∫⁻ c, Ch.indicator (1 : Q × M → ℝ≥0∞) (w.1.1, w.2) *
        f (gl (w.1.1, w.2), en (w.1.2, c)) ∂ar w = Ch.indicator 1 (w.1.1, w.2) * Ψ w := fun w => by
      rw [lintegral_const_mul _ (by fun_prop), h.arr, lintegral_withDensity_eq_lintegral_mul _
        (show Measurable fun c => G₃ (w, c) from m₃.comp measurable_prodMk_left) (by fun_prop)]
      rfl
    simp only [e2]
    rw [Measure.lintegral_compProd (by fun_prop)]
    have e3 : ∀ u : Q × O, ∫⁻ m, Ch.indicator (1 : Q × M → ℝ≥0∞) (u.1, m) * Ψ (u, m) ∂md u = Φ u := fun u => by
      rw [h.mid, lintegral_withDensity_eq_lintegral_mul _
        (show Measurable fun m => G₂ (u, m) from m₂.comp measurable_prodMk_left) (by fun_prop)]
      rfl
    simp only [e3]
    rw [h.front, lintegral_withDensity_eq_lintegral_mul _ m₁ mΦ]
    rfl
  rw [lhs, Measure.lintegral_compProd hf, lintegral_map (Measurable.lintegral_kernel_prod_right' hf) hgl,
    ← lintegral_indicator hCh, Measure.lintegral_compProd (Measurable.indicator
      (show Measurable fun a : Q × M => ∫⁻ e, f (gl a, e) ∂L (gl a) from
        (Measurable.lintegral_kernel_prod_right' (κ := L) hf).comp hgl) hCh),
    Measure.lintegral_compProd (show Measurable fun x => G₁ x * Φ x from m₁.mul mΦ)]
  refine lintegral_congr fun q => ?_
  have e1 : ∫⁻ o, G₁ (q, o) * Φ (q, o) ∂E₁ q = ∫⁻ o, ∫⁻ m, G₁ (q, o) * (G₂ ((q, o), m) *
      (Ch.indicator 1 (q, m) * Ψ ((q, o), m))) ∂R q ∂E₁ q :=
    lintegral_congr fun o => (lintegral_const_mul _ (by fun_prop)).symm
  rw [e1, lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun m => ?_
  by_cases hc : (q, m) ∈ Ch
  · have r1 : Ch.indicator (fun a => ∫⁻ e, f (gl a, e) ∂L (gl a)) (q, m) = ∫⁻ e, f (gl (q, m), e) ∂L (gl (q, m)) :=
      indicator_of_mem hc _
    rw [r1, hL _ (fun e => f (gl (q, m), e)) (hf.comp measurable_prodMk_left), hr _ hc]
    refine lintegral_congr fun o => ?_
    rw [indicator_of_mem hc, Pi.one_apply, one_mul, ← mul_assoc]
    show _ * ∫⁻ c, G₃ (((q, o), m), c) * f (gl (q, m), en (o, c)) ∂E₃ (q, m) = _
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr fun c => by ring
  · simp [indicator_of_notMem hc]

end IGBlueprint.Lib.N11_4Sde

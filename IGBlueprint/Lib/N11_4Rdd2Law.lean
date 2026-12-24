import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Node 11.4: a law in three pieces, disintegrated over what is recorded

A path `u` is drawn with density `G₁` from `β ⊗ E₁` (`u = fO (q, o)`: a crossing `q` and what is outside), then an arc `m`
with density `G₂` from `R q`, then an end `c` with density `G₃` from `E₂ (q, m)`. The record is `gl (q, m)`, the rest is
`en (u, c)`. `law_glue`: the law of both is `B ⊗ L`, with `B` the law of the record under the references, and `L` the
references of `(o, c)` with the product of the three densities. `transfer`: what holds almost surely for the true pieces
holds almost surely for the references. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N11_4Rdd2

variable {Q O P M C Y W : Type} [MeasurableSpace Q] [MeasurableSpace O] [MeasurableSpace P] [MeasurableSpace M]
  [MeasurableSpace C] [MeasurableSpace Y] [MeasurableSpace W]

/-- The three pieces and their references. -/
structure Three (β : Measure Q) (E₁ : Kernel Q O) (R : Kernel Q M) (E₂ : Kernel (Q × M) C) (G₁ : Q × O → ℝ≥0∞)
    (G₂ : P × M → ℝ≥0∞) (G₃ : (P × M) × C → ℝ≥0∞) (fO : Q × O → P) (cr : P → Q)
    (fr : Measure P) (md : Kernel P M) (ar : Kernel (P × M) C) : Prop where
  m₁ : Measurable G₁
  m₂ : Measurable G₂
  m₃ : Measurable G₃
  mO : Measurable fO
  mcr : Measurable cr
  p₁ : ∀ x, G₁ x ≠ 0
  p₂ : ∀ x, G₂ x ≠ 0
  back : ∀ᵐ x ∂β ⊗ₘ E₁, cr (fO x) = x.1
  low : ∀ᵐ q ∂β, E₁ q ≠ 0
  front : fr = ((β ⊗ₘ E₁).withDensity G₁).map fO
  mid : ∀ᵐ u ∂fr, md u = (R (cr u)).withDensity fun m => G₂ (u, m)
  arr : ∀ᵐ u ∂fr, ∀ᵐ m ∂md u, ar (u, m) = (E₂ (cr u, m)).withDensity fun c => G₃ ((u, m), c)

variable {β : Measure Q} {E₁ : Kernel Q O} {R : Kernel Q M} {E₂ : Kernel (Q × M) C} {G₁ : Q × O → ℝ≥0∞}
  {G₂ : P × M → ℝ≥0∞} {G₃ : (P × M) × C → ℝ≥0∞} {fO : Q × O → P} {cr : P → Q}
  {fr : Measure P} {md : Kernel P M} {ar : Kernel (P × M) C}

theorem Three.path (h : Three β E₁ R E₂ G₁ G₂ G₃ fO cr fr md ar) {p : P → Prop} (hp : ∀ᵐ u ∂fr, p u) :
    ∀ᵐ x ∂β ⊗ₘ E₁, p (fO x) := by
  rw [h.front] at hp
  have h1 := ae_of_ae_map h.mO.aemeasurable hp
  rw [ae_withDensity_iff h.m₁] at h1
  filter_upwards [h1] with x hx using hx (h.p₁ x)

/-- What holds almost surely for the true pieces holds almost surely for the references. -/
theorem Three.transfer [SFinite β] [IsSFiniteKernel E₁] [IsSFiniteKernel R]
    (h : Three β E₁ R E₂ G₁ G₂ G₃ fO cr fr md ar) {T : Set (P × M)} (hT : MeasurableSet T)
    (ha : ∀ᵐ u ∂fr, ∀ᵐ m ∂md u, (u, m) ∈ T) :
    ∀ᵐ q ∂β, ∀ᵐ m ∂R q, ∀ᵐ o ∂E₁ q, (fO (q, o), m) ∈ T := by
  have h1 : ∀ᵐ x ∂β ⊗ₘ E₁, ∀ᵐ m ∂R x.1, (fO x, m) ∈ T := by
    filter_upwards [h.path ha, h.path h.mid, h.back] with x h1 h2 h3
    rw [h2, ae_withDensity_iff (show Measurable fun m => G₂ (fO x, m) from h.m₂.comp measurable_prodMk_left), h3] at h1
    filter_upwards [h1] with m hm using hm (h.p₂ _)
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with q hq
  have hm : MeasurableSet {t : O × M | (fO (q, t.1), t.2) ∈ T} :=
    hT.preimage ((h.mO.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  exact (Measure.ae_ae_comm hm).1 hq

/-- The same for what sees the crossing and the arc only. -/
theorem Three.transfer' [SFinite β] [IsSFiniteKernel E₁] [IsSFiniteKernel R]
    (h : Three β E₁ R E₂ G₁ G₂ G₃ fO cr fr md ar) {T : Set (Q × M)} (hT : MeasurableSet T)
    (ha : ∀ᵐ u ∂fr, ∀ᵐ m ∂md u, (cr u, m) ∈ T) : ∀ᵐ q ∂β, ∀ᵐ m ∂R q, (q, m) ∈ T := by
  have h1 := h.transfer (T := (fun t : P × M => (cr t.1, t.2)) ⁻¹' T)
    (hT.preimage ((h.mcr.comp measurable_fst).prodMk measurable_snd)) ha
  filter_upwards [h1, h.low, Measure.ae_ae_of_ae_compProd h.back] with q h1 h2 h3
  have : (ae (E₁ q)).NeBot := ae_neBot.2 h2
  filter_upwards [h1] with m hm
  obtain ⟨o, h4, h5⟩ := (hm.and h3).exists
  have h4' : (cr (fO (q, o)), m) ∈ T := h4
  rwa [h5] at h4'

/-- **The record and the rest of a law in three pieces.** -/
theorem Three.law_glue [SFinite β] [IsSFiniteKernel E₁] [IsSFiniteKernel R] [IsSFiniteKernel E₂] [SFinite fr]
    [IsSFiniteKernel md] [IsSFiniteKernel ar]
    (h : Three β E₁ R E₂ G₁ G₂ G₃ fO cr fr md ar) {gl : Q × M → Y} (hgl : Measurable gl) {ps : Y → Q × M}
    (hps : Measurable ps) {en : P × C → W} (hen : Measurable en) {Ch : Set (Q × M)} (hCh : MeasurableSet Ch)
    (hr : ∀ᵐ u ∂fr, ∀ᵐ m ∂md u, ps (gl (cr u, m)) = (cr u, m))
    (hD : MeasurableSet {t : Q × M | ps (gl t) = t})
    (L : Kernel Y W) [IsSFiniteKernel L]
    (hL : ∀ y, ∀ f : W → ℝ≥0∞, Measurable f → ∫⁻ e, f e ∂L y =
      ∫⁻ o, ∫⁻ c, G₁ ((ps y).1, o) * G₂ (fO ((ps y).1, o), (ps y).2) * G₃ ((fO ((ps y).1, o), (ps y).2), c) *
        f (en (fO ((ps y).1, o), c)) ∂E₂ (ps y) ∂E₁ (ps y).1) :
    (((fr ⊗ₘ md).restrict {t | (cr t.1, t.2) ∈ Ch}) ⊗ₘ ar).map (fun t => (gl (cr t.1.1, t.1.2), en (t.1.1, t.2))) =
      (((β ⊗ₘ R).restrict Ch).map gl) ⊗ₘ L := by
  have m₁ := h.m₁
  have m₂ := h.m₂
  have m₃ := h.m₃
  have mO := h.mO
  have mcr := h.mcr
  have mC : Measurable fun t : P × M => (cr t.1, t.2) := by fun_prop
  have hCh' : MeasurableSet {t : P × M | (cr t.1, t.2) ∈ Ch} := hCh.preimage mC
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  -- the part after the path
  set Ψ : P × M → ℝ≥0∞ := fun t => ∫⁻ c, G₃ (t, c) * f (gl (cr t.1, t.2), en (t.1, c)) ∂E₂ (cr t.1, t.2) with hΨ
  have mΨ : Measurable Ψ := by
    have : Measurable fun z : (P × M) × C => G₃ z * f (gl (cr z.1.1, z.1.2), en (z.1.1, z.2)) := by fun_prop
    exact Measurable.lintegral_kernel_prod_right' (κ := E₂.comap _ mC) this
  set Φ : P → ℝ≥0∞ := fun u => ∫⁻ m, Ch.indicator 1 (cr u, m) * (G₂ (u, m) * Ψ (u, m)) ∂R (cr u) with hΦ
  have mI : Measurable (Ch.indicator (1 : Q × M → ℝ≥0∞)) := measurable_one.indicator hCh
  have mΦ : Measurable Φ := by
    have : Measurable fun z : P × M => Ch.indicator (1 : Q × M → ℝ≥0∞) (cr z.1, z.2) * (G₂ z * Ψ z) := by fun_prop
    exact Measurable.lintegral_kernel_prod_right' (κ := R.comap _ mcr) this
  have mt : Measurable fun t : (P × M) × C => (gl (cr t.1.1, t.1.2), en (t.1.1, t.2)) := by fun_prop
  have lhs : ∫⁻ z, f z ∂(((fr ⊗ₘ md).restrict {t | (cr t.1, t.2) ∈ Ch}) ⊗ₘ ar).map
      (fun t => (gl (cr t.1.1, t.1.2), en (t.1.1, t.2))) = ∫⁻ u, Φ u ∂fr := by
    rw [lintegral_map hf mt, Measure.lintegral_compProd
      (f := fun t : (P × M) × C => f (gl (cr t.1.1, t.1.2), en (t.1.1, t.2))) (hf.comp mt), ← lintegral_indicator hCh',
      Measure.lintegral_compProd (Measurable.indicator (show Measurable fun a : P × M =>
        ∫⁻ c, f (gl (cr a.1, a.2), en (a.1, c)) ∂ar a from
        Measurable.lintegral_kernel_prod_right' (κ := ar) (hf.comp mt)) hCh')]
    refine lintegral_congr_ae ?_
    filter_upwards [h.mid, h.arr] with u h1 h2
    have e : ∫⁻ m, {t : P × M | (cr t.1, t.2) ∈ Ch}.indicator
        (fun a => ∫⁻ c, f (gl (cr a.1, a.2), en (a.1, c)) ∂ar a) (u, m) ∂md u =
        ∫⁻ m, Ch.indicator 1 (cr u, m) * Ψ (u, m) ∂md u := by
      refine lintegral_congr_ae ?_
      filter_upwards [h2] with m hm
      by_cases hc : (cr u, m) ∈ Ch
      · rw [indicator_of_mem (show (u, m) ∈ {t : P × M | (cr t.1, t.2) ∈ Ch} from hc), indicator_of_mem hc,
          Pi.one_apply, one_mul]
        show ∫⁻ c, f (gl (cr u, m), en (u, c)) ∂ar (u, m) = _
        rw [hm, lintegral_withDensity_eq_lintegral_mul _
          (show Measurable fun c => G₃ ((u, m), c) from m₃.comp measurable_prodMk_left) (by fun_prop)]
        rfl
      · rw [indicator_of_notMem (show (u, m) ∉ {t : P × M | (cr t.1, t.2) ∈ Ch} from hc), indicator_of_notMem hc,
          zero_mul]
    refine e.trans ?_
    rw [h1, lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun m => G₂ (u, m) from m₂.comp measurable_prodMk_left) (by fun_prop)]
    refine lintegral_congr fun m => ?_
    simp only [Pi.mul_apply]
    ring
  have mg : Measurable fun x : Q × O => G₁ x * Φ (fO x) := by fun_prop
  rw [lhs, h.front, lintegral_map mΦ mO, lintegral_withDensity_eq_lintegral_mul _ m₁
    (show Measurable fun x => Φ (fO x) from mΦ.comp mO)]
  have inner : Measurable fun z : Y × W => f z := hf
  rw [Measure.lintegral_compProd hf, lintegral_map (Measurable.lintegral_kernel_prod_right' hf) hgl,
    ← lintegral_indicator hCh, Measure.lintegral_compProd (Measurable.indicator
      (show Measurable fun a : Q × M => ∫⁻ e, f (gl a, e) ∂L (gl a) from
        (Measurable.lintegral_kernel_prod_right' (κ := L) hf).comp hgl) hCh)]
  show ∫⁻ x, G₁ x * Φ (fO x) ∂β ⊗ₘ E₁ = _
  rw [Measure.lintegral_compProd mg]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd h.back, h.transfer' hD hr] with q h3 h4
  have e1 : ∫⁻ o, G₁ (q, o) * Φ (fO (q, o)) ∂E₁ q = ∫⁻ o, ∫⁻ m, Ch.indicator 1 (q, m) *
      (G₁ (q, o) * G₂ (fO (q, o), m) * ∫⁻ c, G₃ ((fO (q, o), m), c) * f (gl (q, m), en (fO (q, o), c)) ∂E₂ (q, m))
        ∂R q ∂E₁ q := by
    refine lintegral_congr_ae ?_
    filter_upwards [h3] with o ho
    have ho' : cr (fO (q, o)) = q := ho
    simp only [hΦ, hΨ, ho']
    rw [← lintegral_const_mul _ (by
      have : Measurable fun m => Ψ (fO (q, o), m) := mΨ.comp measurable_prodMk_left
      simp only [hΨ, ho'] at this
      fun_prop)]
    refine lintegral_congr fun m => ?_
    ring
  rw [e1, lintegral_lintegral_swap]
  · refine lintegral_congr_ae ?_
    filter_upwards [h4] with m hm
    have hm' : ps (gl (q, m)) = (q, m) := hm
    by_cases hc : (q, m) ∈ Ch
    · rw [indicator_of_mem hc, indicator_of_mem hc]
      show _ = ∫⁻ e, f (gl (q, m), e) ∂L (gl (q, m))
      rw [hL _ (fun e => f (gl (q, m), e)) (hf.comp measurable_prodMk_left), hm']
      refine lintegral_congr fun o => ?_
      rw [Pi.one_apply, one_mul, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun c => ?_
      ring
    · rw [indicator_of_notMem hc, indicator_of_notMem hc]
      simp
  · have m4 : Measurable fun t : O × M => ∫⁻ c, G₃ ((fO (q, t.1), t.2), c) * f (gl (q, t.2), en (fO (q, t.1), c))
        ∂E₂ (q, t.2) := by
      have : Measurable fun z : (O × M) × C =>
          G₃ ((fO (q, z.1.1), z.1.2), z.2) * f (gl (q, z.1.2), en (fO (q, z.1.1), z.2)) := by fun_prop
      exact Measurable.lintegral_kernel_prod_right'
        (κ := E₂.comap (fun t : O × M => (q, t.2)) (by fun_prop)) this
    have : Measurable fun t : O × M => Ch.indicator (1 : Q × M → ℝ≥0∞) (q, t.2) *
      (G₁ (q, t.1) * G₂ (fO (q, t.1), t.2) * ∫⁻ c, G₃ ((fO (q, t.1), t.2), c) *
        f (gl (q, t.2), en (fO (q, t.1), c)) ∂E₂ (q, t.2)) := by fun_prop
    exact this.aemeasurable

end IGBlueprint.Lib.N11_4Rdd2

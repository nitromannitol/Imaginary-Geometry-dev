import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity

/-! 11.4, step S7: composing the stages of the word.

At one stage the true kernel `κ` sees a hidden past `s`, while the reference kernel `η` sees only the records `f s`.
`stage_upper` and `stage_lower` add one stage and return statements of the same shape, so they iterate along the word.
`factor_kernel` turns the two comparisons of a stage into a density kernel with bounded mass, the form of `WalkFactor`. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace IGBlueprint.Lib.N11_4

variable {S T A B : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace B]

/-- One more stage, upper bound. -/
theorem stage_upper {μ : Measure S} [SFinite μ] {κ : Kernel S T} [IsSFiniteKernel κ] {ν : Measure A} [SFinite ν]
    {η : Kernel A B} [IsSFiniteKernel η] {f : S → A} (hf : Measurable f) {g : S × T → B} (hg : Measurable g)
    {M M' : ℝ≥0∞} (h1 : μ.map f ≤ M • ν) (h2 : ∀ᵐ s ∂μ, (κ s).map (fun t => g (s, t)) ≤ M' • η (f s)) :
    (μ ⊗ₘ κ).map (fun q => (f q.1, g q)) ≤ (M * M') • (ν ⊗ₘ η) := by
  have hf' : Measurable fun q : S × T => (f q.1, g q) := (hf.comp measurable_fst).prodMk hg
  refine Measure.le_iff.2 fun U hU => ?_
  have hF : Measurable fun a => η a (Prod.mk a ⁻¹' U) := Kernel.measurable_kernel_prodMk_left hU
  rw [Measure.map_apply hf' hU, Measure.compProd_apply (hf' hU), Measure.smul_apply, smul_eq_mul,
    Measure.compProd_apply hU]
  have step : ∀ᵐ s ∂μ, κ s (Prod.mk s ⁻¹' ((fun q : S × T => (f q.1, g q)) ⁻¹' U)) ≤
      M' * η (f s) (Prod.mk (f s) ⁻¹' U) := by
    filter_upwards [h2] with s hs
    have := Measure.le_iff'.1 hs (Prod.mk (f s) ⁻¹' U)
    rw [Measure.map_apply (show Measurable fun t => g (s, t) from hg.comp measurable_prodMk_left)
      (measurable_prodMk_left hU), Measure.smul_apply, smul_eq_mul] at this
    exact this
  calc ∫⁻ s, κ s (Prod.mk s ⁻¹' ((fun q : S × T => (f q.1, g q)) ⁻¹' U)) ∂μ
      ≤ ∫⁻ s, M' * η (f s) (Prod.mk (f s) ⁻¹' U) ∂μ := lintegral_mono_ae step
    _ = M' * ∫⁻ a, η a (Prod.mk a ⁻¹' U) ∂(μ.map f) := by
      rw [lintegral_const_mul M' (show Measurable fun s => η (f s) (Prod.mk (f s) ⁻¹' U) from hF.comp hf),
        lintegral_map hF hf]
    _ ≤ M' * ∫⁻ a, η a (Prod.mk a ⁻¹' U) ∂(M • ν) := mul_le_mul' le_rfl (lintegral_mono' h1 le_rfl)
    _ = M * M' * ∫⁻ a, η a (Prod.mk a ⁻¹' U) ∂ν := by
      rw [lintegral_smul_measure, smul_eq_mul]; ring

/-- One more stage, lower bound on a set `Z` which lies over the set `Z'` of the earlier stages. -/
theorem stage_lower {μ : Measure S} [SFinite μ] {κ : Kernel S T} [IsSFiniteKernel κ] {ν : Measure A} [SFinite ν]
    {η : Kernel A B} [IsSFiniteKernel η] {f : S → A} (hf : Measurable f) {g : S × T → B} (hg : Measurable g)
    {M M' : ℝ≥0∞} {Z' : Set A} (hZ' : MeasurableSet Z') {Z : Set (A × B)} (hZ : MeasurableSet Z)
    (hZZ : ∀ q ∈ Z, q.1 ∈ Z') (h1 : ν.restrict Z' ≤ M • μ.map f)
    (h2 : ∀ᵐ s ∂μ, f s ∈ Z' → (η (f s)).restrict (Prod.mk (f s) ⁻¹' Z) ≤ M' • (κ s).map (fun t => g (s, t))) :
    (ν ⊗ₘ η).restrict Z ≤ (M * M') • (μ ⊗ₘ κ).map (fun q => (f q.1, g q)) := by
  have hf' : Measurable fun q : S × T => (f q.1, g q) := (hf.comp measurable_fst).prodMk hg
  refine Measure.le_iff.2 fun U hU => ?_
  have hUZ := hU.inter hZ
  have hF : Measurable fun a => η a (Prod.mk a ⁻¹' (U ∩ Z)) := Kernel.measurable_kernel_prodMk_left hUZ
  have hG : Measurable fun s => κ s (Prod.mk s ⁻¹' ((fun q : S × T => (f q.1, g q)) ⁻¹' U)) :=
    Kernel.measurable_kernel_prodMk_left (hf' hU)
  rw [Measure.restrict_apply hU, Measure.compProd_apply hUZ, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hf' hU, Measure.compProd_apply (hf' hU)]
  have h0 : ∫⁻ a, η a (Prod.mk a ⁻¹' (U ∩ Z)) ∂ν = ∫⁻ a in Z', η a (Prod.mk a ⁻¹' (U ∩ Z)) ∂ν := by
    rw [← lintegral_indicator hZ']
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ Z'
    · rw [indicator_of_mem ha]
    · rw [indicator_of_notMem ha]
      have : Prod.mk a ⁻¹' (U ∩ Z) = ∅ := eq_empty_of_forall_notMem fun b hb => ha (hZZ _ hb.2)
      rw [this, measure_empty]
  have step : ∀ᵐ s ∂μ, η (f s) (Prod.mk (f s) ⁻¹' (U ∩ Z)) ≤
      M' * κ s (Prod.mk s ⁻¹' ((fun q : S × T => (f q.1, g q)) ⁻¹' U)) := by
    filter_upwards [h2] with s hs
    by_cases ha : f s ∈ Z'
    · have := Measure.le_iff'.1 (hs ha) (Prod.mk (f s) ⁻¹' U)
      rw [Measure.restrict_apply (measurable_prodMk_left hU), Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (show Measurable fun t => g (s, t) from hg.comp measurable_prodMk_left)
          (measurable_prodMk_left hU)] at this
      exact this
    · have : Prod.mk (f s) ⁻¹' (U ∩ Z) = ∅ := eq_empty_of_forall_notMem fun b hb => ha (hZZ _ hb.2)
      rw [this, measure_empty]
      exact zero_le
  rw [h0]
  calc ∫⁻ a in Z', η a (Prod.mk a ⁻¹' (U ∩ Z)) ∂ν
      ≤ ∫⁻ a, η a (Prod.mk a ⁻¹' (U ∩ Z)) ∂(M • μ.map f) := lintegral_mono' h1 le_rfl
    _ = M * ∫⁻ s, η (f s) (Prod.mk (f s) ⁻¹' (U ∩ Z)) ∂μ := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF hf]
    _ ≤ M * ∫⁻ s, M' * κ s (Prod.mk s ⁻¹' ((fun q : S × T => (f q.1, g q)) ⁻¹' U)) ∂μ :=
      mul_le_mul' le_rfl (lintegral_mono_ae step)
    _ = M * M' * ∫⁻ s, κ s (Prod.mk s ⁻¹' ((fun q : S × T => (f q.1, g q)) ⁻¹' U)) ∂μ := by
      rw [lintegral_const_mul M' hG, mul_assoc]

/-- Two-sided comparison of the first marginal gives a density kernel with mass between `M⁻¹` and `M`. -/
theorem factor_kernel {X A E : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace E]
    [MeasurableSpace.CountableOrCountablyGenerated X A] [StandardBorelSpace E] [Nonempty E]
    (ρ : Kernel X (A × E)) [IsFiniteKernel ρ] (ν : Kernel X A) [IsFiniteKernel ν] {M : ℝ≥0∞} (hM1 : 1 ≤ M)
    (hM : M ≠ ∞) {Z : Set (X × A)} (hZ : MeasurableSet Z) (h1 : ∀ x, ρ.fst x ≤ M • ν x)
    (h2 : ∀ x, (ν x).restrict (Prod.mk x ⁻¹' Z) ≤ M • ρ.fst x) :
    ∃ L : Kernel (X × A) E, IsFiniteKernel L ∧ (∀ x, ρ x = ν x ⊗ₘ L.comap (Prod.mk x) measurable_prodMk_left) ∧
      (∀ q, L q univ ≤ M) ∧ ∀ q ∈ Z, M⁻¹ ≤ L q univ := by
  classical
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM1).ne'
  set d : X × A → ℝ≥0∞ := fun q => Kernel.rnDeriv ρ.fst ν q.1 q.2 with hddef
  have hd : Measurable d := Kernel.measurable_rnDeriv _ _
  set d' : X × A → ℝ≥0∞ := Z.piecewise (fun q => max M⁻¹ (min (d q) M)) (fun q => min (d q) M) with hd'def
  have hd' : Measurable d' :=
    Measurable.piecewise hZ (measurable_const.max (hd.min measurable_const)) (hd.min measurable_const)
  have hd'2 : Measurable (Function.uncurry fun (q : X × A) (_ : E) => d' q) := hd'.comp measurable_fst
  set L : Kernel (X × A) E := Kernel.withDensity ρ.condKernel (fun q _ => d' q) with hLdef
  have hLs : ∀ q (s : Set E), L q s = d' q * ρ.condKernel q s := by
    intro q s
    rw [hLdef, Kernel.withDensity_apply' _ hd'2, setLIntegral_const]
  have hLu : ∀ q, L q univ = d' q := fun q => by rw [hLs, measure_univ, mul_one]
  have hinv : M⁻¹ ≤ M := (ENNReal.inv_le_one.2 hM1).trans hM1
  have hub : ∀ q, d' q ≤ M := by
    intro q
    by_cases h : q ∈ Z
    · rw [hd'def, piecewise_eq_of_mem _ _ _ h]; exact max_le hinv (min_le_right _ _)
    · rw [hd'def, piecewise_eq_of_notMem _ _ _ h]; exact min_le_right _ _
  have hfin : IsFiniteKernel L := ⟨⟨M, hM.lt_top, fun q => (hLu q).le.trans (hub q)⟩⟩
  refine ⟨L, hfin, fun x => ?_, fun q => (hLu q).le.trans (hub q), fun q hq => ?_⟩
  swap
  · rw [hLu, hd'def, piecewise_eq_of_mem _ _ _ hq]
    exact le_max_left _ _
  have hdx : Measurable fun a => d (x, a) := hd.comp measurable_prodMk_left
  have hd'x : Measurable fun a => d' (x, a) := hd'.comp measurable_prodMk_left
  have hac : ρ.fst x ≪ ν x := Measure.absolutelyContinuous_of_le_smul (h1 x)
  have hr : (fun a => d (x, a)) =ᵐ[ν x] (ρ.fst x).rnDeriv (ν x) := Kernel.rnDeriv_eq_rnDeriv_measure
  have hwd : (ν x).withDensity (fun a => d (x, a)) = ρ.fst x := by
    rw [withDensity_congr_ae hr, Measure.withDensity_rnDeriv_eq _ _ hac]
  have hds : ∀ s, MeasurableSet s → ∫⁻ a in s, d (x, a) ∂ν x = ρ.fst x s := fun s hs => by
    rw [← withDensity_apply _ hs, hwd]
  have hle : (fun a => d (x, a)) ≤ᵐ[ν x] fun _ => M := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hdx fun s hs _ => ?_
    rw [hds s hs, setLIntegral_const]
    have := Measure.le_iff'.1 (h1 x) s
    rwa [Measure.smul_apply, smul_eq_mul] at this
  have hZx : MeasurableSet (Prod.mk x ⁻¹' Z) := measurable_prodMk_left hZ
  have hlo : ∀ᵐ a ∂ν x, a ∈ Prod.mk x ⁻¹' Z → 1 ≤ M * d (x, a) := by
    refine (ae_restrict_iff' hZx).1 ?_
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (f := fun _ => (1 : ℝ≥0∞))
      (g := fun a => M * d (x, a)) measurable_const fun s hs _ => ?_
    rw [Measure.restrict_restrict hs, setLIntegral_one, lintegral_const_mul M hdx,
      hds _ (hs.inter hZx)]
    have := Measure.le_iff'.1 (h2 x) (s ∩ Prod.mk x ⁻¹' Z)
    rwa [Measure.restrict_apply (hs.inter hZx), inter_assoc, inter_self, Measure.smul_apply, smul_eq_mul] at this
  have heq : (fun a => d' (x, a)) =ᵐ[ν x] fun a => d (x, a) := by
    filter_upwards [hle, hlo] with a ha hb
    by_cases h : (x, a) ∈ Z
    · have hlow : M⁻¹ ≤ d (x, a) := by
        calc M⁻¹ = M⁻¹ * 1 := (mul_one _).symm
          _ ≤ M⁻¹ * (M * d (x, a)) := mul_le_mul' le_rfl (hb h)
          _ = d (x, a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hM0 hM, one_mul]
      rw [hd'def, piecewise_eq_of_mem _ _ _ h]
      show max M⁻¹ (min (d (x, a)) M) = d (x, a)
      rw [min_eq_left ha, max_eq_right hlow]
    · rw [hd'def, piecewise_eq_of_notMem _ _ _ h]
      exact min_eq_left ha
  refine Measure.ext fun U hU => ?_
  have hρ : ρ x U = ∫⁻ a, ρ.condKernel (x, a) (Prod.mk a ⁻¹' U) ∂ρ.fst x := by
    conv_lhs => rw [← Kernel.disintegrate ρ ρ.condKernel]
    rw [Kernel.compProd_apply hU]
  have hm : Measurable fun a => ρ.condKernel (x, a) (Prod.mk a ⁻¹' U) :=
    Kernel.measurable_kernel_prodMk_left (κ := ρ.condKernel.comap (Prod.mk x) measurable_prodMk_left) hU
  rw [hρ, Measure.compProd_apply hU, ← hwd, ← withDensity_congr_ae heq,
    lintegral_withDensity_eq_lintegral_mul _ hd'x hm]
  refine lintegral_congr fun a => ?_
  rw [Pi.mul_apply, Kernel.comap_apply, hLs]

end IGBlueprint.Lib.N11_4

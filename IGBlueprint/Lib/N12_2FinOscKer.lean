import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import IGBlueprint.Laws

/-!
# Node 12.2: two samples with the same observation

`pair_ker`: a kernel `τ` which draws a second sample with the same observation `s`. `twin`: the law of the two samples.
`twin_ae`: a property which holds almost surely for one sample holds for both. `twin_swap`: Fubini with a parameter.
`osc_avg`: a bounded function which changes little between good samples is close to its average given `s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N12_2Fin.Osc

variable {X S O : Type} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace O] [StandardBorelSpace X] [StandardBorelSpace S]
  [StandardBorelSpace O] [Nonempty O]

theorem pair_ker (ρ : Kernel X O) [IsFiniteKernel ρ] {s : O → S} (hs : Measurable s) : ∃ τ : Kernel (X × S) O, IsMarkovKernel τ ∧
    ∀ x, ∀ h : S × O → ℝ≥0∞, Measurable h → ∫⁻ z, h (s z, z) ∂ρ x = ∫⁻ z, ∫⁻ t, h (s z, t) ∂τ (x, s z) ∂ρ x := by
  have mp : Measurable fun z => (s z, z) := hs.prodMk measurable_id
  set κ : Kernel X (S × O) := ρ.map fun z => (s z, z) with hκ
  have : IsFiniteKernel κ := by rw [hκ]; infer_instance
  refine ⟨κ.condKernel, inferInstance, fun x h hh => ?_⟩
  have e1 : ∫⁻ q, h q ∂κ x = ∫⁻ z, h (s z, z) ∂ρ x := by
    rw [hκ, Kernel.map_apply _ mp, lintegral_map hh mp]
  have e2 : ∫⁻ q, h q ∂κ x = ∫⁻ a, ∫⁻ t, h (a, t) ∂κ.condKernel (x, a) ∂(κ.fst x) := by
    conv_lhs => rw [← κ.disintegrate κ.condKernel]
    exact Kernel.lintegral_compProd _ _ _ hh
  have m1 : Measurable fun a => ∫⁻ t, h (a, t) ∂κ.condKernel (x, a) :=
    hh.lintegral_kernel_prod_right' (κ := κ.condKernel.comap (Prod.mk x) measurable_prodMk_left)
  have e3 : κ.fst x = (ρ x).map s := by
    rw [Kernel.fst_apply, hκ, Kernel.map_apply _ mp, Measure.map_map measurable_fst mp]; rfl
  rw [← e1, e2, e3, lintegral_map m1 hs]

/-- The law of two samples with the same observation. -/
def twin (ρ : Kernel X O) (τ : Kernel (X × S) O) {s : O → S} (hs : Measurable s) (x : X) : Measure (O × O) :=
  (ρ x) ⊗ₘ (τ.comap (fun z => (x, s z)) (measurable_const.prodMk hs))

section Twin

variable {ρ : Kernel X O} [IsFiniteKernel ρ] {τ : Kernel (X × S) O} [IsMarkovKernel τ] {s : O → S} (hs : Measurable s) {x : X}

theorem twin_iff {E : Set (O × O)} (hE : MeasurableSet E) : (∀ᵐ q ∂twin ρ τ hs x, q ∈ E) ↔ ∀ᵐ z ∂ρ x, ∀ᵐ t ∂τ (x, s z), (z, t) ∈ E :=
  Measure.ae_compProd_iff hE

variable (h : ∀ h : S × O → ℝ≥0∞, Measurable h → ∫⁻ z, h (s z, z) ∂ρ x = ∫⁻ z, ∫⁻ t, h (s z, t) ∂τ (x, s z) ∂ρ x)
include h

theorem twin_ae {T : Set O} (hT : ∀ᵐ z ∂ρ x, z ∈ T) : ∀ᵐ q ∂twin ρ τ hs x, q.1 ∈ T ∧ q.2 ∈ T ∧ s q.1 = s q.2 := by
  obtain ⟨N, h1, mN, h2⟩ := exists_measurable_superset_of_null (ae_iff.1 hT)
  have mE : MeasurableSet {q : O × O | q.1 ∉ N ∧ q.2 ∉ N ∧ s q.1 = s q.2} :=
    (measurable_fst mN.compl).inter ((measurable_snd mN.compl).inter
      (measurableSet_eq_fun (hs.comp measurable_fst) (hs.comp measurable_snd)))
  have key : ∀ᵐ q ∂twin ρ τ hs x, q ∈ {q : O × O | q.1 ∉ N ∧ q.2 ∉ N ∧ s q.1 = s q.2} := by
    rw [twin_iff hs mE]
    set B : Set (S × O) := {q | q.2 ∈ N ∨ q.1 ≠ s q.2} with hB
    have mB : MeasurableSet B := (measurable_snd mN).union (measurableSet_eq_fun measurable_fst (hs.comp measurable_snd)).compl
    have h3 := h (B.indicator 1) (measurable_one.indicator mB)
    have h4 : ∫⁻ z, B.indicator (1 : S × O → ℝ≥0∞) (s z, z) ∂ρ x = 0 := by
      have m0 : Measurable fun z => B.indicator (1 : S × O → ℝ≥0∞) (s z, z) :=
        (measurable_one.indicator mB).comp (hs.prodMk measurable_id)
      rw [lintegral_eq_zero_iff m0]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with z hz
      exact indicator_of_notMem (fun hq => hq.elim hz fun h => h rfl) _
    have m2 : Measurable fun z => ∫⁻ t, B.indicator (1 : S × O → ℝ≥0∞) (s z, t) ∂τ (x, s z) := by
      have m3 : Measurable fun q : O × O => B.indicator (1 : S × O → ℝ≥0∞) (s q.1, q.2) :=
        (measurable_one.indicator mB).comp ((hs.comp measurable_fst).prodMk measurable_snd)
      exact m3.lintegral_kernel_prod_right' (κ := τ.comap (fun z => (x, s z)) (measurable_const.prodMk hs))
    rw [h4, eq_comm, lintegral_eq_zero_iff m2] at h3
    filter_upwards [h3, measure_eq_zero_iff_ae_notMem.1 h2] with z a b
    have m4 : Measurable fun t => B.indicator (1 : S × O → ℝ≥0∞) (s z, t) := (measurable_one.indicator mB).comp measurable_prodMk_left
    have a' := (lintegral_eq_zero_iff m4).1 a
    filter_upwards [a'] with t ht
    have ht' : (s z, t) ∉ B := fun hq => by
      have h5 : B.indicator (1 : S × O → ℝ≥0∞) (s z, t) = 0 := ht
      rw [indicator_of_mem hq] at h5; exact one_ne_zero h5
    refine ⟨b, fun hN => ht' (Or.inl hN), by_contra fun hN => ht' (Or.inr hN)⟩
  filter_upwards [key] with q ⟨a, b, c⟩
  exact ⟨by_contra fun hq => a (h1 hq), by_contra fun hq => b (h1 hq), c⟩

/-- **A function which changes little between good samples** is close to its average. -/
theorem osc_avg {w : O → ℝ≥0∞} (mw : Measurable w) {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hw : ∀ z, w z ≤ ENNReal.ofReal b) {B : Set O}
    (mB : MeasurableSet B) (hq : ∀ᵐ q ∂twin ρ τ hs x, q.1 ∉ B → q.2 ∉ B → |(w q.1).toReal - (w q.2).toReal| ≤ e) :
    ∫⁻ z, ENNReal.ofReal |(∫⁻ t, w t ∂τ (x, s z)).toReal - (w z).toReal| ∂ρ x ≤
      ENNReal.ofReal e * ρ x univ + 2 * (ENNReal.ofReal b * ρ x B) := by
  have hfin : ∀ z, w z ≠ ⊤ := fun z => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hw z)
  have hr : ∀ z, (w z).toReal ≤ b := fun z => ENNReal.toReal_le_of_le_ofReal hb (hw z)
  have mr : Measurable fun z => (w z).toReal := mw.ennreal_toReal
  have mE : MeasurableSet {q : O × O | q.1 ∉ B → q.2 ∉ B → |(w q.1).toReal - (w q.2).toReal| ≤ e} := by
    have m1 : MeasurableSet {q : O × O | |(w q.1).toReal - (w q.2).toReal| ≤ e} :=
      measurableSet_le (continuous_abs.measurable.comp ((mr.comp measurable_fst).sub (mr.comp measurable_snd))) measurable_const
    have m2 := (measurable_fst (β := O) mB).union ((measurable_snd (α := O) mB).union m1)
    refine m2.congr (Set.ext fun q => ?_)
    show (q.1 ∈ B ∨ q.2 ∈ B ∨ _) ↔ (q.1 ∉ B → q.2 ∉ B → _)
    tauto
  have hq' := (twin_iff hs mE).1 hq
  set g : O → ℝ≥0∞ := B.indicator fun _ => ENNReal.ofReal b with hg
  have mg : Measurable g := measurable_const.indicator mB
  have key : ∀ᵐ z ∂ρ x, ENNReal.ofReal |(∫⁻ t, w t ∂τ (x, s z)).toReal - (w z).toReal| ≤
      ENNReal.ofReal e + (g z + ∫⁻ t, g t ∂τ (x, s z)) := by
    filter_upwards [hq'] with z hz
    set ν := τ (x, s z)
    have hi : Integrable (fun t => (w t).toReal) ν :=
      Integrable.of_bound mr.aestronglyMeasurable b (.of_forall fun t => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hr t)
    have e1 : (∫⁻ t, w t ∂ν).toReal = ∫ t, (w t).toReal ∂ν :=
      (integral_toReal mw.aemeasurable (.of_forall fun t => (hfin t).lt_top)).symm
    have e2 : (∫⁻ t, w t ∂ν).toReal - (w z).toReal = ∫ t, ((w t).toReal - (w z).toReal) ∂ν := by
      rw [integral_sub hi (integrable_const _), e1]; simp
    rw [e2]
    calc ENNReal.ofReal |∫ t, ((w t).toReal - (w z).toReal) ∂ν| ≤ ENNReal.ofReal (∫ t, |(w t).toReal - (w z).toReal| ∂ν) :=
          ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
      _ = ∫⁻ t, ENNReal.ofReal |(w t).toReal - (w z).toReal| ∂ν :=
          ofReal_integral_eq_lintegral_ofReal (hi.sub (integrable_const _)).abs (.of_forall fun t => abs_nonneg _)
      _ ≤ ∫⁻ t, (ENNReal.ofReal e + g z + g t) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hz] with t ht
          have hb' : ENNReal.ofReal |(w t).toReal - (w z).toReal| ≤ ENNReal.ofReal b := by
            refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
            · linarith [hr z, ENNReal.toReal_nonneg (a := w t)]
            · linarith [hr t, ENNReal.toReal_nonneg (a := w z)]
          by_cases h1 : z ∈ B
          · refine hb'.trans ?_
            rw [hg, indicator_of_mem h1]
            exact le_add_right (le_add_left le_rfl)
          by_cases h2 : t ∈ B
          · refine hb'.trans ?_
            rw [hg, indicator_of_mem h2]
            exact le_add_left le_rfl
          · refine le_add_right (le_add_right (ENNReal.ofReal_le_ofReal ?_))
            rw [abs_sub_comm]; exact ht h1 h2
      _ = ENNReal.ofReal e + (g z + ∫⁻ t, g t ∂ν) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, add_assoc]
  have hsnd : ∫⁻ z, ∫⁻ t, g t ∂τ (x, s z) ∂ρ x = ∫⁻ z, g z ∂ρ x := (h (fun q => g q.2) (mg.comp measurable_snd)).symm
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_add_left mg, hsnd, lintegral_const, hg, lintegral_indicator_const mB]
  exact add_le_add le_rfl (le_of_eq (two_mul _).symm)

omit h in
/-- Fubini with a parameter. -/
theorem twin_swap {Y : Type} [MeasurableSpace Y] {θ : Measure Y} [SFinite θ] {E : Set (Y × (O × O))} (hE : MeasurableSet E)
    (h : ∀ᵐ y ∂θ, ∀ᵐ q ∂twin ρ τ hs x, (y, q) ∈ E) : ∀ᵐ q ∂twin ρ τ hs x, ∀ᵐ y ∂θ, (y, q) ∈ E := by
  have : SFinite (twin ρ τ hs x) := by unfold twin; infer_instance
  exact (Measure.ae_ae_comm (p := fun y q => (y, q) ∈ E) hE).1 h

end Twin

end IGBlueprint.Lib.N12_2Fin.Osc

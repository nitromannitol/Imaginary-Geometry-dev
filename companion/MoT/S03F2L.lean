import MoT.S03F2D

/-!
# F2, part L: the field `Z` on the disk behind a mixed field, on a larger space
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (IsZeroBoundaryGFF)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F2

open MoT.S03F1

section
variable {Ω A E : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {κ : Kernel A E} [IsMarkovKernel κ] {Y : Ω → A}

theorem map_ext (hY : Measurable Y) :
    (P ⊗ₘ κ.comap Y hY).map (fun p => (Y p.1, p.2)) = P.map Y ⊗ₘ κ := by
  have hm : Measurable fun p : Ω × E => (Y p.1, p.2) := (hY.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hY]
  rfl

theorem indep_ext (hY : Measurable Y) {β : Type} [MeasurableSpace β] {R : Ω → β} (hR : Measurable R)
    (h : IndepFun Y R P) :
    IndepFun (Prod.snd : Ω × E → E) (R ∘ Prod.fst) (P ⊗ₘ κ.comap Y hY) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have e1 : (P ⊗ₘ κ.comap Y hY) (Prod.snd ⁻¹' s) = ∫⁻ ω, κ (Y ω) s ∂P := by
    rw [Measure.compProd_apply (measurable_snd hs)]; rfl
  have e2 : (P ⊗ₘ κ.comap Y hY) ((R ∘ Prod.fst) ⁻¹' t) = ∫⁻ ω, t.indicator 1 (R ω) ∂P := by
    rw [Measure.compProd_apply ((hR.comp measurable_fst) ht)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : R ω ∈ t
    · rw [indicator_of_mem hω]
      have : Prod.mk ω ⁻¹' ((R ∘ Prod.fst : Ω × E → β) ⁻¹' t) = univ := eq_univ_of_forall fun _ => hω
      rw [this, measure_univ]; rfl
    · rw [indicator_of_notMem hω]
      have : Prod.mk ω ⁻¹' ((R ∘ Prod.fst : Ω × E → β) ⁻¹' t) = ∅ :=
        eq_empty_of_forall_notMem fun _ => hω
      rw [this, measure_empty]
  have e3 : (P ⊗ₘ κ.comap Y hY) (Prod.snd ⁻¹' s ∩ (R ∘ Prod.fst) ⁻¹' t) =
      ∫⁻ ω, κ (Y ω) s * t.indicator 1 (R ω) ∂P := by
    rw [Measure.compProd_apply ((measurable_snd hs).inter ((hR.comp measurable_fst) ht))]
    refine lintegral_congr fun ω => ?_
    by_cases hω : R ω ∈ t
    · rw [indicator_of_mem hω, Pi.one_apply, mul_one, Kernel.comap_apply]
      congr 1
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
    · rw [indicator_of_notMem hω, mul_zero]
      have : Prod.mk ω ⁻¹' (Prod.snd ⁻¹' s ∩ (R ∘ Prod.fst : Ω × E → β) ⁻¹' t) = ∅ :=
        eq_empty_of_forall_notMem fun _ h => hω h.2
      rw [this, measure_empty]
  rw [e1, e2, e3]
  have f1 : Measurable fun a => κ a s := κ.measurable_coe hs
  have f2 : Measurable (t.indicator (1 : β → ℝ≥0∞)) := measurable_one.indicator ht
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (f1.comp hY) (f2.comp hR) (h.comp f1 f2)

end

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem half_literal_aux {x r : ℝ} [IsProbabilityMeasure P] {Y : Ω → Fld (Cell.half x r).dom}
    (hY : IsMixed x r P Y) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (q : Ω' → Ω)
      (Z' : Ω' → Fld (ballWin (x : ℂ) r)), MeasurePreserving q P' P ∧
      LQGMetric.IsZeroBoundaryGFF (ballWin (x : ℂ) r) Z' P' ∧
      (∀ᵐ ω ∂P', Y (q ω) = evenFld (Cell.half x r).dom (Z' ω)) ∧
      ∀ {β : Type} [MeasurableSpace β] (R : Ω → β), Measurable R → IndepFun Y R P →
        IndepFun Z' (R ∘ q) P' := by
  obtain ⟨hYm, Ω₀, _, P₀, Z₀, hZ, hl⟩ := hY
  have : IsProbabilityMeasure P₀ := hZ.process.gaussian.isProbabilityMeasure
  have hs : MapsTo star (points (ballWin (x : ℂ) r)) (points (ballWin (x : ℂ) r)) := fun z hz => by
    change star z ∈ Metric.ball (x : ℂ) r
    have h' : z ∈ Metric.ball (x : ℂ) r := hz
    rw [mem_ball_iff_norm] at h' ⊢
    have e : star z - (x : ℂ) = star (z - x) := by simp
    rwa [e, norm_star]
  let ev : Fld (ballWin (x : ℂ) r) → Fld (Cell.half x r).dom := evenFld (Cell.half x r).dom
  have hev : Measurable ev := measurable_evenFld hs inf_le_left
  have : StandardBorelSpace (Fld (ballWin (x : ℂ) r)) := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld (Cell.half x r).dom) := LQGMetric.standardBorelSpace_distOn _
  let κ := condDistrib Z₀ (ev ∘ Z₀) P₀
  have hm : Measurable fun p : Ω × Fld (ballWin (x : ℂ) r) => (Y p.1, p.2) :=
    (hYm.comp measurable_fst).prodMk measurable_snd
  have key : (P ⊗ₘ κ.comap Y hYm).map (fun p => (Y p.1, p.2)) = P₀.map fun ω => (ev (Z₀ ω), Z₀ ω) := by
    rw [map_ext hYm, hl]
    exact compProd_map_condDistrib (hev.comp hZ.measurable).aemeasurable hZ.measurable.aemeasurable
  refine ⟨Ω × Fld (ballWin (x : ℂ) r), inferInstance, P ⊗ₘ κ.comap Y hYm, Prod.fst, Prod.snd,
    ⟨measurable_fst, Measure.fst_compProd _ _⟩, ?_, ?_, fun R hR h => indep_ext hYm hR h⟩
  · have hm' : Measurable fun ω => (ev (Z₀ ω), Z₀ ω) := (hev.comp hZ.measurable).prodMk hZ.measurable
    refine zb_of_map_eq hZ measurable_snd ?_
    have h1 := congrArg (Measure.map Prod.snd) key
    rw [Measure.map_map measurable_snd hm,
      Measure.map_map measurable_snd hm'] at h1
    exact h1
  · have hA : MeasurableSet {p : Fld (Cell.half x r).dom × Fld (ballWin (x : ℂ) r) | p.1 = ev p.2} :=
      measurableSet_eq_fun measurable_fst (hev.comp measurable_snd)
    have h1 : ∀ᵐ p ∂(P₀.map fun ω => (ev (Z₀ ω), Z₀ ω)), p.1 = ev p.2 :=
      (ae_map_iff ((hev.comp hZ.measurable).prodMk hZ.measurable).aemeasurable hA).2
        (Eventually.of_forall fun _ => rfl)
    rw [← key] at h1
    exact (ae_map_iff hm.aemeasurable hA).1 h1

end MoT.S03F2

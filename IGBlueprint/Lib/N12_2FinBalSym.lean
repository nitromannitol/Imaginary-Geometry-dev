import IGBlueprint.Lib.N9_4FinInd
import IGBlueprint.Lib.N9_4FinBal
import IGBlueprint.S12Data

/-!
# Node 12.2: symmetric reference law, balance with the whole walks

`Bal2 k p μ`: the input and the whole walks drawn from it have the same law as the redraw from the shields and the walks, tested on
products (`N9_4Fin.Bal` has tests of the shields only). `bal2_of`: this follows from `balanced`. `sym_of`: it gives a symmetric update.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IGBlueprint.Lib.N12_2Fin.BalP

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- **Balance with the whole walks**, tested on products of bounded continuous functions. -/
def Bal2 (k : ℝ) (p : Profile) (μ : Measure Curve) : Prop := ∀ (F : Curve →ᵇ ℝ) (h : Walks →ᵇ ℝ),
  ∫ M, ∫ W, F M * h W ∂wk k p M ∂μ = ∫ M, ∫ W, ρI k F (shields W) * h W ∂wk k p M ∂μ

/-- The two sides of the balance as means under the joint law of the input and its walks. -/
theorem bal2_sides (hk : ordinary k) {μ : Measure Curve} {L : Measure (Curve × Walks)} [IsProbabilityMeasure L]
    (h1 : L.map Prod.fst = μ) (h2 : Given L Prod.fst Prod.snd (wk k p))
    (hG : ∀ᵐ z ∂L, (z.1, shields z.2) ∈ GP) (F : Curve →ᵇ ℝ) (h : Walks →ᵇ ℝ) :
    (AEMeasurable (fun M => ∫ W, F M * h W ∂wk k p M) μ ∧
      ∫ M, ∫ W, F M * h W ∂wk k p M ∂μ = ∫ z, F z.1 * h z.2 ∂L) ∧
    (AEMeasurable (fun M => ∫ W, ρI k F (shields W) * h W ∂wk k p M) μ ∧
      ∫ M, ∫ W, ρI k F (shields W) * h W ∂wk k p M ∂μ = ∫ z, ρI k F (shields z.2) * h z.2 ∂L) := by
  have hh : Measurable fun z : Curve × Walks => h z.2 := h.continuous.measurable.comp measurable_snd
  constructor
  · refine joint_int h1 h2 (Λ := fun z => F z.1 * h z.2)
      ((F.continuous.measurable.comp measurable_fst).mul hh).aemeasurable (C := ‖F‖ * ‖h‖) (.of_forall fun z => ?_)
    rw [abs_mul]
    exact mul_le_mul (bcf_abs F _) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _)
  · refine joint_int h1 h2 (Λ := fun z => ρI k F (shields z.2) * h z.2)
      ((ρI_aem hk hG F).mul hh.aemeasurable) (C := ‖F‖ * ‖h‖) (hG.mono fun z hz => ?_)
    rw [abs_mul]
    exact mul_le_mul (ρI_abs hk F (z := (z.1, shields z.2)) hz) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _)

/-- **`balanced` implies balance with the whole walks.** -/
theorem bal2_of (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) {μ : Measure Curve}
    (hμ : ∀ᵐ M ∂μ, Middle M) (h : p.balanced k μ) : Bal2 k p μ := by
  obtain ⟨J, hJ, j1, j2, j3, -⟩ := h
  have e1 : p.K k = wk k p := funext (K_eq h1)
  have e2 : p.redraw k = rd k := funext (redraw_eq h1)
  rw [e1] at j2; rw [e2] at j3
  have hs : ∀ᵐ M ∂μ, ∀ᵐ W ∂wk k p M, (M, shields W) ∈ GP := by
    filter_upwards [hμ] with M hM
    exact wk_safe (fam hk) hp hM
  have hG : ∀ᵐ z ∂J, (z.1, shields z.2) ∈ GP :=
    joint_ae (G := {z : Curve × Walks | (z.1, shields z.2) ∈ GP}) j1 j2
      (measurableSet_gp.preimage measurable_msh) hs
  intro F h
  obtain ⟨⟨-, a1⟩, -, a2⟩ := bal2_sides hk j1 j2 hG F h
  rw [a1, a2]
  have := (given_int j3 (Λ := fun z => F z.2 * h z.1)
    ((F.continuous.measurable.comp measurable_fst).mul (h.continuous.measurable.comp measurable_snd)).aemeasurable
    (C := ‖F‖ * ‖h‖) (.of_forall fun z => by
        rw [abs_mul]; exact mul_le_mul (bcf_abs F _) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _))).2
  refine Eq.trans this.symm ?_
  refine integral_congr_ae (.of_forall fun z => ?_)
  show ∫ y, F y * h z.2 ∂rd k (shields z.2) = _
  rw [integral_mul_const]; rfl

/-! ### The symmetric update -/

theorem meas_swap : Measurable Update.swap := measurable_new.prodMk (measurable_draws.prodMk measurable_old)

/-- **A balanced law has a symmetric update.** -/
theorem sym_of (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) {μ : Measure Curve} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ M ∂μ, Middle M) (h : Bal2 k p μ) : ∃ Λ : Measure Update, p.stepLaw k μ Λ ∧ Λ.map Update.swap = Λ := by
  have H := fam hk
  obtain ⟨Λ, hΛ⟩ := exists_step hk H hp h1 hμ
  refine ⟨Λ, hΛ, ?_⟩
  obtain ⟨hP, hold, -, g1, g2⟩ := hΛ
  rw [show p.K k = wk k p from funext (K_eq h1)] at g1
  rw [show (fun xs : Curve × Walks => p.redraw k (shields xs.2)) = fun z => rd k (shields z.2) from
    funext fun z => redraw_eq h1 _] at g2
  -- the input and the walks, the output and the walks
  set eo : Update → Curve × Walks := fun u => (u.old, u.draws) with heo
  set en : Update → Curve × Walks := fun u => (u.new, u.draws) with hen
  have mo : Measurable eo := measurable_old.prodMk measurable_draws
  have mn : Measurable en := measurable_new.prodMk measurable_draws
  have : IsProbabilityMeasure (Λ.map eo) := (Measure.isProbabilityMeasure_map_iff mo.aemeasurable).2 hP
  have : IsProbabilityMeasure (Λ.map en) := (Measure.isProbabilityMeasure_map_iff mn.aemeasurable).2 hP
  have l1 : (Λ.map eo).map Prod.fst = μ := by rw [Measure.map_map measurable_fst mo, ← hold]; rfl
  have l2 : Given (Λ.map eo) Prod.fst Prod.snd (wk k p) := (given_map mo measurable_fst measurable_snd).2 g1
  have hG : ∀ᵐ z ∂Λ.map eo, (z.1, shields z.2) ∈ GP :=
    joint_ae (G := {z : Curve × Walks | (z.1, shields z.2) ∈ GP}) l1 l2 (measurableSet_gp.preimage measurable_msh)
      (hμ.mono fun M hM => wk_safe H hp hM)
  have key : Λ.map en = Λ.map eo := by
    refine Measure.ext_of_integral_mul_boundedContinuousFunction fun F h' => ?_
    obtain ⟨⟨-, a1⟩, -, a2⟩ := bal2_sides hk l1 l2 hG F h'
    have a3 := h F h'
    rw [a1, a2] at a3
    rw [a3]
    have mh : Measurable fun z : Curve × Walks => F z.1 * h' z.2 :=
      (F.continuous.measurable.comp measurable_fst).mul (h'.continuous.measurable.comp measurable_snd)
    have b1 := (given_int g2 (Λ := fun z => F z.2 * h' z.1.2) (mh.comp mn).aemeasurable (C := ‖F‖ * ‖h'‖) (.of_forall fun z => by
        rw [abs_mul]; exact mul_le_mul (bcf_abs F _) (bcf_abs h' _) (abs_nonneg _) (norm_nonneg _))).2
    have ms : AEMeasurable (fun z : Curve × Walks => ρI k F (shields z.2) * h' z.2) (Λ.map eo) :=
      (ρI_aem hk hG F).mul (h'.continuous.measurable.comp measurable_snd).aemeasurable
    rw [integral_map mn.aemeasurable mh.aestronglyMeasurable, integral_map mo.aemeasurable ms.aestronglyMeasurable]
    refine Eq.trans b1.symm (integral_congr_ae (.of_forall fun u => ?_))
    show ∫ y, F y * h' u.draws ∂rd k (shields u.draws) = _
    rw [integral_mul_const]; rfl
  -- the mass of a product
  have hr : ∀ {C : Set Curve}, MeasurableSet C → AEMeasurable (fun z : Curve × Walks => rd k (shields z.2) C) (Λ.map eo) :=
    fun hC => (Measure.measurable_coe hC).comp_aemeasurable g2.2.2.1
  have box : ∀ {A : Set Curve} {B : Set Walks} {C : Set Curve}, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      Λ (A ×ˢ B ×ˢ C) = ∫⁻ u, rd k (shields u.draws) A * (B.indicator 1 u.draws * rd k (shields u.draws) C) ∂Λ := by
    intro A B C hA hB hC
    have mI : Measurable fun z : Curve × Walks => A.indicator (1 : Curve → ℝ≥0∞) z.1 := (measurable_one.indicator hA).comp measurable_fst
    have mB : Measurable fun z : Curve × Walks => B.indicator (1 : Walks → ℝ≥0∞) z.2 := (measurable_one.indicator hB).comp measurable_snd
    have mf : AEMeasurable (fun z : Curve × Walks => A.indicator (1 : Curve → ℝ≥0∞) z.1 *
        (B.indicator 1 z.2 * rd k (shields z.2) C)) (Λ.map eo) := mI.aemeasurable.mul (mB.aemeasurable.mul (hr hC))
    have c1 : Λ (A ×ˢ B ×ˢ C) = ∫⁻ u, rd k (shields u.draws) C ∂Λ.restrict (eo ⁻¹' (A ×ˢ B)) := by
      rw [← g2.2.2.2.2 (A ×ˢ B) C (hA.prod hB) hC]
      congr 1
      ext u
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    have c2 : Λ (A ×ˢ B ×ˢ C) = ∫⁻ z, A.indicator (1 : Curve → ℝ≥0∞) z.1 * (B.indicator 1 z.2 * rd k (shields z.2) C) ∂Λ.map eo := by
      rw [c1, lintegral_map' mf mo.aemeasurable, ← lintegral_indicator (mo (hA.prod hB))]
      refine lintegral_congr fun u => ?_
      by_cases a : u.old ∈ A
      · by_cases b : u.draws ∈ B
        · rw [indicator_of_mem (show u ∈ eo ⁻¹' (A ×ˢ B) from ⟨a, b⟩)]
          show _ = A.indicator (1 : Curve → ℝ≥0∞) u.old * (B.indicator 1 u.draws * _)
          rw [indicator_of_mem a, indicator_of_mem b, Pi.one_apply, Pi.one_apply, one_mul, one_mul]
        · rw [indicator_of_notMem (show u ∉ eo ⁻¹' (A ×ˢ B) from fun h => b h.2)]
          show _ = A.indicator (1 : Curve → ℝ≥0∞) u.old * (B.indicator 1 u.draws * _)
          rw [indicator_of_notMem b, zero_mul, mul_zero]
      · rw [indicator_of_notMem (show u ∉ eo ⁻¹' (A ×ˢ B) from fun h => a h.1)]
        show _ = A.indicator (1 : Curve → ℝ≥0∞) u.old * (B.indicator 1 u.draws * _)
        rw [indicator_of_notMem a, zero_mul]
    rw [c2, ← key, lintegral_map' (by rw [key]; exact mf) mn.aemeasurable]
    have mf' : AEMeasurable (fun u : Update => A.indicator (1 : Curve → ℝ≥0∞) u.new *
        (B.indicator 1 u.draws * rd k (shields u.draws) C)) Λ := by
      rw [← key] at mf
      exact mf.comp_measurable mn
    rw [← (N8_1Fin.given_lint g2 (Λ := fun z => A.indicator (1 : Curve → ℝ≥0∞) z.2 *
      (B.indicator 1 z.1.2 * rd k (shields z.1.2) C)) mf').2.2]
    refine lintegral_congr fun u => ?_
    show ∫⁻ y, A.indicator (1 : Curve → ℝ≥0∞) y * (B.indicator 1 u.draws * rd k (shields u.draws) C) ∂rd k (shields u.draws) = _
    rw [lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA]
  have : IsProbabilityMeasure (Λ.map Update.swap) := (Measure.isProbabilityMeasure_map_iff meas_swap.aemeasurable).2 hP
  refine Measure.ext_prod₃ fun {A B C} hA hB hC => ?_
  have e : Update.swap ⁻¹' (A ×ˢ B ×ˢ C) = C ×ˢ B ×ˢ A := by
    ext u
    exact ⟨fun h => ⟨h.2.2, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, h.1⟩⟩
  rw [Measure.map_apply meas_swap (hA.prod (hB.prod hC)), e, box hC hB hA, box hA hB hC]
  refine lintegral_congr fun u => ?_
  ring

end IGBlueprint.Lib.N12_2Fin.BalP

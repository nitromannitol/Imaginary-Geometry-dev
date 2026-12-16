import IGBlueprint.Lib.N2_6
import IGBlueprint.Lib.StageLaw
import InteractingSLE.Spec.Sec7.CounterflowProbDilation

/-!
# Node 61.1, step (S): dilation of stage laws

For `c > 0` and `k = (√c)⁻¹`, the stage `t ↦ k (W, V, η)(c t)` with lifetime `life / c` of a run of
the word `w` is a run of the word `wdil k w` (mark positions multiplied by `k`, weights kept), on
the same experiment. Hence the image of a stage law of `w` under the dilation `sdil c` is a stage
law of `wdil k w` (`isStageLaw_sdil`). The pathwise and filtered parts are Leo's
`IsIntegratedSLEEvolution.dilate` and `IsGeneratingTrace.dilate` (Aux. lemma 126 of IG I); here
the frozen extension, the closing conditions of `Stage.generated`, the reindexing of the marks
and the measurability of the dilation on `Stage` are added.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_1

open IGBlueprint

/-! ### Dilated words -/

/-- Mark positions multiplied by `k`, weights kept. -/
def wdil (k : ℝ) (w : Word) : Word :=
  ⟨w.left.map (fun p => (k * p.1, p.2)), w.right.map (fun p => (k * p.1, p.2))⟩

theorem length_left (k : ℝ) (w : Word) : w.left.length = (wdil k w).left.length := by
  simp [wdil]

theorem length_right (k : ℝ) (w : Word) : w.right.length = (wdil k w).right.length := by
  simp [wdil]

theorem length_atSide (k : ℝ) (w : Word) (s : Side) :
    ((wdil k w).atSide s).length = (w.atSide s).length := by
  cases s <;> simp [Word.atSide, Side.select, wdil]

theorem xL_wdil (k : ℝ) (w : Word) :
    (wdil k w).xL = fun i => k * w.xL (Fin.cast (length_left k w).symm i) := by
  funext i
  simp only [Word.xL, List.get_eq_getElem]
  simp [wdil]
  exact Or.inl rfl

theorem xR_wdil (k : ℝ) (w : Word) :
    (wdil k w).xR = fun i => k * w.xR (Fin.cast (length_right k w).symm i) := by
  funext i
  simp only [Word.xR, List.get_eq_getElem]
  simp [wdil]
  exact Or.inl rfl

theorem ρL_wdil (k : ℝ) (w : Word) :
    (wdil k w).ρL = fun i => w.ρL (Fin.cast (length_left k w).symm i) := by
  funext i
  simp only [Word.ρL, List.get_eq_getElem]
  simp [wdil]
  rfl

theorem ρR_wdil (k : ℝ) (w : Word) :
    (wdil k w).ρR = fun i => w.ρR (Fin.cast (length_right k w).symm i) := by
  funext i
  simp only [Word.ρR, List.get_eq_getElem]
  simp [wdil]
  rfl

/-- Reindexing the marks of an evolution along equal lengths. -/
theorem evolution_reindex {a : ℝ} {nL nR mL mR : ℕ} (hL : nL = mL) (hR : nR = mR)
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W B : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    InteractingSLE.IsIntegratedSLEEvolution a (fun i => xL (Fin.cast hL.symm i))
      (fun i => xR (Fin.cast hR.symm i)) (fun i => ρL (Fin.cast hL.symm i))
      (fun i => ρR (Fin.cast hR.symm i)) P 𝓕 W (fun i => VL (Fin.cast hL.symm i))
      (fun i => VR (Fin.cast hR.symm i)) B ζ := by
  subst hL hR
  exact h

/-! ### Dilated stages -/

open InteractingSLE.Sec7.Dilation (dilPath dilProc dilFiltration dilPath_inv_dilPath)

/-- The complex dilation `t ↦ (√c)⁻¹ η(c t)`. -/
def cdil (c : ℝ≥0) (η : ℝ≥0 → ℂ) : ℝ≥0 → ℂ := fun t => (((√(c : ℝ))⁻¹ : ℝ) : ℂ) * η (c * t)

/-- The dilated stage. -/
def sdil (c : ℝ≥0) (a : Stage) : Stage where
  W := dilPath c a.W
  V s i := dilPath c (a.V s i)
  life := a.life / c
  η := cdil c a.η

theorem continuous_dil (c : ℝ≥0) {f : ℝ≥0 → ℝ} (hf : Continuous f) : Continuous (dilPath c f) :=
  continuous_const.mul (hf.comp (continuous_const.mul continuous_id))

theorem continuous_dil_iff {c : ℝ≥0} (hc : c ≠ 0) {f : ℝ≥0 → ℝ} :
    Continuous (dilPath c f) ↔ Continuous f := by
  refine ⟨fun h => ?_, continuous_dil c⟩
  rw [← dilPath_inv_dilPath hc f]
  exact continuous_dil _ h

theorem continuous_cdil (c : ℝ≥0) {η : ℝ≥0 → ℂ} (hη : Continuous η) : Continuous (cdil c η) :=
  continuous_const.mul (hη.comp (continuous_const.mul continuous_id))

theorem cdil_inv {c : ℝ≥0} (hc : c ≠ 0) (η : ℝ≥0 → ℂ) : cdil c⁻¹ (cdil c η) = η := by
  funext t
  have hs : √(c : ℝ) ≠ 0 := InteractingSLE.Sec7.Dilation.sqrt_ne_zero_of_ne hc
  simp only [cdil, NNReal.coe_inv, Real.sqrt_inv, inv_inv, mul_inv_cancel_left₀ hc]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs, Complex.ofReal_one, one_mul]

theorem continuous_cdil_iff {c : ℝ≥0} (hc : c ≠ 0) {η : ℝ≥0 → ℂ} :
    Continuous (cdil c η) ↔ Continuous η := by
  refine ⟨fun h => ?_, continuous_cdil c⟩
  rw [← cdil_inv hc η]
  exact continuous_cdil _ h

theorem measurable_sdil {c : ℝ≥0} (hc : c ≠ 0) : Measurable (sdil c) := by
  have mS := N2_6.measurable_stageObs
  have mT : Measurable fun a : Stage => a.toDrive := measurable_fst.comp mS
  have mD := N2_6.measurable_driveObs.comp mT
  have mW : Measurable fun a : Stage => a.W := measurable_fst.comp mD
  have mV : Measurable fun a : Stage => a.V := measurable_fst.comp (measurable_snd.comp mD)
  have ml : Measurable fun a : Stage => a.life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp mD))
  have mdc : Measurable fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mD))
  have mη : Measurable fun a : Stage => a.η := measurable_fst.comp (measurable_snd.comp mS)
  have mηc : Measurable fun a : Stage => decide (Continuous a.η) :=
    measurable_snd.comp (measurable_snd.comp mS)
  have mW' : Measurable fun a : Stage => dilPath c a.W :=
    measurable_pi_iff.2 fun t => ((measurable_pi_apply (c * t)).comp mW).const_mul _
  have mV' : Measurable fun a : Stage => fun s i => dilPath c (a.V s i) :=
    measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t =>
      ((measurable_pi_apply (c * t)).comp ((measurable_pi_apply i).comp
        ((measurable_pi_apply s).comp mV))).const_mul _
  have mη' : Measurable fun a : Stage => cdil c a.η :=
    measurable_pi_iff.2 fun t => ((measurable_pi_apply (c * t)).comp mη).const_mul _
  have hdc : (fun a : Stage =>
      decide (Continuous (dilPath c a.W) ∧ ∀ s i, Continuous (dilPath c (a.V s i)))) =
      fun a => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) := by
    funext a
    exact decide_eq_decide.2 (by simp only [continuous_dil_iff hc])
  have hηc : (fun a : Stage => decide (Continuous (cdil c a.η))) =
      fun a => decide (Continuous a.η) := by
    funext a
    exact decide_eq_decide.2 (continuous_cdil_iff hc)
  have mDd : Measurable fun a : Stage => (sdil c a).toDrive := by
    refine StageLaw.measurable_of_comap ?_
    show Measurable fun a : Stage => (dilPath c a.W, fun s i => dilPath c (a.V s i), a.life / c,
      decide (Continuous (dilPath c a.W) ∧ ∀ s i, Continuous (dilPath c (a.V s i))))
    have mdc' : Measurable fun a : Stage =>
        decide (Continuous (dilPath c a.W) ∧ ∀ s i, Continuous (dilPath c (a.V s i))) := by
      rw [hdc]
      exact mdc
    exact mW'.prodMk (mV'.prodMk ((ml.div_const _).prodMk mdc'))
  refine StageLaw.measurable_of_comap ?_
  show Measurable fun a : Stage =>
    ((sdil c a).toDrive, cdil c a.η, decide (Continuous (cdil c a.η)))
  have mηc' : Measurable fun a : Stage => decide (Continuous (cdil c a.η)) := by
    rw [hηc]
    exact mηc
  exact mDd.prodMk (mη'.prodMk mηc')

/-! ### Runs are preserved -/

theorem life_div {c : ℝ≥0} (hc : c ≠ 0) {L : ℝ≥0∞} {t : ℝ≥0} (h : L / c ≤ t) :
    L ≠ ⊤ ∧ L ≤ ((c * t : ℝ≥0) : ℝ≥0∞) ∧ c * (L / c).toNNReal = L.toNNReal := by
  have hL : L ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.top_div_of_ne_top ENNReal.coe_ne_top] at h
    exact absurd h (not_le.2 ENNReal.coe_lt_top)
  refine ⟨hL, ?_, ?_⟩
  · rw [ENNReal.coe_mul, mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.coe_ne_zero.2 hc))
      (Or.inl ENNReal.coe_ne_top)).1 h
  · rw [ENNReal.toNNReal_div, ENNReal.toNNReal_coe, mul_comm]
    exact div_mul_cancel₀ _ hc

theorem le_life_of_le_div {c : ℝ≥0} (hc : c ≠ 0) {L : ℝ≥0∞} {t : ℝ≥0} (h : (t : ℝ≥0∞) ≤ L / c) :
    ((c * t : ℝ≥0) : ℝ≥0∞) ≤ L := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hc)) (Or.inl ENNReal.coe_ne_top)]
    at h
  rwa [ENNReal.coe_mul, mul_comm]

theorem frozen_sdil {c : ℝ≥0} (hc : c ≠ 0) {w : Word} {a : Stage} (h : a.toDrive.frozen w) :
    (sdil c a).toDrive.frozen (wdil (√(c : ℝ))⁻¹ w) := by
  obtain ⟨hW, hV, hpad, hfr⟩ := h
  refine ⟨continuous_dil c hW, fun s i => continuous_dil c (hV s i), fun s i hi => ?_,
    fun t ht => ?_⟩
  · have h0 := hpad s i (by rw [length_atSide] at hi; exact hi)
    show dilPath c (a.V s i) = fun _ => 0
    rw [h0]
    funext t
    simp [dilPath]
  · obtain ⟨-, hle, hmul⟩ := life_div (L := a.life) hc ht
    obtain ⟨h1, h2⟩ := hfr (c * t) hle
    refine ⟨?_, fun s i => ?_⟩
    · show dilPath c a.W t = dilPath c a.W (a.life / c).toNNReal
      simp only [dilPath]
      rw [hmul, h1]
    · show dilPath c (a.V s i) t = dilPath c (a.V s i) (a.life / c).toNNReal
      simp only [dilPath]
      rw [hmul, h2 s i]

theorem generated_sdil {c : ℝ≥0} (hc : c ≠ 0) {a : Stage} (h : a.generated) :
    (sdil c a).generated := by
  obtain ⟨hg, him, hfr, htop⟩ := h
  refine ⟨hg.dilate hc, fun t ht => ?_, fun t ht => ?_, fun hl => ?_⟩
  · have hle := le_life_of_le_div (L := a.life) hc ht
    show 0 ≤ (cdil c a.η t).im
    simp only [cdil, Complex.im_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (him _ hle)
  · obtain ⟨-, hle, hmul⟩ := life_div (L := a.life) hc ht
    show cdil c a.η t = cdil c a.η (a.life / c).toNNReal
    simp only [cdil]
    rw [hmul, hfr _ hle]
  · have hl' : a.life = ⊤ := by
      by_contra hne
      exact ENNReal.div_ne_top hne (ENNReal.coe_ne_zero.2 hc) hl
    have h1 : Tendsto a.η atTop (cocompact ℂ) := by
      rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
      exact tendsto_comap_iff.2 (htop hl')
    have hcpos : 0 < c := pos_iff_ne_zero.2 hc
    have hct : Tendsto (fun t : ℝ≥0 => c * t) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b / c, fun t ht => (div_le_iff₀' hcpos).1 ht⟩
    have hk : ((((√(c : ℝ))⁻¹ : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (InteractingSLE.Sec7.Dilation.inv_sqrt_ne_zero hc)
    have h2 : Tendsto (cdil c a.η) atTop (cocompact ℂ) :=
      (Homeomorph.mulLeft₀ _ hk).isClosedEmbedding.tendsto_cocompact.comp (h1.comp hct)
    have h3 : Tendsto (cdil c a.η) atTop (coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact]
      exact h2
    exact OnePoint.tendsto_coe_infty.comp h3

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem evolves_sdil {q : ℝ} {w : Word} {c : ℝ≥0} (hc : c ≠ 0) {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}
    (hE : Evolves q w P F (Stage.toDrive ∘ X) B) :
    Evolves q (wdil (√(c : ℝ))⁻¹ w) P (dilFiltration c F)
      (Stage.toDrive ∘ fun ω => sdil c (X ω)) (dilProc c B) := by
  refine ⟨hE.1, ?_⟩
  have h := evolution_reindex (length_left (√(c : ℝ))⁻¹ w) (length_right (√(c : ℝ))⁻¹ w)
    (hE.2.dilate hc)
  rw [xL_wdil, xR_wdil, ρL_wdil, ρR_wdil]
  exact h

theorem runs_sdil {q : ℝ} {w : Word} {c : ℝ≥0} (hc : c ≠ 0) {P : Measure Ω} {X : Ω → Stage}
    (hR : Runs q w P X) : Runs q (wdil (√(c : ℝ))⁻¹ w) P (fun ω => sdil c (X ω)) := by
  obtain ⟨hX, ⟨F, B, hE⟩, hae⟩ := hR
  refine ⟨(measurable_sdil hc).comp hX, ⟨dilFiltration c F, dilProc c B, evolves_sdil hc hE⟩, ?_⟩
  filter_upwards [hae] with ω h
  exact ⟨frozen_sdil hc h.1, generated_sdil hc h.2⟩

/-- **(S), stage form.** The dilation of a stage law of `w` is a stage law of the dilated word. -/
theorem isStageLaw_sdil {q : ℝ} {w : Word} {c : ℝ≥0} (hc : c ≠ 0) {μ : Measure Stage}
    (hμ : IsStageLaw q w μ) : IsStageLaw q (wdil (√(c : ℝ))⁻¹ w) (μ.map (sdil c)) := by
  obtain ⟨e, X, hR, -, hmap⟩ := hμ
  refine ⟨e, fun ω => sdil c (X ω), runs_sdil hc hR,
    ((measurable_sdil hc).comp hR.1).aemeasurable, ?_⟩
  rw [← hmap, Measure.map_map (measurable_sdil hc) hR.1]
  rfl

end IGBlueprint.Lib.N61_1

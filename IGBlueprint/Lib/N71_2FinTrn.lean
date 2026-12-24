import IGBlueprint.Lib.N71_2FinTip
import InteractingSLE.Spec.Dimension.Finite

/-!
# 71.2, the tips of a chordal evolution with forces

`TipStep` is carried to every integrated evolution by countably many windows: a rational restart, a bounded
elapsed time and gaps bounded below. On each window the driver is `√κ X` with the law of `X` absolutely
continuous with respect to Brownian motion. At almost every time the tip of the window is interior, so the
trace point is its image under the inverse chart, and this chart preserves area zero.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N71_2Fin

open InteractingSLE InteractingSLE.Dimension

/-- Off a null set of times the points of `η` before `ζ` are interior, and form a set of area zero. -/
def Tips (ζ : ℝ≥0∞) (η : ℝ≥0 → ℂ) : Prop :=
  ∃ N : Set ℝ, MeasurableSet N ∧ volume N = 0 ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → (t : ℝ) ∉ N → η t ∈ H) ∧
    volume (η '' {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ∧ (t : ℝ) ∉ N}) = 0

/-- A holomorphic image of a null set is null. -/
theorem null_image {f : ℂ → ℂ} {E : Set ℂ} (hf : DifferentiableOn ℂ f H) (hE : E ⊆ H) (h0 : volume E = 0) :
    volume (f '' E) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun x hx => ((hf x (hE hx)).mono hE).restrictScalars ℝ) h0

/-- The cover by windows, pathwise. -/
theorem tips_of_cover {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hη : IsGeneratingTrace w ζ η) (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) (hw0 : w 0 = 0)
    {κ : ℝ} {ι : Type*} [Countable ι] (a : ι → ℝ≥0) (X : ι → CPath)
    (hXlim : ∀ i, ∀ u : ℝ, 0 ≤ u → Tendsto
      (fun y : ℝ => fwdMapInv (drive κ canonBM (X i)) u (y * Complex.I)) (𝓝[>] 0)
      (𝓝 (trace (drive κ canonBM (X i)) u)))
    (hXtip : ∀ i, TipNull (drive κ canonBM (X i)))
    (hcover : ∀ t₁ : ℝ≥0, 0 < t₁ → (t₁ : ℝ≥0∞) < ζ → η t₁ ∈ H → ∃ i, a i < t₁ ∧
      ∀ t : ℝ≥0, a i + t ≤ t₁ → w (a i + t) - w (a i) = Real.sqrt κ * (X i).1 t) :
    Tips ζ η := by
  classical
  choose N hNm hN0 hNv hNH hNt using hXtip
  set S : ι → Set ℂ := fun i => if ((a i : ℝ≥0) : ℝ≥0∞) < ζ then
    fwdMapInv (fun s : ℝ => w s.toNNReal) (a i) '' (trace (drive κ canonBM (X i)) '' (Ioi 0 \ N i))
    else ∅ with hS
  have hS0 : ∀ i, volume (S i) = 0 := by
    intro i
    by_cases hai : ((a i : ℝ≥0) : ℝ≥0∞) < ζ
    · simp only [hS, hai, ↓reduceIte]
      obtain ⟨t₂, hat₂, ht₂ζ⟩ := exists_real_btwn_of_lt hai
      have hW' := continuous_frozenDrive_of_lt hw ht₂ζ
      have ht₂ : 0 ≤ t₂ := (NNReal.coe_nonneg _).trans hat₂.le
      have hW'0 : frozenDrive w t₂ 0 = 0 := by rw [frozenDrive_zero ht₂, hw0]
      rw [fwdMapInv_eq_of_eqOn (W := fun s : ℝ => w s.toNNReal) (W' := frozenDrive w t₂)
        (NNReal.coe_nonneg _) hat₂ (fun r hr => (frozenDrive_eq hr).symm)]
      refine null_image (differentiableOn_fwdMapInv hW' hW'0 (NNReal.coe_nonneg _)) ?_ (hNt i)
      rintro _ ⟨t, ht, rfl⟩
      exact hNH i t ht
    · simp only [hS, hai, ↓reduceIte, measure_empty]
  set E : Set ℝ := {t : ℝ | 0 ≤ t ∧ ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ ∧ η t.toNNReal ∉ H} with hE
  have hE0 : volume E = 0 := hη.volume_setOf_notMem_H hw hw0
  set M : Set ℝ := toMeasurable volume E ∪ ⋃ i, (fun t : ℝ => t - a i) ⁻¹' N i with hM
  have hMm : MeasurableSet M := (measurableSet_toMeasurable _ _).union
    (MeasurableSet.iUnion fun i => (measurable_id.sub_const _) (hNm i))
  have hM0 : volume M = 0 := by
    refine measure_union_null (by rwa [measure_toMeasurable]) (measure_iUnion_null fun i => ?_)
    have h := (measurePreserving_sub_right volume (a i : ℝ)).measure_preimage (hNm i).nullMeasurableSet
    rw [h]; exact hNv i
  have hint : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → (t : ℝ) ∉ M → η t ∈ H := by
    intro t ht htM
    by_contra h
    exact htM (Or.inl (subset_toMeasurable _ _ ⟨t.2, by simpa using ht, by simpa using h⟩))
  refine ⟨M, hMm, hM0, hint, measure_mono_null ?_ (measure_iUnion_null hS0)⟩
  rintro _ ⟨t₁, ⟨ht₁ζ, ht₁M⟩, rfl⟩
  have hzH1 := hint t₁ ht₁ζ ht₁M
  have ht₁pos : 0 < t₁ := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, hη.1] at hzH1
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hzH1)
  obtain ⟨i, hai, hid⟩ := hcover t₁ ht₁pos ht₁ζ hzH1
  have haiζ : ((a i : ℝ≥0) : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hai.le) ht₁ζ
  refine mem_iUnion.2 ⟨i, ?_⟩
  simp only [hS, haiζ, ↓reduceIte]
  obtain ⟨t₂, ht₁t₂, ht₂ζ⟩ := exists_real_btwn_of_lt ht₁ζ
  have ht₂ : 0 ≤ t₂ := (NNReal.coe_nonneg _).trans ht₁t₂.le
  set W' := frozenDrive w t₂ with hW'def
  have hW' : Continuous W' := continuous_frozenDrive_of_lt hw ht₂ζ
  have hW'0 : W' 0 = 0 := by rw [hW'def, frozenDrive_zero ht₂, hw0]
  have hL := hη.isLoewnerTraceLT ht₂ζ
  set A : ℝ := (a i : ℝ) with hA
  set u : ℝ := (t₁ : ℝ) - A with hu
  have hA0 : 0 ≤ A := NNReal.coe_nonneg _
  have hu0 : 0 < u := by rw [hu, hA]; exact sub_pos.2 (by exact_mod_cast hai)
  have hAu : A + u = t₁ := by rw [hu]; ring
  have hEq : EqOn (shiftDrive W' A) (drive κ canonBM (X i)) (Icc 0 u) := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have h1 : A + r ∈ Icc (0 : ℝ) t₂ := ⟨add_nonneg hA0 hr0, by linarith [hr.2]⟩
    have h2 : A ∈ Icc (0 : ℝ) t₂ := ⟨hA0, by linarith [hr.2]⟩
    have hle : a i + r.toNNReal ≤ t₁ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hr0]
      linarith [hr.2]
    simp only [shiftDrive, drive, canonBM]
    rw [hW'def, frozenDrive_eq h1, frozenDrive_eq h2, hA, toNNReal_coe_add hr0,
      Real.toNNReal_coe]
    exact hid _ hle
  have hD : Continuous (drive κ canonBM (X i)) := continuous_drive_path (X i).2
  have hS' : Continuous (shiftDrive W' A) := continuous_shiftDrive hW' A
  have hD0 : drive κ canonBM (X i) 0 = 0 := by
    rw [← hEq ⟨le_rfl, hu0.le⟩, RS.shiftDrive_zero]
  have htr : trace (shiftDrive W' A) u = trace (drive κ canonBM (X i)) u :=
    trace_congr_drive hS' (RS.shiftDrive_zero _ _) hD hD0 hu0.le hEq
  have hInv : EqOn (fwdMapInv (shiftDrive W' A) u) (fwdMapInv (drive κ canonBM (X i)) u) H :=
    RegCont.fwdMapInv_congr hS' (RS.shiftDrive_zero _ _) hD hD0 hEq ⟨hu0.le, le_rfl⟩
  have hlimS : Tendsto (fun y : ℝ => fwdMapInv (shiftDrive W' A) u (y * Complex.I)) (𝓝[>] 0)
      (𝓝 (trace (shiftDrive W' A) u)) := by
    rw [htr]
    refine (hXlim i u hu0.le).congr' (eventually_mem_nhdsWithin.mono fun y hy => ?_)
    exact (hInv (mul_I_mem_H hy)).symm
  have huN : u ∈ Ioi 0 \ N i := ⟨hu0, fun h => ht₁M (Or.inr (mem_iUnion.2 ⟨i, h⟩))⟩
  have hpH : trace (shiftDrive W' A) u ∈ H := by rw [htr]; exact hNH i u huN
  have h3 := (trace_add_of_tendsto_shift hW' hW'0 hA0 hu0.le hpH hlimS).2.2
  have h4 := hL.trace_eq hW' hW'0 (add_nonneg hA0 hu0.le) (by rw [hAu]; exact ht₁t₂)
  simp only [hAu, Real.toNNReal_coe] at h3 h4
  refine ⟨_, mem_image_of_mem _ huN, ?_⟩
  rw [fwdMapInv_eq_of_eqOn (W := fun s : ℝ => w s.toNNReal) (W' := W')
    (NNReal.coe_nonneg _) (lt_of_le_of_lt (by exact_mod_cast hai.le) ht₁t₂)
    (fun r hr => (frozenDrive_eq hr).symm), ← htr, ← h4]
  exact h3.symm

/-- **The tips of an evolution with forces.** -/
theorem ae_tips (hTip : TipStep.{0}) {κ : ℝ} (hκ : 4 < κ) {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η → Tips (ζ ω) η := by
  have hκ0 : 0 < κ := by linarith
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hloc := fun p : ℚ × ℕ =>
    exists_brownian_localization hκ0 hE ((p.1 : ℝ).toNNReal) (p.2 : ℝ≥0) (hδ p.2)
  choose X hXm μ hμprob hμBM hac hXeq using hloc
  have hgood : ∀ p : ℚ × ℕ, ∀ᵐ ω ∂P, (∀ u : ℝ, 0 ≤ u → Tendsto
        (fun y : ℝ => fwdMapInv (drive κ canonBM (X p ω)) u (y * Complex.I)) (𝓝[>] 0)
        (𝓝 (trace (drive κ canonBM (X p ω)) u))) ∧ TipNull (drive κ canonBM (X p ω)) := fun p => by
    have := hμprob p
    suffices key : ∀ᵐ f ∂μ p, (∀ u : ℝ, 0 ≤ u → Tendsto
        (fun y : ℝ => fwdMapInv (drive κ canonBM f) u (y * Complex.I)) (𝓝[>] 0)
        (𝓝 (trace (drive κ canonBM f) u))) ∧ TipNull (drive κ canonBM f) by
      exact ae_of_ae_map (hXm p).aemeasurable ((hac p).ae_le key)
    filter_upwards [ae_isGeneratingTrace_sleTrace (hμBM p) hκ0, hTip κ hκ _ (μ p) canonBM (hμBM p)] with f h1 h2
    refine ⟨fun u hu => ?_, h2⟩
    have := h1.2.2.1 u.toNNReal
    rwa [Real.coe_toNNReal _ hu] at this
  filter_upwards [ae_all_iff.2 hgood, ae_all_iff.2 hXeq, hE.ae_forall_ne_of_mem_H, hE.2.2.2.2] with ω hg hx hgap hp
    η hη
  have hw : ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := hp.2.2.2.1
  refine tips_of_cover hη hw hp.1 (κ := κ) (fun p : ℚ × ℕ => (p.1 : ℝ).toNNReal)
    (fun p => X p ω) (fun p => (hg p).1) (fun p => (hg p).2) ?_
  intro t₁ ht₁ ht₁ζ hzH
  obtain ⟨hgL, hgR⟩ := hgap η hη t₁ ht₁ζ hzH
  obtain ⟨ε, hε, hεgap⟩ := exists_gap_half_lt hw hp.2.2.2.2.1 hp.2.2.2.2.2.1 ht₁ζ
  have ht₁r : (0 : ℝ) < t₁ := by exact_mod_cast ht₁
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max ((t₁ : ℝ) - ε) 0 < t₁ from
    max_lt (by linarith) ht₁r)
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
  set a : ℝ≥0 := (q : ℝ).toNNReal with ha
  have haq : (a : ℝ) = q := Real.coe_toNNReal _ hq0.le
  have hat₁ : a < t₁ := by rw [← NNReal.coe_lt_coe, haq]; exact hq2
  have hevn : ∀ᶠ n : ℕ in atTop, ((∀ i, 1 / ((n : ℝ) + 1) < |W t₁ ω - VL i t₁ ω| / 2) ∧
      ∀ i, 1 / ((n : ℝ) + 1) < |W t₁ ω - VR i t₁ ω| / 2) ∧ t₁ - a ≤ (n : ℝ≥0) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ((Filter.eventually_all.2 fun i => h0.eventually (gt_mem_nhds ?_)).and
      (Filter.eventually_all.2 fun i => h0.eventually (gt_mem_nhds ?_))).and
      ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop (t₁ - a))
    · exact half_pos (abs_pos.2 (sub_ne_zero.2 (hgL i)))
    · exact half_pos (abs_pos.2 (sub_ne_zero.2 (hgR i)))
  obtain ⟨n, ⟨hnL, hnR⟩, hnT⟩ := hevn.exists
  refine ⟨(q, n), hat₁, fun t ht => ?_⟩
  have htn : t ≤ (n : ℝ≥0) := by
    refine le_trans ?_ hnT
    rw [le_tsub_iff_left hat₁.le]
    exact ht
  have htζ : ((a + t : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) ht₁ζ
  refine hx (q, n) t htn htζ fun s hs1 hs2 => ?_
  have hsd : dist s t₁ < ε := by
    rw [NNReal.dist_eq, abs_lt]
    have h1 : (a : ℝ) ≤ s := by exact_mod_cast hs1
    have h2 : (s : ℝ) ≤ t₁ := by exact_mod_cast hs2.trans ht
    constructor <;> [linarith [le_max_left ((t₁ : ℝ) - ε) 0]; linarith]
  obtain ⟨hL, hR⟩ := hεgap s hsd
  constructor
  · intro i
    rcases hL i with h | h
    · exact (hnL i).le.trans h.le
    · exact absurd h (hgL i)
  · intro i
    rcases hR i with h | h
    · exact (hnR i).le.trans h.le
    · exact absurd h (hgR i)

end IGBlueprint.Lib.N71_2Fin

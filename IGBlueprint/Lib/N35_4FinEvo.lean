import IGBlueprint.Lib.N35_4FinRnd
import IGBlueprint.Lib.ExtMillerWuEqv
import InteractingSLE.Spec.Dimension.Finite
import InteractingSLE.Spec.Ito.Measurability
import InteractingSLE.Spec.Ito.FiltrationBasic
import InteractingSLE.Foundations.Loewner.FiniteEndpointStatement

/-!
# Node 35.4: a finite-force evolution misses a fixed interior point

`ae_notMem`: for `0 < κ < 8` the generating trace of an integrated evolution misses a fixed point of
the half-plane, at all times up to the lifetime.  Before the lifetime: at the first visit `t₁` of `z`
the driver is away from the marks, so for a rational `a < t₁` close to `t₁` the driver after `a` is
an ordinary one under an equivalent measure under which it does not depend on the image of `z` at
the time `a`.  At the lifetime the tip is not in the half-plane.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_4FinEvo

open InteractingSLE InteractingSLE.Dimension QuantumZipper QuantumZipper.RS

/-- **First visit, pathwise.** If the generating trace visits the interior point `z` for the first
time at `t₁` and the driver after `a < t₁` is `√κ X` up to `t₁`, then the trace of `√κ X` visits the
image of `z` at the time `a`. -/
theorem mem_shifted {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hη : IsGeneratingTrace w ζ η) (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) (hw0 : w 0 = 0)
    {κ : ℝ} {a t₁ : ℝ≥0} {X : CPath} (hat : a < t₁) (ht₁ζ : (t₁ : ℝ≥0∞) < ζ)
    (hXlim : ∀ u : ℝ, 0 ≤ u → Tendsto
      (fun y : ℝ => fwdMapInv (drive κ canonBM X) u (y * Complex.I)) (𝓝[>] 0)
      (𝓝 (trace (drive κ canonBM X) u)))
    (hid : ∀ t : ℝ≥0, a + t ≤ t₁ → w (a + t) - w a = Real.sqrt κ * X.1 t)
    (hzH1 : η t₁ ∈ H) (hfirst : ∀ t : ℝ≥0, t < t₁ → η t ≠ η t₁) :
    fwdMap (Ito.rpath w) a (η t₁) ∈ H ∧
      fwdMap (Ito.rpath w) a (η t₁) ∈ trace (drive κ canonBM X) '' Ici 0 := by
  obtain ⟨t₂, ht₁t₂, ht₂ζ⟩ := exists_real_btwn_of_lt ht₁ζ
  have ht₂ : 0 ≤ t₂ := (NNReal.coe_nonneg _).trans ht₁t₂.le
  set W' := frozenDrive w t₂ with hW'def
  have hW' : Continuous W' := continuous_frozenDrive_of_lt hw ht₂ζ
  have hW'0 : W' 0 = 0 := by rw [hW'def, frozenDrive_zero ht₂, hw0]
  have hL := hη.isLoewnerTraceLT ht₂ζ
  set A : ℝ := (a : ℝ) with hA
  set u : ℝ := (t₁ : ℝ) - A with hu
  have hA0 : 0 ≤ A := NNReal.coe_nonneg _
  have hAt₁ : A < t₁ := by exact_mod_cast hat
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hAu : A + u = t₁ := by rw [hu]; ring
  have hAut₂ : A + u < t₂ := by rw [hAu]; exact ht₁t₂
  have hEq : EqOn (shiftDrive W' A) (drive κ canonBM X) (Icc 0 u) := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have h1 : A + r ∈ Icc (0 : ℝ) t₂ := ⟨add_nonneg hA0 hr0, by linarith [hr.2]⟩
    have h2 : A ∈ Icc (0 : ℝ) t₂ := ⟨hA0, by linarith [hr.2]⟩
    have hle : a + r.toNNReal ≤ t₁ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hr0]
      linarith [hr.2]
    simp only [shiftDrive, drive, canonBM]
    rw [hW'def, frozenDrive_eq h1, frozenDrive_eq h2, hA, toNNReal_coe_add hr0, Real.toNNReal_coe]
    exact hid _ hle
  have hD : Continuous (drive κ canonBM X) := continuous_drive_path X.2
  have hS' : Continuous (shiftDrive W' A) := continuous_shiftDrive hW' A
  have hD0 : drive κ canonBM X 0 = 0 := by
    rw [← hEq ⟨le_rfl, hu0⟩, RS.shiftDrive_zero]
  have htr : trace (shiftDrive W' A) u = trace (drive κ canonBM X) u :=
    trace_congr_drive hS' (RS.shiftDrive_zero _ _) hD hD0 hu0 hEq
  have hInv : EqOn (fwdMapInv (shiftDrive W' A) u) (fwdMapInv (drive κ canonBM X) u) H :=
    RegCont.fwdMapInv_congr hS' (RS.shiftDrive_zero _ _) hD hD0 hEq ⟨hu0, le_rfl⟩
  have hlimS : Tendsto (fun y : ℝ => fwdMapInv (shiftDrive W' A) u (y * Complex.I)) (𝓝[>] 0)
      (𝓝 (trace (shiftDrive W' A) u)) := by
    rw [htr]
    refine (hXlim u hu0).congr' (eventually_mem_nhdsWithin.mono fun y hy => ?_)
    exact (hInv (mul_I_mem_H hy)).symm
  have hq : (fun s : ℝ => η s.toNNReal) (A + u) ∈ H := by
    simp only [hAu, Real.toNNReal_coe]
    exact hzH1
  rcases hL.mem_image_or_mem_prefix hW' hW'0 hA0 hu0 hAut₂ hlimS hq with ⟨hpH, heq⟩ | hold
  · simp only [hAu, Real.toNNReal_coe] at heq
    have h1 : fwdMap (Ito.rpath w) a (η t₁) = trace (drive κ canonBM X) u := by
      rw [fwdMap_eq_of_eqOn (W := Ito.rpath w) (W' := W') hA0 (fun r hr =>
        (frozenDrive_eq ⟨hr.1, hr.2.trans (hAt₁.trans ht₁t₂).le⟩).symm), heq,
        fwdMap_fwdMapInv hW' hW'0 hA0 hpH, htr]
    rw [h1]
    exact ⟨htr ▸ hpH, u, hu0, rfl⟩
  · exfalso
    obtain ⟨r, hr, hrη⟩ := hold
    simp only [hAu, Real.toNNReal_coe] at hrη
    have hr' : r.toNNReal ≤ a := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]; exact hr.2
    exact hfirst _ (hr'.trans_lt hat) hrη

section Evo

variable {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- **One cut.** The driver after `a` is, under gaps, an ordinary one whose trace misses the image of
`z` at the time `a`. -/
theorem exists_cut (hκ : 0 < κ) (hκ8 : κ < 8)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) {z : ℂ} (hz : z ∈ H)
    (a T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : Ω → CPath, ∀ᵐ ω ∂P,
      (∀ u : ℝ, 0 ≤ u → Tendsto
        (fun y : ℝ => fwdMapInv (drive κ canonBM (X ω)) u (y * Complex.I)) (𝓝[>] 0)
        (𝓝 (trace (drive κ canonBM (X ω)) u))) ∧
      ((a : ℝ≥0∞) < ζ ω → fwdMap (Ito.rpath (W · ω)) a z ∈ H →
        fwdMap (Ito.rpath (W · ω)) a z ∉ trace (drive κ canonBM (X ω)) '' Ici 0) ∧
      ∀ t : ℝ≥0, t ≤ T → ((a + t : ℝ≥0) : ℝ≥0∞) < ζ ω →
        (∀ s : ℝ≥0, a ≤ s → s ≤ a + t →
          GapsGE δ (W s ω) (fun i => VL i s ω) (fun i => VR i s ω)) →
        W (a + t) ω - W a ω = Real.sqrt κ * (X ω).1 t := by
  have hE' := Ito.isIntegratedSLEEvolution_usualAugmentation hE
  obtain ⟨Q, X, hQ, hPQ, -, hX, hB, -, hind, hid⟩ :=
    ExtMillerWu.loc_equiv hκ hE' a T hδ
  -- a measurable set of good paths
  have hpath : ∀ᵐ ω ∂P, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := by
    filter_upwards [hE.2.2.2.2] with ω hp using hp.2.2.2.1
  set N : Set Ω := toMeasurable P {ω | ¬ ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω}}
    with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact hpath
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hG : MeasurableSet[usualAugmentation 𝓕 P 0] Nᶜ :=
    (Ito.measurableSet_usualAugmentation_of_null hNm hN0 0).compl
  have hGc : ∀ ω ∈ Nᶜ, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hZ := Ito.measurable_fwdMap_alive (z := z) hE'.2.1 hGc hG hz a
  set Z : Ω → ℂ := fun ω => if ω ∈ Ito.aliveSet W ζ Nᶜ z a then
    fwdMap (Ito.rpath (W · ω)) a z else 0 with hZdef
  have hmiss : ∀ᵐ ω ∂Q, Z ω ∈ H → Z ω ∉ trace (drive κ canonBM (X ω)) '' Ici 0 := N35_4FinRnd.ae_notMem_of_indep hκ hκ8 hX hB
    (hZ.mono ((usualAugmentation 𝓕 P).le a) le_rfl) fun E hE A hA => hind _ (hZ hE) A hA
  refine ⟨X, ?_⟩
  filter_upwards [hPQ.ae_le hmiss, hid, ae_trace_good_of_absolutelyContinuous hκ hκ8
    hX.aemeasurable hB (hPQ.map hX), measure_eq_zero_iff_ae_notMem.1 hN0] with ω h1 h2 h3 h4
  refine ⟨h3.1, fun ha hH => ?_, h2⟩
  have hal : ω ∈ Ito.aliveSet W ζ Nᶜ z a := by
    refine ⟨h4, ha, ?_⟩
    by_contra hno
    have h0 : fwdMap (Ito.rpath (W · ω)) a z = 0 := by
      unfold QuantumZipper.fwdMap
      exact dite_eq_right hno
    rw [h0] at hH
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hH)
  have hZω : Z ω = fwdMap (Ito.rpath (W · ω)) a z := by
    rw [hZdef]; exact ite_eq_left hal
  rw [← hZω] at hH ⊢
  exact h1 hH

/-- **A finite-force evolution misses a fixed interior point before its lifetime.** -/
theorem ae_notMem_lt (hκ : 0 < κ) (hκ8 : κ < 8)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → η t ≠ z := by
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hloc := fun p : ℚ × ℕ =>
    exists_cut hκ hκ8 hE hz ((p.1 : ℝ).toNNReal) (p.2 : ℝ≥0) (hδ p.2)
  choose X hX using hloc
  filter_upwards [ae_all_iff.2 hX, hE.ae_forall_ne_of_mem_H, hE.2.2.2.2] with ω hx hgap hp
    η hη t₀ ht₀ζ h0
  have hw : ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := hp.2.2.2.1
  -- the first visit
  have hηc : ContinuousOn η (Icc 0 t₀) :=
    hη.2.1.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans (le_of_lt ht₀ζ)
  have hKc : IsCompact (Icc 0 t₀ ∩ η ⁻¹' {z}) :=
    isCompact_Icc.of_isClosed_subset (hηc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨t₁, ⟨ht₁I, ht₁η⟩, ht₁min⟩ := hKc.exists_isLeast ⟨t₀, ⟨⟨zero_le, le_rfl⟩, h0⟩⟩
  have hz₁ : η t₁ = z := ht₁η
  have ht₁ζ : (t₁ : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht₁I.2) ht₀ζ
  have hzH1 : η t₁ ∈ H := hz₁ ▸ hz
  have ht₁ : 0 < t₁ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, hη.1] at hzH1
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hzH1)
  obtain ⟨hgL, hgR⟩ := hgap η hη t₁ ht₁ζ hzH1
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
  obtain ⟨hlim, hmiss, hid⟩ := hx (q, n)
  have haζ : (a : ℝ≥0∞) < ζ ω := (ENNReal.coe_lt_coe.2 hat₁).trans ht₁ζ
  have hvis := mem_shifted (κ := κ) (X := X (q, n) ω) hη hw hp.1 hat₁ ht₁ζ hlim (fun t ht => by
    have htn : t ≤ (n : ℝ≥0) := le_trans ((le_tsub_iff_left hat₁.le).2 ht) hnT
    refine hid t htn (lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) ht₁ζ) fun s hs1 hs2 => ?_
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
      · exact absurd h (hgR i)) hzH1 (fun t ht h => by
    have : t ∈ Icc 0 t₀ ∩ η ⁻¹' {z} := ⟨⟨zero_le, ht.le.trans ht₁I.2⟩, h.trans hz₁⟩
    exact absurd (ht₁min this) (not_le.2 ht))
  rw [hz₁] at hvis
  exact hmiss haζ hvis.1 hvis.2

/-- **A finite-force evolution misses a fixed interior point, up to and with its lifetime.** -/
theorem ae_notMem (hκ : 0 < κ) (hκ8 : κ < 8)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) {z : ℂ} (hz : z ∈ H)
    {γ : Ω → ℝ≥0 → ℂ} (hγ : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (γ ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → γ ω t ≠ z := by
  filter_upwards [ae_notMem_lt hκ hκ8 hE hz, hγ, hE.ae_notMem_H_of_isGeneratingTrace hκ hγ]
    with ω h1 h2 h3 t ht h
  rcases ht.lt_or_eq with h4 | h4
  · exact h1 _ h2 t h4 h
  · exact h3 t h4 (h ▸ hz)

end Evo

end IGBlueprint.Lib.N35_4FinEvo

import IGBlueprint.Lib.N4_5N
import IGBlueprint.Lib.N2_2Meas

/-!
# Node 42.1: what a record at a stop knows

`Knows P 𝓓 S 𝓜`: the σ-algebra `𝓜` contains the null sets, knows the time `S`, and knows every event
of the filtration `𝓓` at a deterministic time `d` on `{d < S}`. Then `𝓜` knows

* every event of `𝓓` at a stopping time `σ` on `{σ < S}` (`Knows.stop_lt`);
* the value at `S` of a continuous process read by `𝓓` before `S` (`Knows.stopVal`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5N

variable {Ω : Type} {𝓜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The σ-algebra `𝓜` contains the null sets, knows `S`, and knows `𝓓` strictly before `S`. -/
structure Knows (P : Measure Ω) (𝓓 : Filtration ℝ≥0 mΩ) (S : Ω → ℝ≥0∞) (𝓜 : MeasurableSpace Ω) :
    Prop where
  le : 𝓜 ≤ mΩ
  null : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[𝓜] N
  stop : Measurable[𝓜] S
  cut : ∀ (d : ℝ≥0) (E : Set Ω), MeasurableSet[𝓓 d] E → MeasurableSet[𝓜] (E ∩ {ω | (d : ℝ≥0∞) < S ω})

theorem null_measurable (hle : 𝓜 ≤ mΩ)
    (hnull : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[𝓜] N)
    {β : Type*} [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace β]
    [BorelSpace β] {f : Ω → β}
    (hf : Measurable[mΩ] f) (hg : AEStronglyMeasurable[𝓜] f P) : Measurable[𝓜] f := by
  obtain ⟨g, hg, hfg⟩ := hg
  exact measurable_of_ae_eq hle hnull hf hg.measurable hfg

theorem aesm_tendsto [IsFiniteMeasure P] (hle : 𝓜 ≤ mΩ) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable[𝓜] (f n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) : AEStronglyMeasurable[𝓜] g P :=
  N2_2Integrand.aesm_of_tendstoInMeasure hf
    (tendstoInMeasure_of_tendsto_ae (fun n => (hf n).mono hle) hlim)

namespace Knows

variable {𝓓 : Filtration ℝ≥0 mΩ} {S : Ω → ℝ≥0∞}

theorem gt (hK : Knows P 𝓓 S 𝓜) (d : ℝ≥0∞) : MeasurableSet[𝓜] {ω | d < S ω} :=
  hK.stop measurableSet_Ioi

/-- **Events at a stopping time are known on the event that it comes strictly before `S`.** -/
theorem stop_lt (hK : Knows P 𝓓 S 𝓜) {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime 𝓓 σ) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) : MeasurableSet[𝓜] (A ∩ {ω | σ ω < S ω}) := by
  have e : A ∩ {ω | σ ω < S ω} = ⋃ q : ℚ, (A ∩ {ω | σ ω ≤ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)}) ∩
      {ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < S ω} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h2
      exact ⟨q, ⟨h1, hq1.le⟩, hq2⟩
    · rintro ⟨q, ⟨h1, h2⟩, h3⟩
      exact ⟨h1, lt_of_le_of_lt h2 h3⟩
  rw [e]
  exact MeasurableSet.iUnion fun q => hK.cut _ _ (((hσ.measurableSet A).1 hA).2 _)

theorem stop_lt_real (hK : Knows P 𝓓 S 𝓜) {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime 𝓓 σ) {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable[hσ.measurableSpace] Y P) :
    AEStronglyMeasurable[𝓜] ({ω | σ ω < S ω}.indicator Y) P := by
  obtain ⟨g, hg, hYg⟩ := hY
  refine ⟨{ω | σ ω < S ω}.indicator g, ?_, ?_⟩
  · refine Measurable.stronglyMeasurable ?_
    intro s hs
    have h1 : MeasurableSet[𝓜] {ω | σ ω < S ω} := by
      have := hK.stop_lt hσ (A := univ) MeasurableSet.univ
      rwa [univ_inter] at this
    have h2 : MeasurableSet[𝓜] (g ⁻¹' s ∩ {ω | σ ω < S ω}) := hK.stop_lt hσ (hg.measurable hs)
    have e : {ω | σ ω < S ω}.indicator g ⁻¹' s =
        (g ⁻¹' s ∩ {ω | σ ω < S ω}) ∪ ({ω | σ ω < S ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ s}) := by
      ext ω
      by_cases hω : σ ω < S ω
      · simp [indicator, hω]
      · simp [indicator, hω]
    rw [e]
    exact h2.union (h1.compl.inter (@MeasurableSet.const Ω 𝓜 _))
  · filter_upwards [hYg] with ω hω
    by_cases h : ω ∈ {ω | σ ω < S ω}
    · rw [indicator_of_mem h, indicator_of_mem h, hω]
    · rw [indicator_of_notMem h, indicator_of_notMem h]

theorem cut_real (hK : Knows P 𝓓 S 𝓜) {d : ℝ≥0} {Y : Ω → ℝ} (hY : Measurable[𝓓 d] Y) :
    Measurable[𝓜] ({ω | (d : ℝ≥0∞) < S ω}.indicator Y) := by
  intro s hs
  have e : {ω | (d : ℝ≥0∞) < S ω}.indicator Y ⁻¹' s =
      (Y ⁻¹' s ∩ {ω | (d : ℝ≥0∞) < S ω}) ∪ ({ω | (d : ℝ≥0∞) < S ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ s}) := by
    ext ω
    by_cases hω : (d : ℝ≥0∞) < S ω
    · simp [indicator, hω]
    · simp [indicator, hω]
  rw [e]
  exact (hK.cut d _ (hY hs)).union ((hK.gt d).compl.inter (@MeasurableSet.const Ω 𝓜 _))

/-- The dyadic reading strictly before `S`. -/
theorem dyadic (hK : Knows P 𝓓 S 𝓜) {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ v, Measurable[𝓓 v] (Y v)) (m : ℕ) :
    Measurable[𝓜] fun ω => if 0 < S ω ∧ S ω < ⊤ then Y (ldy m (S ω).toNNReal) ω else 0 := by
  intro B hB
  have hEm : MeasurableSet[𝓜] {ω | 0 < S ω ∧ S ω < ⊤} := (hK.gt 0).inter (hK.stop measurableSet_Iio)
  have e : (fun ω => if 0 < S ω ∧ S ω < ⊤ then Y (ldy m (S ω).toNNReal) ω else 0) ⁻¹' B =
      (⋃ k : ℕ, ({ω | 0 < S ω ∧ S ω < ⊤} ∩ {ω | S ω ≤ (dy m (k + 1) : ℝ≥0∞)}) ∩
        (Y (dy m k) ⁻¹' B ∩ {ω | (dy m k : ℝ≥0∞) < S ω})) ∪
        ({ω | 0 < S ω ∧ S ω < ⊤}ᶜ ∩ {_ω | (0 : ℝ) ∈ B}) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    by_cases hω : 0 < S ω ∧ S ω < ⊤
    · simp only [hω, and_self, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]
      have hne : S ω ≠ ⊤ := hω.2.ne
      have hσ : 0 < (S ω).toNNReal := ENNReal.toNNReal_pos hω.1.ne' hne
      have hco : ((S ω).toNNReal : ℝ≥0∞) = S ω := ENNReal.coe_toNNReal hne
      obtain ⟨h1, h2⟩ := mem_ldy (m := m) hσ
      constructor
      · intro hB'
        refine ⟨⌈((S ω).toNNReal : ℝ) * 2 ^ m⌉₊ - 1, ?_, hB', ?_⟩
        · rw [← hco]; exact ENNReal.coe_le_coe.2 h2
        · rw [← hco]; exact ENNReal.coe_lt_coe.2 h1
      · rintro ⟨k, hk2, hk3, hk1⟩
        rw [← hco] at hk1 hk2
        rw [ldy_eq (ENNReal.coe_lt_coe.1 hk1) (ENNReal.coe_le_coe.1 hk2)]
        exact hk3
    · simp only [hω, ↓reduceIte, false_and, exists_false, false_or, not_false_eq_true, true_and]
  rw [e]
  refine MeasurableSet.union (MeasurableSet.iUnion fun k => ?_) ?_
  · exact (hEm.inter (hK.stop measurableSet_Iic)).inter (hK.cut _ _ (hY _ hB))
  · exact hEm.compl.inter (@MeasurableSet.const Ω 𝓜 _)

/-- The time `t` cut at `S`. -/
def _root_.IGBlueprint.Lib.N42_1Fin.cutT (t : ℝ≥0) (s : ℝ≥0∞) : ℝ≥0 := (min (t : ℝ≥0∞) s).toNNReal

/-- **The value at the stop of a continuous process read before the stop.** -/
theorem stopVal [IsFiniteMeasure P] (hK : Knows P 𝓓 S 𝓜) {Y Z : ℝ≥0 → Ω → ℝ} {c : ℝ}
    (hY : ∀ v, Measurable[𝓓 v] (Y v)) (hZc : ∀ᵐ ω ∂P, Continuous fun v => Z v ω)
    (hYZ : ∀ v : ℝ≥0, ∀ᵐ ω ∂P, (v : ℝ≥0∞) < S ω → Y v ω = Z v ω) (h0 : ∀ᵐ ω ∂P, Z 0 ω = c)
    (t : ℝ≥0) : AEStronglyMeasurable[𝓜] (fun ω => Z (cutT t (S ω)) ω) P := by
  -- the reading on `{t < S}`, on `{0 < S ≤ t}` and on `{S = 0}`
  have hle : MeasurableSet[𝓜] {ω | S ω ≤ t} := hK.stop measurableSet_Iic
  have h00 : MeasurableSet[𝓜] {ω | S ω = 0} := hK.stop (measurableSet_singleton 0)
  set f : ℕ → Ω → ℝ := fun m ω => {ω | (t : ℝ≥0∞) < S ω}.indicator (Y t) ω +
    ({ω | S ω ≤ t}.indicator (fun ω => if 0 < S ω ∧ S ω < ⊤ then Y (ldy m (S ω).toNNReal) ω else 0) ω +
      {ω | S ω = 0}.indicator (fun _ => c) ω) with hf
  have hfm : ∀ m, Measurable[𝓜] (f m) := fun m =>
    (hK.cut_real (hY t)).add (((hK.dyadic hY m).indicator hle).add
      ((@measurable_const ℝ Ω _ 𝓜 c).indicator h00))
  refine aesm_tendsto hK.le (fun m => (hfm m).stronglyMeasurable.aestronglyMeasurable) ?_
  have hYd := ae_all_iff.2 fun m : ℕ => ae_all_iff.2 fun k : ℕ => hYZ (dy m k)
  filter_upwards [hZc, hYZ t, hYd, h0] with ω h1 h2 h2' h3
  by_cases ht : (t : ℝ≥0∞) < S ω
  · have e1 : cutT t (S ω) = t := by simp [cutT, min_eq_left ht.le]
    have e2 : ∀ m, f m ω = Z t ω := fun m => by
      have h4 : ¬ S ω ≤ t := not_le.2 ht
      have h5 : S ω ≠ 0 := (lt_of_le_of_lt zero_le ht).ne'
      simp [hf, indicator, ht, h4, h5, h2 ht]
    simp only [e1, e2]
    exact tendsto_const_nhds
  · have hle' : S ω ≤ t := not_lt.1 ht
    have hne : S ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle'
    have e1 : cutT t (S ω) = (S ω).toNNReal := by simp [cutT, min_eq_right hle']
    rw [e1]
    by_cases h5 : S ω = 0
    · have e2 : ∀ m, f m ω = c := fun m => by
        simp [hf, indicator, h5]
      simp only [e2, h5, ENNReal.toNNReal_zero, h3]
      exact tendsto_const_nhds
    · have hpos : 0 < S ω := pos_iff_ne_zero.2 h5
      have hσ : 0 < (S ω).toNNReal := ENNReal.toNNReal_pos h5 hne
      have hco : ((S ω).toNNReal : ℝ≥0∞) = S ω := ENNReal.coe_toNNReal hne
      have e2 : ∀ m, f m ω = Z (ldy m (S ω).toNNReal) ω := fun m => by
        have h6 : ((ldy m (S ω).toNNReal : ℝ≥0) : ℝ≥0∞) < S ω := by
          rw [← hco]; exact ENNReal.coe_lt_coe.2 (ldy_lt (by rw [ENNReal.toNNReal_coe]; exact hσ))
        simp [hf, indicator, ht, hle', h5, hpos, lt_top_iff_ne_top.2 hne]
        exact h2' m _ h6
      simp only [e2]
      have h7 : Tendsto (fun m => ldy m (S ω).toNNReal) atTop (𝓝 (S ω).toNNReal) := by
        rw [← NNReal.tendsto_coe]
        have h8 : Tendsto (fun m : ℕ => ((S ω).toNNReal : ℝ) - 1 / 2 ^ m) atTop (𝓝 ((S ω).toNNReal : ℝ)) := by
          simpa using tendsto_inv_two_pow.const_sub ((S ω).toNNReal : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h8 tendsto_const_nhds (fun m => ?_) fun m => ?_
        · have := le_ldy_add (m := m) hσ
          have h9 : ((S ω).toNNReal : ℝ) ≤ (ldy m (S ω).toNNReal : ℝ) + 1 / 2 ^ m := by exact_mod_cast this
          simp only
          linarith
        · exact_mod_cast (ldy_lt (m := m) hσ).le
      exact (h1.tendsto _).comp h7

end Knows

end IGBlueprint.Lib.N42_1Fin

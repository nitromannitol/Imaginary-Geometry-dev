import IGBlueprint.Lib.N78_MsePts
import Mathlib.Probability.Martingale.Convergence

/-!
# Node 78.1, the Markov step: two general facts on filtrations

`first_time`: if `W (E ∩ G) ≤ a W G` for each event `G ⊆ P r` of the time `r`, then the same for the union of countably many `P r`: take the first of finitely
many times. `levy_zero`: Lévy's upward theorem in the form which is used here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mse

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω}

/-- **The first of the times.** -/
theorem first_time {𝓕 : Filtration ℝ≥0 mΩ} {E : Set Ω} {P : ℝ≥0 → Set Ω}
    (hP : ∀ r, MeasurableSet[𝓕 r] (P r)) {a : ℝ≥0∞} (h : ∀ r (G : Set Ω), MeasurableSet[𝓕 r] G → G ⊆ P r → W (E ∩ G) ≤ a * W G) (q : ℕ → ℝ≥0) :
    W (E ∩ ⋃ n, P (q n)) ≤ a * W (⋃ n, P (q n)) := by
  have fin : ∀ s : Finset ℝ≥0, W (E ∩ ⋃ r ∈ s, P r) ≤ a * W (⋃ r ∈ s, P r) := fun s => by
    let G : ℝ≥0 → Set Ω := fun r => P r \ ⋃ u ∈ s.filter (· < r), P u
    have hG : ∀ r, MeasurableSet[𝓕 r] (G r) := fun r => by
      refine (hP r).diff (Finset.measurableSet_biUnion _ fun u hu => ?_)
      exact 𝓕.mono (Finset.mem_filter.1 hu).2.le _ (hP u)
    have hU : ⋃ r ∈ s, P r = ⋃ r ∈ s, G r := by
      refine Subset.antisymm (fun ω hω => ?_) (iUnion₂_mono fun r _ => sdiff_subset)
      obtain ⟨r, hr, hω⟩ := mem_iUnion₂.1 hω
      classical
      have hne : (s.filter fun r => ω ∈ P r).Nonempty := ⟨r, Finset.mem_filter.2 ⟨hr, hω⟩⟩
      set u := (s.filter fun r => ω ∈ P r).min' hne with hu
      have h1 := Finset.mem_filter.1 ((s.filter fun r => ω ∈ P r).min'_mem hne)
      refine mem_iUnion₂.2 ⟨u, h1.1, h1.2, fun h2 => ?_⟩
      obtain ⟨v, hv, h3⟩ := mem_iUnion₂.1 h2
      have h4 := Finset.mem_filter.1 hv
      exact absurd ((s.filter fun r => ω ∈ P r).min'_le v (Finset.mem_filter.2 ⟨h4.1, h3⟩)) (not_le.2 h4.2)
    have hdis : (s : Set ℝ≥0).PairwiseDisjoint G := by
      intro u hu v hv huv
      refine disjoint_left.2 fun ω h1 h2 => ?_
      rcases lt_or_gt_of_ne huv with h3 | h3
      · exact h2.2 (mem_iUnion₂.2 ⟨u, Finset.mem_filter.2 ⟨hu, h3⟩, h1.1⟩)
      · exact h1.2 (mem_iUnion₂.2 ⟨v, Finset.mem_filter.2 ⟨hv, h3⟩, h2.1⟩)
    rw [hU, inter_iUnion₂, measure_biUnion_finset hdis fun r _ => 𝓕.le r _ (hG r), Finset.mul_sum]
    exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun r _ => h r _ (hG r) sdiff_subset)
  let s : ℕ → Finset ℝ≥0 := fun N => (Finset.range N).image q
  have hs : ⋃ n, P (q n) = ⋃ N, ⋃ r ∈ s N, P r := by
    ext ω
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, h⟩
      exact ⟨n + 1, q n, Finset.mem_image_of_mem q (Finset.mem_range.2 (Nat.lt_succ_self n)), h⟩
    · rintro ⟨N, r, hr, h⟩
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hr
      exact ⟨n, h⟩
  have hmono : Monotone fun N => ⋃ r ∈ s N, P r := fun M N hMN =>
    biUnion_subset_biUnion_left fun r hr => Finset.image_subset_image (Finset.range_mono hMN) hr
  rw [hs, inter_iUnion]
  have hmono' : Monotone fun N => E ∩ ⋃ r ∈ s N, P r := fun M N hMN => inter_subset_inter_right E (hmono hMN)
  have l1 := tendsto_measure_iUnion_atTop (μ := W) hmono'
  have l2 := tendsto_measure_iUnion_atTop (μ := W) hmono
  refine le_of_tendsto' l1 fun N => (fin (s N)).trans (mul_le_mul_right (measure_mono (subset_iUnion (fun N => ⋃ r ∈ s N, P r) N)) a)

/-- **Lévy's theorem**: an event `B` of the limit on which the event `E` has at most the share `a < 1` at each stage has no common part with `E`. -/
theorem levy_zero [IsProbabilityMeasure W] {𝓖 : Filtration ℕ mΩ} {E B : Set Ω} (hE : MeasurableSet[⨆ n, 𝓖 n] E) (hB : MeasurableSet[⨆ n, 𝓖 n] B)
    {a : ℝ} (ha : a < 1) (ha0 : 0 ≤ a) (h : ∀ n (G : Set Ω), MeasurableSet[𝓖 n] G → W (E ∩ (G ∩ B)) ≤ ENNReal.ofReal a * W (G ∩ B)) : W (E ∩ B) = 0 := by
  have hle : (⨆ n, 𝓖 n) ≤ mΩ := iSup_le fun n => 𝓖.le n
  have mE := hle _ hE
  have mB := hle _ hB
  let φ : Ω → ℝ := (E ∩ B).indicator 1 - a • B.indicator 1
  have i1 : Integrable ((E ∩ B).indicator (1 : Ω → ℝ)) W := (integrable_const (1 : ℝ)).indicator (mE.inter mB)
  have i2 : Integrable (B.indicator (1 : Ω → ℝ)) W := (integrable_const (1 : ℝ)).indicator mB
  have iφ : Integrable φ W := i1.sub (i2.smul a)
  have hφm : StronglyMeasurable[⨆ n, 𝓖 n] φ := by
    refine StronglyMeasurable.sub ?_ (StronglyMeasurable.const_smul ?_ a)
    · exact (stronglyMeasurable_const (β := ℝ)).indicator (hE.inter hB)
    · exact (stronglyMeasurable_const (β := ℝ)).indicator hB
  have hint : ∀ n (G : Set Ω), MeasurableSet[𝓖 n] G → ∫ ω in G, φ ω ∂W ≤ 0 := fun n G hG => by
    have mG := 𝓖.le n _ hG
    have e1 : ∫ ω in G, (E ∩ B).indicator (1 : Ω → ℝ) ω ∂W = W.real (E ∩ (G ∩ B)) := by
      rw [setIntegral_indicator (mE.inter mB)]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      congr 1; ext ω; simp only [mem_inter_iff]; tauto
    have e2 : ∫ ω in G, B.indicator (1 : Ω → ℝ) ω ∂W = W.real (G ∩ B) := by
      rw [setIntegral_indicator mB]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    have e3 : ∫ ω in G, φ ω ∂W = W.real (E ∩ (G ∩ B)) - a * W.real (G ∩ B) := by
      rw [← e1, ← e2, ← integral_const_mul]
      exact integral_sub i1.integrableOn (i2.smul a).integrableOn
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top W _)) (h n G hG)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0] at h2
    rw [e3]
    exact sub_nonpos.2 h2
  have hc : ∀ n, ∀ᵐ ω ∂W, (W[φ | 𝓖 n]) ω ≤ 0 := fun n => by
    have hsm : StronglyMeasurable[𝓖 n] (W[φ | 𝓖 n]) := stronglyMeasurable_condExp
    have mG : MeasurableSet[𝓖 n] {ω | 0 < (W[φ | 𝓖 n]) ω} := hsm.measurable measurableSet_Ioi
    have h1 : ∫ ω in {ω | 0 < (W[φ | 𝓖 n]) ω}, (W[φ | 𝓖 n]) ω ∂W ≤ 0 := by
      rw [setIntegral_condExp (𝓖.le n) iφ mG]; exact hint n _ mG
    have h2 : W {ω | 0 < (W[φ | 𝓖 n]) ω} = 0 := by
      by_contra hne
      have h3 := (setIntegral_pos_iff_support_of_nonneg_ae (μ := W) (f := W[φ | 𝓖 n]) (s := {ω | 0 < (W[φ | 𝓖 n]) ω})
        ((ae_restrict_mem (𝓖.le n _ mG)).mono fun ω h => (show 0 < (W[φ | 𝓖 n]) ω from h).le) integrable_condExp.integrableOn).2 (by
          refine lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono fun ω h => ⟨?_, h⟩)
          exact (show 0 < (W[φ | 𝓖 n]) ω from h).ne')
      exact absurd h1 (not_le.2 h3)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with ω h3
    exact not_lt.1 h3
  have hlim := iφ.tendsto_ae_condExp hφm
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hlim, ae_all_iff.2 hc] with ω h1 h2 h3
  have h4 : φ ω ≤ 0 := le_of_tendsto' h1 h2
  have h5 : φ ω = 1 - a := by
    show (E ∩ B).indicator (1 : Ω → ℝ) ω - a • B.indicator (1 : Ω → ℝ) ω = 1 - a
    rw [indicator_of_mem h3, indicator_of_mem h3.2]
    simp
  linarith

end IGBlueprint.Lib.N78_Mse

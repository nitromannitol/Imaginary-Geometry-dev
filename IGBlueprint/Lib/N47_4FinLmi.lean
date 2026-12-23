import IGBlueprint.Lib.N47_4FinLoz

/-!
# Node 47.4: the characters of the limit

`Sel.limit`: characters which are known at the records pass to the limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace Y] [BorelSpace Y] {P : Measure Ω}
  {h : Ω → HField} {m : ℂ → ℝ} {A : ℕ → Set Ω} {ρ : ℕ → Ω → X} {O : X → Set ℂ} {N : ℕ → ℕ → Set Ω} {Z : Ω → Y} {OZ : Ω → Set ℂ} {y : X → Y}

omit [BorelSpace Y] in
/-- With large probability a good record is among the first ones. -/
theorem Sel.exists_num [IsProbabilityMeasure P] (S : Sel P h m A ρ O N Z OZ y) :
    ∃ n : ℕ → ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ j < n k, ω ∈ N k j := by
  obtain ⟨ε, hε, hs⟩ := ENNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero ℕ
  let U : ℕ → ℕ → Set Ω := fun k n => (⋃ j : Fin n, N k j)ᶜ
  have hU : ∀ k n, NullMeasurableSet (U k n) P := fun k n => (NullMeasurableSet.iUnion fun j : Fin n => S.nullN k j).compl
  have hz : ∀ k, P (⋂ n, U k n) = 0 := fun k => by
    refine measure_mono_null (t := {ω | ¬ ∀ k, ∃ j, ω ∈ N k j}) (fun ω hω hh => ?_) (ae_iff.1 S.late)
    obtain ⟨j, hj⟩ := hh k
    exact mem_iInter.1 hω (j + 1) (mem_iUnion.2 ⟨⟨j, Nat.lt_succ_self j⟩, hj⟩)
  have h1 : ∀ k, ∃ n, P (U k n) < ε k := fun k => by
    have h2 := tendsto_measure_iInter_atTop (μ := P) (s := U k) (hU k) (fun a b hab => compl_subset_compl.2 (iUnion_subset fun j =>
      subset_iUnion_of_subset ⟨j, j.2.trans_le hab⟩ subset_rfl)) ⟨0, measure_ne_top _ _⟩
    rw [hz k] at h2
    exact (h2.eventually_lt_const (ENNReal.coe_pos.2 (hε k))).exists
  choose n hn using h1
  refine ⟨n, (ae_eventually_notMem (μ := P) (s := fun k => U k (n k)) ?_).mono fun ω hω => hω.mono fun k hk => ?_⟩
  · exact ne_top_of_le_ne_top (hs.trans ENNReal.one_lt_top).ne (ENNReal.tsum_le_tsum fun k => (hn k).le)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (not_notMem.1 hk)
    exact ⟨j, j.2, hj⟩

/-- The value at the chosen record. -/
def Pk (A : ℕ → Set Ω) (ρ : ℕ → Ω → X) (O : X → Set ℂ) (N : ℕ → ℕ → Set Ω) (Z : Ω → Y) (φ : HTest) (C : Set Y) (F : ℕ → Ω → ℂ) (n : ℕ → ℕ) (k : ℕ) (ω : Ω) : ℂ :=
  ∑ j ∈ Finset.range (n k), (Saf (A j) (ρ j) O φ ∩ (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C)).indicator (F j) ω

omit mΩ [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace Y] [BorelSpace Y] in
theorem pk_eq {φ : HTest} {C : Set Y} {F : ℕ → Ω → ℂ} {n : ℕ → ℕ} {k j : ℕ} {ω : Ω} (hj : j < n k) (h1 : ω ∈ Lrg ρ O N k (n k) j) :
    Pk A ρ O N Z φ C F n k ω = (Saf (A j) (ρ j) O φ ∩ (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C)).indicator (F j) ω := by
  refine Finset.sum_eq_single j (fun i hi hij => indicator_of_notMem (fun h2 => hij ?_) _) fun h2 => absurd (Finset.mem_range.2 hj) h2
  exact fst_unique (Finset.mem_range.1 hi) hj h2.2.1 h1

omit mΩ [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace Y] [BorelSpace Y] in
theorem pk_le {φ : HTest} {C : Set Y} {F : ℕ → Ω → ℂ} {n : ℕ → ℕ} {k : ℕ} {ω : Ω} (hF : ∀ j, ω ∈ Saf (A j) (ρ j) O φ → ‖F j ω‖ ≤ 1) :
    ‖Pk A ρ O N Z φ C F n k ω‖ ≤ 1 := by
  by_cases h1 : ∃ j < n k, ω ∈ Lrg ρ O N k (n k) j
  · obtain ⟨j, hj, h2⟩ := h1
    rw [pk_eq hj h2]
    by_cases h3 : ω ∈ Saf (A j) (ρ j) O φ ∩ (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C)
    · rw [indicator_of_mem h3]; exact hF j h3.1
    · rw [indicator_of_notMem h3, norm_zero]; exact zero_le_one
  · have : Pk A ρ O N Z φ C F n k ω = 0 := Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun h2 => h1 ⟨j, Finset.mem_range.1 hj, h2.2.1⟩) _
    rw [this, norm_zero]; exact zero_le_one

omit [BorelSpace Y] in
/-- **The values at the chosen records converge.** -/
theorem Sel.pk_lim [IsProbabilityMeasure P] (S : Sel P h m A ρ O N Z OZ y) {n : ℕ → ℕ} (hn : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ j < n k, ω ∈ N k j) (φ : HTest) (C : Set Y)
    {F : ℕ → Ω → ℂ} {Ψ : Ω → ℂ}
    (hF : ∀ᵐ ω ∂P, ω ∈ Sz OZ φ → ∀ s : ℕ → ℕ, (∀ᶠ k in atTop, ω ∈ N k (s k)) → Tendsto (fun k => F (s k) ω) atTop (𝓝 (Ψ ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun k => Pk A ρ O N Z φ C F n k ω) atTop (𝓝 ((Sz OZ φ ∩ Z ⁻¹' C).indicator Ψ ω)) := by
  classical
  filter_upwards [hn, S.nest, S.inZ, S.lim, hF] with ω a1 a2 a3 a4 a5
  have h1 : ∀ k, ∃ j, (∃ j < n k, ω ∈ N k j) → j < n k ∧ ω ∈ Lrg ρ O N k (n k) j := fun k => by
    by_cases h2 : ∃ j < n k, ω ∈ N k j
    · obtain ⟨j, h3, h4⟩ := fst_exists (a2 k) h2; exact ⟨j, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h h2⟩
  choose s hs using h1
  have h2 : ∀ᶠ k in atTop, s k < n k ∧ ω ∈ Lrg ρ O N k (n k) (s k) := a1.mono hs
  have h3 : ∀ᶠ k in atTop, ω ∈ N k (s k) := h2.mono fun k h => h.2.1
  obtain ⟨-, h4⟩ := a4 s h3
  by_cases h5 : ω ∈ Sz OZ φ ∩ Z ⁻¹' C
  · rw [indicator_of_mem h5]
    refine (a5 h5.1 s h3).congr' ?_
    filter_upwards [h2, h3, h4 _ h5.1 φ.hasCompactSupport.isCompact] with k b1 b2 b3
    rw [pk_eq b1.1 b1.2]
    have h6 : ω ∈ Saf (A (s k)) (ρ (s k)) O φ ∩ (Lrg ρ O N k (n k) (s k) ∩ Z ⁻¹' C) := ⟨⟨S.sub k _ b2, b3⟩, b1.2, h5.2⟩
    exact (indicator_of_mem h6 (F (s k))).symm
  · rw [indicator_of_notMem h5]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h2, h3] with k b1 b2
    rw [pk_eq b1.1 b1.2]
    have h6 : ω ∉ Saf (A (s k)) (ρ (s k)) O φ ∩ (Lrg ρ O N k (n k) (s k) ∩ Z ⁻¹' C) := fun h6 => h5 ⟨fun z hz => a3 k _ b2 (h6.1.2 hz), h6.2.2⟩
    exact (indicator_of_notMem h6 (F (s k))).symm

/-- **The characters pass to the limit.** -/
theorem Sel.limit [IsProbabilityMeasure P] (S : Sel P h m A ρ O N Z OZ y) (hh : Measurable h) {φ : HTest} {c : ℕ → X → ℂ} {Ψ : Ω → ℂ}
    (hSn : ∀ j, NullMeasurableSet (Saf (A j) (ρ j) O φ) P) (hSz : NullMeasurableSet (Sz OZ φ) P)
    (hcm : ∀ j, AEMeasurable (fun ω => c j (ρ j ω)) (P.restrict (A j)))
    (hint : ∀ j, ∀ E : Set Ω, Loc P h m (A j) (ρ j) O E → NullMeasurableSet E P →
      ∫ ω in Saf (A j) (ρ j) O φ ∩ E, cis (h ω φ) ∂P = ∫ ω in Saf (A j) (ρ j) O φ ∩ E, c j (ρ j ω) ∂P)
    (hbd : ∀ᵐ ω ∂P, ∀ j, ω ∈ Saf (A j) (ρ j) O φ → ‖c j (ρ j ω)‖ ≤ 1)
    (hlim : ∀ᵐ ω ∂P, ω ∈ Sz OZ φ → ∀ s : ℕ → ℕ, (∀ᶠ k in atTop, ω ∈ N k (s k)) → Tendsto (fun k => c (s k) (ρ (s k) ω)) atTop (𝓝 (Ψ ω)))
    {C : Set Y} (hC : MeasurableSet C) :
    AEStronglyMeasurable ((Sz OZ φ ∩ Z ⁻¹' C).indicator Ψ) P ∧ ∫ ω in Sz OZ φ ∩ Z ⁻¹' C, cis (h ω φ) ∂P = ∫ ω in Sz OZ φ ∩ Z ⁻¹' C, Ψ ω ∂P := by
  obtain ⟨n, hn⟩ := S.exists_num
  have hcis : Measurable fun ω => cis (h ω φ) := measurable_cis.comp ((LQGMetric.measurable_distOn_apply φ).comp hh)
  have hZC : NullMeasurableSet (Z ⁻¹' C) P := S.mZ.nullMeasurableSet_preimage hC
  have hE : ∀ k j, NullMeasurableSet (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C) P := fun k j => (S.fst_null _ _ _).inter hZC
  have hT : ∀ k j, NullMeasurableSet (Saf (A j) (ρ j) O φ ∩ (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C)) P := fun k j => (hSn j).inter (hE k j)
  have hSC : NullMeasurableSet (Sz OZ φ ∩ Z ⁻¹' C) P := hSz.inter hZC
  have m1 : ∀ k j, AEStronglyMeasurable ((Saf (A j) (ρ j) O φ ∩ (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C)).indicator fun ω => cis (h ω φ)) P := fun k j =>
    hcis.aestronglyMeasurable.indicator₀ (hT k j)
  have m2 : ∀ k j, AEStronglyMeasurable ((Saf (A j) (ρ j) O φ ∩ (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C)).indicator fun ω => c j (ρ j ω)) P := fun k j =>
    (aestronglyMeasurable_indicator_iff₀ (hT k j)).2 ((hcm j).aestronglyMeasurable.mono_measure (Measure.restrict_mono_set _ fun ω a => a.1.1))
  let f := Pk A ρ O N Z φ C (fun _ ω => cis (h ω φ)) n
  let g := Pk A ρ O N Z φ C (fun j ω => c j (ρ j ω)) n
  have mf : ∀ k, AEStronglyMeasurable (f k) P := fun k => by
    have := Finset.aestronglyMeasurable_sum (Finset.range (n k)) fun j _ => m1 k j
    exact this.congr (ae_of_all _ fun ω => by simp only [Finset.sum_apply]; rfl)
  have mg : ∀ k, AEStronglyMeasurable (g k) P := fun k => by
    have := Finset.aestronglyMeasurable_sum (Finset.range (n k)) fun j _ => m2 k j
    exact this.congr (ae_of_all _ fun ω => by simp only [Finset.sum_apply]; rfl)
  have lf := S.pk_lim hn φ C (F := fun _ ω => cis (h ω φ)) (Ψ := fun ω => cis (h ω φ)) (ae_of_all _ fun ω _ s _ => tendsto_const_nhds)
  have lg := S.pk_lim hn φ C (F := fun j ω => c j (ρ j ω)) hlim
  have hb1 : ∀ k j, ∀ᵐ ω ∂P, ‖(Saf (A j) (ρ j) O φ ∩ (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C)).indicator (fun ω => c j (ρ j ω)) ω‖ ≤ 1 := fun k j => by
    filter_upwards [hbd] with ω a
    by_cases h3 : ω ∈ Saf (A j) (ρ j) O φ ∩ (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C)
    · rw [indicator_of_mem h3]; exact a j h3.1
    · rw [indicator_of_notMem h3, norm_zero]; exact zero_le_one
  have hb2 : ∀ k j, ∀ ω, ‖(Saf (A j) (ρ j) O φ ∩ (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C)).indicator (fun ω => cis (h ω φ)) ω‖ ≤ 1 := fun k j ω => by
    by_cases h3 : ω ∈ Saf (A j) (ρ j) O φ ∩ (Lrg ρ O N k (n k) j ∩ Z ⁻¹' C)
    · rw [indicator_of_mem h3]; exact (norm_cis _).le
    · rw [indicator_of_notMem h3, norm_zero]; exact zero_le_one
  have hfg : ∀ k, ∫ ω, f k ω ∂P = ∫ ω, g k ω ∂P := fun k => by
    show ∫ ω, ∑ j ∈ Finset.range (n k), _ ∂P = ∫ ω, ∑ j ∈ Finset.range (n k), _ ∂P
    rw [integral_finsetSum _ fun j _ => Integrable.of_bound (m1 k j) 1 (ae_of_all _ (hb2 k j)),
      integral_finsetSum _ fun j _ => Integrable.of_bound (m2 k j) 1 (hb1 k j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator₀ (hT k j), integral_indicator₀ (hT k j)]
    exact hint j _ (S.fst_locZ k (n k) j hC) (hE k j)
  have L1 := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) mf (integrable_const _)
    (fun k => ae_of_all _ fun ω => pk_le fun j _ => (norm_cis _).le) lf
  have L2 := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) mg (integrable_const _)
    (fun k => hbd.mono fun ω a => pk_le a) lg
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop mg lg, ?_⟩
  rw [← integral_indicator₀ hSC, ← integral_indicator₀ hSC]
  exact tendsto_nhds_unique L1 (L2.congr fun k => (hfg k).symm)

end IGBlueprint.Lib.N47_4Fin

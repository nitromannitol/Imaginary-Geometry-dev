import IGBlueprint.Lib.N76_5Totals

/-! The disk law puts finite mass on beads with a long shore: otherwise arbitrarily many such beads
would be born before time one, whose shore lengths would add to infinity. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.N765

theorem poisson_Iic_eq (r : ℝ≥0) (K : ℕ) :
    poissonMeasure r (Iic K) =
      ∑ k ∈ Finset.range (K + 1), poissonMeasure r {k} := by
  have : (Iic K : Set ℕ) = ↑(Finset.range (K + 1)) := by
    ext k; simp [Nat.lt_succ_iff]
  rw [this, ← sum_measure_singleton]

theorem tendsto_poisson_Iic (K : ℕ) :
    Tendsto (fun x : ℝ => (poissonMeasure x.toNNReal).real (Iic K)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range (K + 1),
      x ^ k * Real.exp (-x) / (k.factorial : ℝ)) atTop (𝓝 (∑ _k ∈ Finset.range (K + 1), (0 : ℝ))) :=
    tendsto_finsetSum _ fun k _ => by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const (k.factorial : ℝ)
      rwa [zero_div] at this
  rw [Finset.sum_const_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have e : (poissonMeasure x.toNNReal).real (Iic K) =
      ∑ k ∈ Finset.range (K + 1), (poissonMeasure x.toNNReal).real {k} := by
    have : (Iic K : Set ℕ) = ↑(Finset.range (K + 1)) := by
      ext k; simp [Nat.lt_succ_iff]
    rw [this, sum_measureReal_singleton]
  rw [e]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal x hx]
  ring

/-- The shore totals of a wedge with bead densities are finite. -/
theorem ae_sideMass_lt_top {γ : ℝ} {P : Measure BeadSequence} {q : ℝ → ℝ × ℝ → ℝ}
    (hq : hasBeadDensities γ P q) (s : Side) :
    ∀ᵐ D ∂P, sideMass γ D s (Ioo 0 1) ≠ ⊤ := by
  have h1 := hq.2.1 1 one_pos
  set Z : Set (ℝ × ℝ) := if s = .left then {0} ×ˢ univ else univ ×ˢ {0} with hZ
  have hZm : MeasurableSet Z := by
    rw [hZ]; split_ifs
    · exact (measurableSet_singleton _).prod .univ
    · exact MeasurableSet.univ.prod (measurableSet_singleton _)
  have hZ0 : volume Z = 0 := by
    rw [hZ, Measure.volume_eq_prod]
    split_ifs <;> rw [Measure.prod_prod] <;> simp
  have h2 : weight volume (q 1) Z = 0 :=
    withDensity_absolutelyContinuous _ _ hZ0
  rw [← h1.2, Measure.map_apply_of_aemeasurable h1.1 hZm] at h2
  refine (measure_eq_zero_iff_ae_notMem.1 h2).mono fun D hD htop => hD ?_
  rw [hZ, mem_preimage]
  cases s
  · rw [if_pos rfl]
    exact ⟨by simp [beadTotals, htop], mem_univ _⟩
  · rw [if_neg (by decide)]
    exact ⟨mem_univ _, by simp [beadTotals, htop]⟩

/-- **Finitely much disk mass on long shores.** -/
theorem long_shore_lt_top {γ : ℝ} {P : Measure BeadSequence} [IsProbabilityMeasure P]
    {N : Measure (Fld quantumStrip)} [SigmaFinite N] (hc : BeadCounts P N)
    {q : ℝ → ℝ × ℝ → ℝ} (hq : hasBeadDensities γ P q) (s : Side) {ε : ℝ≥0∞} (hε : 0 < ε) :
    N {f | ε < beadLen γ s f} < ⊤ := by
  by_contra htop
  rw [not_lt_top_iff] at htop
  set M := fun D : BeadSequence => sideMass γ D s (Ioo 0 1) with hM
  have hMm : AEMeasurable M P := by
    refine (Measurable.ennreal_tsum fun n => ?_).aemeasurable
    have hp : Measurable fun D : BeadSequence => beadPoint D n := measurable_beadPoint n
    exact Measurable.ite (hp.fst measurableSet_Ioo) ((measurable_beadLen γ s).comp hp.snd)
      measurable_const
  -- a finite level which the total respects with probability at least one half
  set ε' := min ε 1 with hε'
  have hε'0 : ε' ≠ 0 := (lt_min hε one_pos).ne'
  have hε't : ε' ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  set B : ℕ → Set BeadSequence := fun K => {D | M D ≤ K * ε'} with hB
  have hBmono : Monotone B := by
    intro a b hab D hD
    exact le_trans (show M D ≤ a * ε' from hD) (by gcongr)
  have hBU : P (⋃ K, B K) = 1 := by
    refine (measure_congr ?_).trans (measure_univ (μ := P))
    filter_upwards [ae_sideMass_lt_top hq s] with D hD
    refine propext ⟨fun _ => mem_univ _, fun _ => mem_iUnion.2 ?_⟩
    have h1 : M D / ε' ≠ ⊤ := ENNReal.div_ne_top hD hε'0
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt h1
    exact ⟨K, (ENNReal.div_le_iff hε'0 hε't).1 hK.le⟩
  have hK : ∃ K, (2 : ℝ≥0∞)⁻¹ < P (B K) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := P) hBmono
    rw [hBU] at h1
    exact (h1.eventually (lt_mem_nhds (show (2 : ℝ≥0∞)⁻¹ < 1 from ENNReal.inv_lt_one.2 (by norm_num)))).exists
  obtain ⟨K, hK⟩ := hK
  -- beads in a large finite part of the long shores
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((tendsto_poisson_Iic K).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hlt : ENNReal.ofReal x₀ < N {f | ε < beadLen γ s f} := by
    rw [htop]; exact ENNReal.ofReal_lt_top
  obtain ⟨E, hE, hEs, hE1, hE2⟩ := Measure.exists_subset_measure_lt_top
    (measurableSet_lt measurable_const (measurable_beadLen γ s)) hlt
  set A : Set (ℝ × Fld quantumStrip) := Ioo (0 : ℝ) 1 ×ˢ E with hA
  have hAm : MeasurableSet A := measurableSet_Ioo.prod hE
  have hIA : (volume.restrict (Ioi (0 : ℝ))).prod N A = N E := by
    rw [hA, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      show Ioo (0 : ℝ) 1 ∩ Ioi 0 = Ioo (0 : ℝ) 1 from inter_eq_left.2 fun t ht => ht.1,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
  obtain ⟨hfin, hlaw⟩ := hc A hAm (hIA ▸ hE2)
  have hsub : ∀ᵐ D ∂P, D ∈ B K → {n | beadPoint D n ∈ A}.encard.toNat ∈ Iic K := by
    filter_upwards [hfin] with D hD hDB
    set F := hD.toFinset with hF
    have hcard : {n | beadPoint D n ∈ A}.encard.toNat = F.card := by
      rw [hD.encard_eq_coe_toFinset_card, ENat.toNat_coe]
    have h1 : (F.card : ℝ≥0∞) * ε' ≤ M D := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine le_trans (Finset.sum_le_sum fun n hn => ?_) (ENNReal.sum_le_tsum F)
      have hn' : beadPoint D n ∈ A := hD.mem_toFinset.1 hn
      have ht : (D n).1 ∈ Ioo (0 : ℝ) 1 := hn'.1
      have hl : ε < beadLen γ s (D n).2.field := hEs hn'.2
      rw [if_pos ht]
      exact (min_le_left _ _).trans hl.le
    have h2 : (F.card : ℝ≥0∞) ≤ K :=
      (ENNReal.mul_le_mul_iff_left hε'0 hε't).1 (h1.trans hDB)
    rw [mem_Iic, hcard]
    exact_mod_cast h2
  have h3 : P (B K) ≤ poissonMeasure (N E).toNNReal (Iic K) := by
    rw [← hIA, ← hlaw.2, Measure.map_apply_of_aemeasurable hlaw.1 (Set.to_countable _).measurableSet]
    exact measure_mono_ae hsub
  have h4 : (poissonMeasure (N E).toNNReal).real (Iic K) < 1 / 2 := by
    have h5 : x₀ ≤ (N E).toReal := by
      have := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hE2.ne).2 hE1.le
      exact (le_max_left x₀ 0).trans (by rwa [ENNReal.toReal_ofReal'] at this)
    have h6 := hx₀ _ h5
    have e : (N E).toReal.toNNReal = (N E).toNNReal := by
      exact Real.toNNReal_coe
    rwa [e] at h6
  have h7 : poissonMeasure (N E).toNNReal (Iic K) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_measureReal (measure_ne_top _ _),
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
    exact ENNReal.ofReal_le_ofReal h4.le
  exact absurd (hK.trans_le (h3.trans h7)) (lt_irrefl _)

end IGBlueprint.N765

import InteractingSLE.Spec.Sec2.Assembly2Life
import Mathlib.Data.Rat.Denumerable

/-!
# Stopping times below a lifetime which exhaust it

Countably many processes, nondecreasing and finite before `ζ`, one of which is unbounded as the
time goes to `ζ`, give stopping times `T m < ζ` which go past every time before `ζ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2

namespace IGBlueprint.PrintedIV

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

theorem exists_stoppingTimes_exhausting [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    {ζ : Ω → ℝ≥0∞} (hζ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω})
    {M : ℕ → ℝ≥0 → Ω → ℝ≥0∞}
    (hM : ∀ j (t : ℝ≥0), Measurable[𝓕 t] fun ω => if (t : ℝ≥0∞) < ζ ω then M j t ω else 0)
    (hmono : ∀ᵐ ω ∂P, ∀ j, ∀ s t : ℝ≥0, s ≤ t → (t : ℝ≥0∞) < ζ ω → M j s ω ≤ M j t ω)
    (hfin : ∀ᵐ ω ∂P, ∀ j, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → M j t ω ≠ ∞)
    (hblow : ∀ᵐ ω ∂P, 0 < ζ ω →
      ∃ j, ∀ C : ℝ≥0, ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω ∧ (C : ℝ≥0∞) < M j t ω) :
    ∃ T : ℕ → Ω → ℝ≥0∞, (∀ m, IsStoppingTime 𝓕 (T m : Ω → WithTop ℝ≥0)) ∧
      (∀ ω, Monotone fun m => T m ω) ∧
      ∀ᵐ ω ∂P, 0 < ζ ω → (∀ m, T m ω < ζ ω) ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∃ m, (t : ℝ≥0∞) < T m ω := by
  classical
  set q : ℕ → ℝ≥0 := fun i => Real.toNNReal (((Denumerable.eqv ℚ).symm i : ℚ) : ℝ) with hq
  have dense : ∀ (t : ℝ≥0) (z : ℝ≥0∞), (t : ℝ≥0∞) < z → ∃ i, t < q i ∧ (q i : ℝ≥0∞) < z := by
    intro t z h
    obtain ⟨r, _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
    refine ⟨Denumerable.eqv ℚ r, ?_⟩
    have e : q (Denumerable.eqv ℚ r) = Real.toNNReal (r : ℝ) := by
      simp only [hq, Equiv.symm_apply_apply]
    rw [e]
    exact ⟨by exact_mod_cast h1, h2⟩
  -- the levels
  set E : ℕ → ℕ → ℕ → Set Ω := fun j i n =>
    {ω | (q i : ℝ≥0∞) < ζ ω ∧ (n : ℝ≥0∞) < M j (q i) ω} with hE
  have hEm : ∀ j i n, MeasurableSet[𝓕 (q i)] (E j i n) := by
    intro j i n
    have e : E j i n = {ω | (q i : ℝ≥0∞) < ζ ω} ∩
        {ω | (n : ℝ≥0∞) < if (q i : ℝ≥0∞) < ζ ω then M j (q i) ω else 0} := by
      ext ω
      simp only [hE, mem_setOf_eq, mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [if_pos h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        rw [if_pos h1] at h2
        exact ⟨h1, h2⟩
    rw [e]
    exact (hζ _).inter (measurableSet_lt measurable_const (hM j (q i)))
  have hpos : ∀ j : ℕ, (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ j := fun j =>
    ENNReal.pow_pos (by simp) _
  have small : ∀ j i, ∀ᶠ n in atTop, P (E j i n) ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j i
    have ht : Tendsto (fun n => P (E j i n)) atTop (𝓝 (P (⋂ n, E j i n))) := by
      refine tendsto_measure_iInter_atTop (fun n => ?_) (fun a b hab ω h => ?_)
        ⟨0, measure_ne_top _ _⟩
      · exact (𝓕.le _ _ (hEm j i n)).nullMeasurableSet
      · exact ⟨h.1, lt_of_le_of_lt (by exact_mod_cast hab) h.2⟩
    have h0 : P (⋂ n, E j i n) = 0 := by
      refine measure_mono_null (fun ω h => ?_) (ae_iff.1 hfin)
      simp only [mem_iInter] at h
      intro hf
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hf j (q i) (h 0).1)
      exact lt_irrefl _ (lt_trans hn (h n).2)
    rw [h0] at ht
    exact (ht.eventually_lt_const (hpos j)).mono fun n hn => hn.le
  have levels : ∀ j, ∃ n : ℕ, 1 ≤ n ∧ ∀ i ∈ Finset.range j, P (E j i n) ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j
    exact ((eventually_ge_atTop 1).and
      ((eventually_all_finset (Finset.range j)).2 fun i _ => small j i)).exists
  choose c hc1 hc using levels
  have hgeo : (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j) ≠ ∞ := by
    rw [ENNReal.tsum_geometric]
    simp [ENNReal.one_sub_inv_two]
  have bc : ∀ᵐ ω ∂P, ∀ i, ∀ᶠ j in atTop, ω ∉ (if i < j then E j i (c j) else ∅) := by
    refine ae_all_iff.2 fun i => ae_eventually_notMem (ne_top_of_le_ne_top hgeo ?_)
    refine ENNReal.tsum_le_tsum fun j => ?_
    split_ifs with h
    · exact hc j i (Finset.mem_range.2 h)
    · simp
  set f : ℕ → ℝ≥0 → Ω → ℝ≥0∞ := fun j t ω =>
    (2⁻¹ : ℝ≥0∞) ^ j * ((if (t : ℝ≥0∞) < ζ ω then M j t ω else 0) / (c j : ℝ≥0∞)) with hf
  set A : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => ∑' j, f j t ω with hA
  have hAm : ∀ t, Measurable[𝓕 t] (A t) := by
    intro t
    let _ : MeasurableSpace Ω := 𝓕 t
    exact Measurable.ennreal_tsum fun j => ((hM j t).div_const _).const_mul _
  set T : ℕ → Ω → ℝ≥0∞ := fun m ω =>
    ⨅ i, if (q i : ℝ≥0∞) < ζ ω → (m : ℝ≥0∞) < A (q i) ω then (q i : ℝ≥0∞) else ∞ with hT
  -- a rational is a candidate if it is past the lifetime or `A` is above the level there
  have hlt : ∀ m ω (s : ℝ≥0∞), T m ω < s ↔
      ∃ i, ((q i : ℝ≥0∞) < ζ ω → (m : ℝ≥0∞) < A (q i) ω) ∧ (q i : ℝ≥0∞) < s := by
    intro m ω s
    simp only [hT, iInf_lt_iff]
    refine exists_congr fun i => ?_
    split_ifs with h
    · exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
    · exact ⟨fun h' => absurd h' (not_top_lt), fun h' => absurd h'.1 h⟩
  have hTlt : ∀ m (s : ℝ≥0), MeasurableSet[𝓕 s] {ω | T m ω < (s : ℝ≥0∞)} := by
    intro m s
    have e : {ω | T m ω < (s : ℝ≥0∞)} = ⋃ i, ⋃ _ : q i < s,
        ({ω | (q i : ℝ≥0∞) < ζ ω}ᶜ ∪ {ω | (m : ℝ≥0∞) < A (q i) ω}) := by
      ext ω
      simp only [mem_setOf_eq, hlt, mem_iUnion, mem_union, mem_compl_iff, ENNReal.coe_lt_coe,
        exists_prop]
      exact exists_congr fun i => by rw [imp_iff_not_or, and_comm]
    rw [e]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi => 𝓕.mono hi.le _ ?_
    exact (hζ _).compl.union (measurableSet_lt measurable_const (hAm _))
  refine ⟨T, fun m t => ?_, fun ω a b hab => ?_, ?_⟩
  · change MeasurableSet[𝓕 t] {ω | T m ω ≤ (t : ℝ≥0∞)}
    refine measurableSet_of_forall_gt fun u htu => ?_
    set v : ℕ → ℝ≥0 := fun n => t + (u - t) / (n + 1) with hv
    have hd : ∀ n : ℕ, 0 < (u - t) / (n + 1) := fun n =>
      div_pos (tsub_pos_of_lt htu) (by positivity)
    have hvt : ∀ n, t < v n := fun n => lt_add_of_pos_right _ (hd n)
    have hvu : ∀ n, v n ≤ u := by
      intro n
      calc v n ≤ t + (u - t) := by
            refine add_le_add le_rfl (div_le_self zero_le ?_)
            exact_mod_cast Nat.succ_pos n
        _ = u := add_tsub_cancel_of_le htu.le
    have hvl : Tendsto v atTop (𝓝 t) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul (u - t)
      simp only [mul_one_div, mul_zero] at h
      simpa only [hv, add_zero] using h.const_add t
    have e : {ω | T m ω ≤ (t : ℝ≥0∞)} = ⋂ n, {ω | T m ω < (v n : ℝ≥0∞)} := by
      ext ω
      simp only [mem_setOf_eq, mem_iInter]
      constructor
      · exact fun h n => lt_of_le_of_lt h (by exact_mod_cast hvt n)
      · exact fun h => ge_of_tendsto' (ENNReal.tendsto_coe.2 hvl) fun n => (h n).le
    rw [e]
    exact MeasurableSet.iInter fun n => 𝓕.mono (hvu n) _ (hTlt m (v n))
  · refine le_iInf fun i => ?_
    split_ifs with h
    · refine iInf_le_of_le i ?_
      rw [if_pos fun hi => lt_of_le_of_lt (by exact_mod_cast hab) (h hi)]
    · exact le_top
  · filter_upwards [bc, hmono, hfin, hblow] with ω hbc hmono hfin hblow h0
    have hAmono : ∀ s t : ℝ≥0, s ≤ t → (t : ℝ≥0∞) < ζ ω → A s ω ≤ A t ω := by
      intro s t hst ht
      have hs : (s : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (by exact_mod_cast hst) ht
      refine ENNReal.tsum_le_tsum fun j => ?_
      simp only [hf, if_pos hs, if_pos ht]
      gcongr
      exact hmono j s t hst ht
    have hAfin : ∀ i, (q i : ℝ≥0∞) < ζ ω → A (q i) ω ≠ ∞ := by
      intro i hi
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((hbc i).and (eventually_gt_atTop i))
      have hterm : ∀ j, f j (q i) ω ≤ (if j ∈ Finset.range N then f j (q i) ω else 0)
          + (2⁻¹ : ℝ≥0∞) ^ j := by
        intro j
        split_ifs with h
        · exact le_self_add
        rw [zero_add]
        obtain ⟨h1, h2⟩ := hN j (not_lt.1 (by simpa using h))
        rw [if_pos h2] at h1
        have h3 : M j (q i) ω ≤ (c j : ℝ≥0∞) := not_lt.1 fun h => h1 ⟨hi, h⟩
        simp only [hf, if_pos hi]
        have h4 : M j (q i) ω / (c j : ℝ≥0∞) ≤ 1 :=
          ENNReal.div_le_of_le_mul (by rwa [one_mul])
        exact le_trans (mul_le_mul' le_rfl h4) (le_of_eq (mul_one _))
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
      rw [ENNReal.tsum_add, tsum_eq_sum (s := Finset.range N) (fun j hj => if_neg hj)]
      refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j hj => ?_, hgeo⟩
      rw [if_pos hj]
      simp only [hf, if_pos hi]
      refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.div_ne_top (hfin j _ hi) ?_)
      exact_mod_cast (Nat.one_le_iff_ne_zero.1 (hc1 j))
    obtain ⟨j, hj⟩ := hblow h0
    refine ⟨fun m => ?_, fun t ht => ?_⟩
    · have hc0 : (c j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (hc1 j))
      obtain ⟨t, ht, hC⟩ := hj (((m : ℝ≥0) + 1) * 2 ^ j * (c j : ℝ≥0))
      obtain ⟨i, hti, hi⟩ := dense t _ ht
      refine (hlt m ω _).2 ⟨i, fun _ => ?_, hi⟩
      have h1 : ((m : ℝ≥0∞) + 1) * 2 ^ j * (c j : ℝ≥0∞) ≤ M j (q i) ω := by
        refine le_trans (le_of_eq ?_) (le_trans hC.le (hmono j t (q i) hti.le hi))
        push_cast
        ring
      have h2 : (m : ℝ≥0∞) + 1 ≤ f j (q i) ω := by
        have h3 : ((m : ℝ≥0∞) + 1) * 2 ^ j ≤ M j (q i) ω / (c j : ℝ≥0∞) :=
          (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl (ENNReal.natCast_ne_top _))).2 h1
        simp only [hf, if_pos hi]
        refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h3)
        rw [mul_left_comm, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_pow, mul_one]
      calc (m : ℝ≥0∞) < (m : ℝ≥0∞) + 1 :=
            ENNReal.lt_add_right (ENNReal.natCast_ne_top _) one_ne_zero
        _ ≤ f j (q i) ω := h2
        _ ≤ A (q i) ω := by
            simp only [hA]
            exact ENNReal.le_tsum (f := fun j => f j (q i) ω) j
    · obtain ⟨i, hti, hi⟩ := dense t _ ht
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (hAfin i hi)
      refine ⟨m, lt_of_lt_of_le (show (t : ℝ≥0∞) < (q i : ℝ≥0∞) by exact_mod_cast hti) ?_⟩
      refine le_iInf fun k => ?_
      split_ifs with h
      · refine not_lt.1 fun hk => ?_
        have hk' : q k ≤ q i := by exact_mod_cast hk.le
        have hkz : (q k : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (by exact_mod_cast hk') hi
        exact absurd (h hkz) (not_lt.2 (le_trans (hAmono _ _ hk' hi) hm.le))
      · exact le_top

end IGBlueprint.PrintedIV


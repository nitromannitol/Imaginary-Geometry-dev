import IGBlueprint.Lib.N21_1PairExtendedWidth
import IGBlueprint.Lib.N21_1PairLocalData

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.PathAC

/-- The crossing bound expressed for integrated nonnegative half-line
gap equations. Only the common Brownian oscillation and the bounded
regular part are included in M. -/
theorem integrated_large_gap_displacement {T : ℝ≥0} {p M C : ℝ} (hp : 0 ≤ p) (hM : 0 ≤ M)
    {X Y N E : ℝ≥0 → ℝ} (hX0 : 0 ≤ X 0)
    (hI : IntervalIntegrable (fun u : ℝ => p / X u.toNNReal) volume 0 T)
    (hpos : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < X u.toNNReal)
    (hN : ∀ t ≤ T, |N t| ≤ M) (hE : ∀ t ≤ T, |E t| ≤ M)
    (hX : ∀ t ≤ T, X t = X 0+N t+∫ u in (0:ℝ)..t, p / X u.toNNReal)
    (hY : ∀ t ≤ T, Y t-Y 0 = E t+C*(∫ u in (0:ℝ)..t, p / X u.toNNReal)) :
    ∀ t ≤ T, |Y t-Y 0| ≤ M+|C| *(M+Real.sqrt (2*p*(t:ℝ))) := by
  intro t ht
  let A (v : ℝ≥0) := ∫ u in (0:ℝ)..v, p / X u.toNNReal
  let A' (v : ℝ) := A (min v.toNNReal t)
  have htI : IntervalIntegrable (fun u : ℝ => p / X u.toNNReal) volume 0 t :=
    hI.mono_set (by rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2),uIcc_of_le (show 0 ≤ (T:ℝ) from T.2)]; exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht))
  have hA : IsPrim A' (cutAt t (posDens fun u => p / X u.toNNReal)) := by
    apply isPrim_stopPath_local htI
    intro v hv
    simp [A]
  have hA0 : A' 0 = 0 := by simp [A',A]
  have hAt : A' t = A t := by simp [A',Real.toNNReal_coe]
  have hbound : A t ≤ M+Real.sqrt (2*p*(t:ℝ)) := by
    rw [← hAt]
    have he : A' (t:ℝ) ≤ M+Real.sqrt (2*p*((t:ℝ)-0)) := by
      apply primitive_growth_bound (X := fun u => X u.toNNReal) t.2 hp hA (hA0.le.trans hM)
      have hpos' : ∀ᵐ u ∂volume.restrict (Icc 0 (t:ℝ)), 0 < X u.toNNReal :=
        ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)) le_rfl) hpos
      have hn0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
      have hn1 : ∀ᵐ u : ℝ ∂volume, u ≠ (t:ℝ) := by rw [ae_iff]; simp
      have hn := hn0.and hn1
      filter_upwards [hpos',ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hn] with u hu hmem hne
      have hu₀ := lt_of_le_of_ne hmem.1 (Ne.symm hne.1)
      have hu₁ : u < (t:ℝ) := lt_of_le_of_ne hmem.2 hne.2
      have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hmem.2
      have hx := hX u.toNNReal (hut.trans ht)
      have hnu := (abs_le.1 (hN u.toNNReal (hut.trans ht))).1
      refine ⟨?_,?_,?_⟩
      · change A (min u.toNNReal t)-M ≤ X u.toNNReal
        rw [min_eq_left hut]
        change (∫ v in (0:ℝ)..u.toNNReal, p / X v.toNNReal)-M ≤ X u.toNNReal
        linarith
      · change 0 ≤ cutAt (t:ℝ) (posDens fun v => p / X v.toNNReal) u
        rw [cutAt,if_pos hu₁,posDens,if_pos hu₀]
        exact div_nonneg hp hu.le
      · change X u.toNNReal * cutAt (t:ℝ) (posDens fun v => p / X v.toNNReal) u ≤ p
        rw [cutAt,if_pos hu₁,posDens,if_pos hu₀,div_eq_mul_inv,mul_comm p,← mul_assoc,mul_inv_cancel₀ hu.ne',one_mul]
    simpa only [sub_zero] using he
  have hApos : 0 ≤ A t := by
    dsimp [A]
    apply intervalIntegral.integral_nonneg_of_ae_restrict t.2
    have hpos' : ∀ᵐ u ∂volume.restrict (Icc 0 (t:ℝ)), 0 < X u.toNNReal :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)) le_rfl) hpos
    filter_upwards [hpos'] with u hu
    exact div_nonneg hp hu.le
  rw [hY t ht]
  change |E t+C*A t| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hApos]
  exact add_le_add (hE t ht) (mul_le_mul_of_nonneg_left hbound (abs_nonneg _))

/-- A fixed positive-width window cannot be left before the crossing
bound reaches the distance from its initial large gap to the lower
threshold. -/
theorem larger_gap_stays_in_window {T : ℝ≥0} {p M C m : ℝ}
    (hp : 0 ≤ p) (hM : 0 ≤ M) (hm : 0 < m)
    {X Y N E : ℝ≥0 → ℝ} (hX0 : 0 ≤ X 0) (hY0 : m/2 ≤ Y 0)
    (hI : IntervalIntegrable (fun u : ℝ => p / X u.toNNReal) volume 0 T)
    (hpos : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < X u.toNNReal)
    (hN : ∀ t ≤ T, |N t| ≤ M) (hE : ∀ t ≤ T, |E t| ≤ M)
    (hX : ∀ t ≤ T, X t = X 0+N t+∫ u in (0:ℝ)..t, p / X u.toNNReal)
    (hY : ∀ t ≤ T, Y t-Y 0 = E t+C*(∫ u in (0:ℝ)..t, p / X u.toNNReal))
    (hsmall : M+|C| *(M+Real.sqrt (2*p*(T:ℝ))) < m/4) :
    ∀ t ≤ T, m/4 < Y t := by
  intro t ht
  have h := integrated_large_gap_displacement hp hM hX0 hI hpos hN hE hX hY t ht
  have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (by positivity : 0 ≤ 2*p))
  have hbound := add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hsq M) (abs_nonneg C)) M
  linarith [(abs_le.1 (h.trans hbound)).1]

end IGBlueprint.Lib.N21_1Pair

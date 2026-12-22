import IGBlueprint.Lib.N43_5FinOddP
import IGBlueprint.Lib.N29_8FinGro
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N6_4FinCorr

/-!
# Node 43.5: `GrowStep`

`growStep`: a conditional mean of the field grows at most logarithmically at the removed set and at the real line. The bound of
node 29.8 (`N29_8Fin.disk_log`) is for a closed set which may reach the real line; here it is the complement of the open set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint

variable {P : Measure HField} {Y : Type} [MeasurableSpace Y] {F : HField → Y} {S : Y → Set ℂ} {T : HField → HField}

/-- The mean of a kernel is the conditional expectation. -/
theorem Kern.cond (k : Kern P F S T) {m : ℂ → ℝ} (hfd : GFF P id m) :
    N26_2.ConditionalField (readSigma P F) P id T := by
  have hP : IsProbabilityMeasure P := hfd.1
  refine ⟨N30_2Ker.readSigma_le F, ⟨k.green.1, k.green.2.1⟩, fun φ => ?_⟩
  exact N4_5M.condExp_of_greenGiven k.green (k.isOpen.mono fun h hh => ⟨hh, sdiff_subset⟩) φ (N26_1Fin.gff_integrable hfd φ)

theorem im_pos_invCayley {w : ℂ} (hw : ‖w‖ < 1) : invCayley w ∈ H := by
  have h1 : w ≠ 1 := by rintro rfl; simp at hw
  obtain ⟨h2, h3⟩ := N26_2.cay_invCayley h1
  exact (N26_2.norm_cay_lt_iff h3).1 (by rw [h2]; exact hw)

/-- **`GrowStep`.** -/
theorem growStep : GrowStep := by
  intro P m Y _ F S M hm hfd k
  have h1 := N29_8Fin.disk_log (readSigma P F) (K := fun h => (H \ S (F h))ᶜ) N6_4Fin.greenian_hWin hm.1 hfd (k.cond hfd) (by
    filter_upwards [k.isOpen, k.harm] with h h1 h2
    refine ⟨h1.isClosed_compl, ?_⟩
    have e : points hWin \ (H \ S (F h))ᶜ = H \ S (F h) := by
      rw [sdiff_compl]; exact inter_eq_self_of_subset_right sdiff_subset
    rw [e]; exact h2)
  filter_upwards [h1] with h hh
  obtain ⟨C, hC, hb⟩ := hh rfl hm.2
  refine ⟨C, hC, fun z hz => ?_⟩
  set K₁ : Set ℂ := N26_2.invCayley ⁻¹' ((H \ S (F h))ᶜ ∩ H) ∪ circle with hK₁
  set K₂ : Set ℂ := invCayley ⁻¹' S (F h) ∪ circle with hK₂
  have hzD : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
  have hc : circle.Nonempty := ⟨1, by simp [circle]⟩
  have h12 : K₁ ⊆ K₂ := by
    rintro w (hw | hw)
    · left
      have hw : invCayley w ∈ (H \ S (F h))ᶜ ∩ H := hw
      by_contra hcon
      exact hw.1 ⟨hw.2, hcon⟩
    · exact Or.inr hw
  -- a point of the larger set outside the disk is no closer than the circle
  have he : Metric.infDist z K₁ = Metric.infDist z K₂ := by
    refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset h12 (hc.mono subset_union_right))
    refine (Metric.le_infDist (hc.mono subset_union_right)).2 fun y hy => ?_
    by_cases hyD : ‖y‖ < 1
    · refine Metric.infDist_le_dist_of_mem ?_
      rcases hy with hy | hy
      · exact Or.inl ⟨fun h => h.2 hy, im_pos_invCayley hyD⟩
      · exact Or.inr hy
    · -- the segment from `z` to `y` meets the circle
      have hcont : ContinuousOn (fun t : ℝ => ‖z + t * (y - z)‖) (Icc 0 1) := by fun_prop
      obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc zero_le_one hcont (show (1 : ℝ) ∈ Icc _ _ from
        ⟨by simpa using hzD.le, by simpa using not_lt.1 hyD⟩)
      have hm : z + t * (y - z) ∈ K₁ := Or.inr (mem_sphere_zero_iff_norm.2 ht1)
      refine (Metric.infDist_le_dist_of_mem hm).trans ?_
      rw [dist_eq_norm, dist_eq_norm, show z - (z + t * (y - z)) = -(t * (y - z)) by ring, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev z y]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have := hb z ⟨hz.1, fun h => hz.2 (h12 h)⟩
  rw [he] at this
  exact this

end IGBlueprint.Lib.N43_5Fin

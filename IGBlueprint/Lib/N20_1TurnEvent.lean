import IGBlueprint.Lib.N20_1Q

set_option autoImplicit false
noncomputable section

open Set Topology Filter MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1X N20_1Q N20_1Z

/-- Countably many samples that include the final time and are dense on the segment. -/
def segmentSamples (T : ℝ≥0) : Set ℝ≥0 :=
  insert T (Ioo 0 T ∩ (TopologicalSpace.exists_countable_dense ℝ≥0).choose)

theorem segmentSamples_countable (T : ℝ≥0) : (segmentSamples T).Countable :=
  ((TopologicalSpace.exists_countable_dense ℝ≥0).choose_spec.1.mono inter_subset_right).insert _

theorem segmentSamples_subset (T : ℝ≥0) : segmentSamples T ⊆ Iic T := by
  intro t ht
  rcases mem_insert_iff.1 ht with rfl | ht
  · exact mem_Iic.2 le_rfl
  · exact mem_Iic.2 ht.1.2.le

theorem segmentSamples_mem (T : ℝ≥0) : T ∈ segmentSamples T := mem_insert _ _

theorem Iic_subset_closure_segmentSamples (T : ℝ≥0) : Iic T ⊆ closure (segmentSamples T) := by
  by_cases ht : 0 < T
  · have hd := (TopologicalSpace.exists_countable_dense ℝ≥0).choose_spec.2
    have hsub : Ioo 0 T ⊆ closure (segmentSamples T) :=
      (hd.open_subset_closure_inter isOpen_Ioo).trans (closure_mono (subset_insert _ _))
    have hcl := closure_minimal hsub isClosed_closure
    rw [closure_Ioo ht.ne] at hcl
    exact fun _ hs => hcl ⟨bot_le, hs⟩
  · have he : T = 0 := le_antisymm (le_of_not_gt ht) bot_le
    intro s hs
    have hs' : s = T := le_antisymm hs (he.symm ▸ bot_le)
    exact subset_closure (hs' ▸ segmentSamples_mem T)

theorem tube_of_samples {r : Radial} {y : ℝ≥0 → ℝ} (hW : Continuous r.W)
    (hg : Continuous r.oneGap) (hy : Continuous y) {T : ℝ≥0} {c ε δ : ℝ}
    (h : r ∈ TubeP (segmentSamples T) c ε δ y) : r ∈ TubeP (Iic T) c ε δ y := by
  let K : Set ℝ≥0 := {t | |r.W t - r.W 0 - c * (t : ℝ)| ≤ ε ∧ |r.oneGap t - y t| ≤ δ}
  have hc : Continuous (fun t : ℝ≥0 => r.W t - r.W 0 - c * (t : ℝ)) :=
    (hW.sub continuous_const).sub (continuous_const.mul NNReal.continuous_coe)
  have hk : IsClosed K := (isClosed_le hc.abs continuous_const).inter
    (isClosed_le (hg.sub hy).abs continuous_const)
  exact (Iic_subset_closure_segmentSamples T).trans (closure_minimal h hk)

/-- The turns are tested on countably many times. Their angular conclusions hold
throughout both segments on continuous paths. -/
theorem exists_turn_event {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∃ η > 0, ∃ B : Set Radial, MeasurableSet B ∧
      (∀ w x : ℝ, |x - π| ≤ η → 0 < OneRadial q ρ μ w x B) ∧
      ∀ r ∈ B, Continuous r.W → Continuous r.oneGap →
        (∀ t ≤ (1 / 100 : ℝ≥0) + 1 / 100, |r.W t - r.W 0| ≤ 1 / 2 ∧
          r.oneGap t ∈ Icc (π / 2) (3 * π / 2)) ∧
        r.oneGap (1 / 100) < π ∧ π < r.oneGap ((1 / 100 : ℝ≥0) + 1 / 100) := by
  let T : ℝ≥0 := 1 / 100
  have hT : (T : ℝ) = 1 / 100 := by norm_num [T]
  let α := π - 3 / 2
  let β := π + 3 / 2
  have hα : 0 < α := by dsimp [α]; linarith [Real.pi_gt_three]
  have hβ : β < 2 * π := by dsimp [β]; linarith [Real.pi_gt_three]
  have hab : α ≤ β := by dsimp [α, β]; linarith
  let L := 1 / (2 * min (Real.sin (α / 2)) (Real.sin (β / 2)) ^ 2)
  let E := Real.exp (L * T)
  have hE : 1 ≤ E := Real.one_le_exp (by dsimp [L]; positivity)
  have hEp : 0 < E := zero_lt_one.trans_le hE
  let d := 1 / 40 / (4 * E)
  let η := d / (4 * E)
  have hd : 0 < d := by dsimp [d]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hdE : d * (4 * E) = 1 / 40 := div_mul_cancel₀ _ (by positivity)
  have hηE : η * (4 * E) = d := div_mul_cancel₀ _ (by positivity)
  have hds : d ≤ 1 / 160 := by nlinarith [mul_nonneg hd.le (sub_nonneg.2 hE)]
  have hηs : η ≤ d := by nlinarith [mul_nonneg hη.le (sub_nonneg.2 hE)]
  obtain ⟨y₂, y₃, hc₂, hc₃, hb₂, he₂, hb₃, he₃, hlo, hhi⟩ :=
    control (show |π - π| ≤ 1 / 100 by norm_num) hT
  let C := segmentSamples T
  let B := {r : Radial | r ∈ TubeP C 10 (2 * η) d y₂ ∧
    r.rest T ∈ TubeP C (-20) (2 * d) (1 / 40) y₃}
  have hC := segmentSamples_countable T
  refine ⟨η, hη, B, (measurableSet_TubeP hC ..).inter (measurableSet_restTube hC ..),
    ?_, ?_⟩
  · intro w x hx
    have hx' : x ∈ Icc 0 (2 * π) := by
      have h := abs_le.1 hx
      exact ⟨by linarith [h.1, Real.pi_gt_three], by linarith [h.2, Real.pi_gt_three]⟩
    apply chain2 (w := w) hq hρ hx' hα hab hβ hη hc₂ _ he₂ hx _ hC
      (segmentSamples_subset T) (segmentSamples_mem T) hα hab hβ hd hc₃ _ he₃ _ hC
      (segmentSamples_subset T)
    · intro t ht
      exact ⟨by dsimp [α]; linarith [(hb₂ t ht).1], by dsimp [β]; linarith [(hb₂ t ht).2]⟩
    · change (η + η) * E < d
      nlinarith
    · intro t ht
      exact ⟨by dsimp [α]; linarith [(hb₃ t ht).1], by dsimp [β]; linarith [(hb₃ t ht).2]⟩
    · change (d + d) * E < 1 / 40
      nlinarith
  · intro r hr hW hg
    obtain ⟨hr₂, hr₃⟩ := hr
    have hW' : Continuous (r.rest T).W := hW.comp (continuous_const.add continuous_id)
    have hg' : Continuous (r.rest T).oneGap := hg.comp (continuous_const.add continuous_id)
    have h₂ := tube_of_samples hW hg hc₂ hr₂
    have h₃ := tube_of_samples hW' hg' hc₃ hr₃
    have hdriver₂ (t : ℝ≥0) (ht : t ≤ T) : |r.W t - r.W 0| ≤ 1 / 8 := by
      have hh := abs_le.1 (h₂ t ht).1
      have ht' : (t : ℝ) ≤ 1 / 100 := hT ▸ NNReal.coe_le_coe.2 ht
      exact abs_le.2 ⟨by linarith [hh.1, t.coe_nonneg], by linarith [hh.2]⟩
    have hdriver₃ (t : ℝ≥0) (ht : t ≤ T) : |r.W (T + t) - r.W T| ≤ 1 / 4 := by
      have hh := abs_le.1 (h₃ t ht).1
      change -(2 * d) ≤ r.W (T + t) - r.W (T + 0) - (-20) * t ∧
        r.W (T + t) - r.W (T + 0) - (-20) * t ≤ 2 * d at hh
      rw [add_zero] at hh
      have ht' : (t : ℝ) ≤ 1 / 100 := hT ▸ NNReal.coe_le_coe.2 ht
      exact abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2, t.coe_nonneg]⟩
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · by_cases ht' : t ≤ T
      · have h := abs_le.1 (h₂ t ht').2
        exact ⟨(hdriver₂ t ht').trans (by norm_num),
          ⟨by linarith [h.1, (hb₂ t ht').1, Real.pi_gt_three],
            by linarith [h.2, (hb₂ t ht').2, Real.pi_gt_three]⟩⟩
      · have hTt : T ≤ t := le_of_not_ge ht'
        let u := t - T
        have hu : u ≤ T := tsub_le_iff_right.2 (show t ≤ T + T from ht)
        have htu : T + u = t := add_tsub_cancel_of_le hTt
        have h := abs_le.1 (h₃ u hu).2
        change -(1 / 40 : ℝ) ≤ r.oneGap (T + u) - y₃ u ∧
          r.oneGap (T + u) - y₃ u ≤ 1 / 40 at h
        rw [← htu]
        refine ⟨?_, ⟨by linarith [h.1, (hb₃ u hu).1, Real.pi_gt_three],
          by linarith [h.2, (hb₃ u hu).2, Real.pi_gt_three]⟩⟩
        calc
          |r.W (T + u) - r.W 0| ≤ |r.W (T + u) - r.W T| + |r.W T - r.W 0| := by
            rw [← sub_add_sub_cancel (r.W (T + u)) (r.W T) (r.W 0)]
            exact abs_add_le _ _
          _ ≤ 1 / 2 := by linarith [hdriver₃ u hu, hdriver₂ T le_rfl]
    · have h := (abs_le.1 (h₂ T (mem_Iic.2 le_rfl)).2).2
      change r.oneGap T < π
      linarith
    · have h := (abs_le.1 (h₃ T (mem_Iic.2 le_rfl)).2).1
      change -(1 / 40 : ℝ) ≤ r.oneGap (T + T) - y₃ T at h
      change π < r.oneGap (T + T)
      calc
        π < (π + 1 / 20) - 1 / 40 := by linarith only
        _ ≤ y₃ T - 1 / 40 := sub_le_sub_right hhi _
        _ = y₃ T + -(1 / 40) := sub_eq_add_neg _ _
        _ ≤ r.oneGap (T + T) := by
          exact (le_sub_iff_add_le'.1 h)

end IGBlueprint.Lib.N20_1

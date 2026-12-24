import IGBlueprint.Lib.N36_3Defs

/-!
# Node 36.3: counting excursions

Excursions of one gap with different starts are disjoint (`excur_disjoint`), and disjoint parts of
a convergent path with images of diameter at least `δ` are finitely many (`excursions_finite`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint

theorem excur_disjoint (i : ℕ) (r : Radial) (s t s' t' : ℝ≥0) (ha : excur r i s t)
    (hb : excur r i s' t') (hne : s ≠ s') : Disjoint (Ioo s t) (Ioo s' t') := by
  have key : ∀ s t s' t' : ℝ≥0, excur r i s t → excur r i s' t' → s < s' → t ≤ s' := by
    intro s t s' t' ha hb h
    by_contra hlt
    have h1 := ha.2.2.2 s' ⟨h, not_le.1 hlt⟩
    rcases hb.2.1 with h0 | h0
    · exact h1.1.ne' h0
    · exact h1.2.ne h0
  refine disjoint_left.2 fun x hx hx' => ?_
  rcases hne.lt_or_gt with h | h
  · exact (hx.2.trans_le (key _ _ _ _ ha hb h)).not_gt hx'.1
  · exact (hx'.2.trans_le (key _ _ _ _ hb ha h)).not_gt hx.1

theorem excursions_finite (c : ℝ≥0 → ℂ) (c₀ : ℂ) (hc : Continuous c)
    (hl : Tendsto c atTop (𝓝 c₀)) (S : Set (ℝ≥0 × ℝ≥0))
    (hS : S.Pairwise fun p p' => Disjoint (Ioo p.1 p.2) (Ioo p'.1 p'.2))
    (hlt : ∀ p ∈ S, p.1 < p.2) (δ : ℝ) (hδ : 0 < δ) :
    {p ∈ S | δ ≤ Metric.diam (c '' Icc p.1 p.2)}.Finite := by
  set d : ℝ → ℂ := fun x => if x < 1 then c (x/(1-x)).toNNReal else c₀ with hd
  set φ : ℝ≥0 → ℝ := fun t => (t : ℝ)/(1+t) with hφ
  have hφ1 : ∀ t, φ t < 1 := fun t => by
    rw [hφ]
    exact (div_lt_one (by positivity)).2 (by simp)
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => by
    rw [hφ]
    positivity
  have hdφ : ∀ t, d (φ t) = c t := by
    intro t
    have h1 : (1 : ℝ) + t ≠ 0 := by positivity
    have e : φ t / (1 - φ t) = t := by
      rw [hφ]
      field_simp
      ring
    rw [hd]
    simp only [hφ1 t, if_true, e, Real.toNNReal_coe]
  have hmono : Monotone φ := by
    intro a b hab
    have hab' : (a : ℝ) ≤ b := hab
    rw [hφ]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
  have hdc : ContinuousOn d (Icc 0 1) := by
    intro x hx
    rcases hx.2.lt_or_eq with h | h
    · refine ContinuousAt.continuousWithinAt ?_
      have h2 : (1 : ℝ) - x ≠ 0 := by linarith
      have : ContinuousAt (fun x : ℝ => c (x/(1-x)).toNNReal) x :=
        hc.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp
          (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h2))
      refine this.congr ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      exact (if_pos hy).symm
    · subst h
      refine continuousWithinAt_Icc_iff_Iic zero_lt_one |>.2 ?_
      rw [← continuousWithinAt_Iio_iff_Iic]
      have h1 : d 1 = c₀ := if_neg (lt_irrefl _)
      rw [ContinuousWithinAt, h1]
      have hden : Tendsto (fun y : ℝ => 1 - y) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : ContinuousAt (fun y : ℝ => 1 - y) 1 := by fun_prop
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact sub_pos.2 (show y < 1 from hy)
      have hinf : Tendsto (fun y : ℝ => y/(1-y)) (𝓝[<] 1) atTop := by
        have h2 := tendsto_inv_nhdsGT_zero.comp hden
        have h3 : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left
          nhdsWithin_le_nhds
        exact (h3.pos_mul_atTop one_pos h2).congr fun y => (div_eq_mul_inv _ _).symm
      refine ((hl.comp (tendsto_real_toNNReal_atTop.comp hinf))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (if_pos (show y < 1 from hy)).symm
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hdc) (δ/2) (half_pos hδ)
  have hlong : ∀ p ∈ S, δ ≤ Metric.diam (c '' Icc p.1 p.2) → η ≤ φ p.2 - φ p.1 := by
    intro p _ hp
    by_contra hshort
    push Not at hshort
    have hle : Metric.diam (c '' Icc p.1 p.2) ≤ δ/2 := by
      refine Metric.diam_le_of_forall_dist_le (half_pos hδ).le ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← hdφ a, ← hdφ b]
      refine (hu _ ⟨hφ0 a, (hφ1 a).le⟩ _ ⟨hφ0 b, (hφ1 b).le⟩ ?_).le
      rw [Real.dist_eq, abs_lt]
      have h1 := hmono ha.1
      have h2 := hmono ha.2
      have h3 := hmono hb.1
      have h4 := hmono hb.2
      constructor <;> linarith
    linarith
  set m : ℝ≥0 × ℝ≥0 → ℤ := fun p => ⌊(φ p.1 + φ p.2)/2/η⌋ with hm
  refine Finite.of_finite_image (f := m) ((finite_Icc (0 : ℤ) ⌊1/η⌋).subset ?_) ?_
  · rintro _ ⟨p, -, rfl⟩
    have h1 := hφ0 p.1
    have h2 := hφ0 p.2
    have h3 := hφ1 p.1
    have h4 := hφ1 p.2
    refine ⟨Int.floor_nonneg.2 (div_nonneg (by linarith) hη.le), Int.floor_le_floor ?_⟩
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · intro p hp p' hp' he
    by_contra hne
    have key : ∀ p p' : ℝ≥0 × ℝ≥0, p.1 < p.2 → p'.1 < p'.2 → η ≤ φ p.2 - φ p.1 →
        η ≤ φ p'.2 - φ p'.1 → p.2 ≤ p'.1 → m p < m p' := by
      intro p p' _ _ h1 h2 h
      have h3 := hmono h
      have h4 : (φ p.1 + φ p.2)/2/η + 1 ≤ (φ p'.1 + φ p'.2)/2/η := by
        rw [div_add_one hη.ne']
        exact div_le_div_of_nonneg_right (by linarith) hη.le
      have h5 := Int.floor_le_floor h4
      rw [Int.floor_add_one] at h5
      exact Int.lt_of_add_one_le h5
    have hd' := hS hp.1 hp'.1 hne
    have h1 := hlt p hp.1
    have h2 := hlt p' hp'.1
    have l1 := hlong p hp.1 hp.2
    have l2 := hlong p' hp'.1 hp'.2
    have hor : p.2 ≤ p'.1 ∨ p'.2 ≤ p.1 := by
      by_contra hno
      push Not at hno
      obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt (lt_min h1 hno.2) (lt_min hno.1 h2))
      rw [max_lt_iff] at hx1
      rw [lt_min_iff] at hx2
      exact disjoint_left.1 hd' ⟨hx1.1, hx2.1⟩ ⟨hx1.2, hx2.2⟩
    rcases hor with h | h
    · exact (key p p' h1 h2 l1 l2 h).ne he
    · exact (key p' p h2 h1 l2 l1 h).ne' he

end IGBlueprint.Lib.N36_3

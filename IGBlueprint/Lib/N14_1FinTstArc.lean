import IGBlueprint.Lib.N14_1FinTstMea
import IGBlueprint.Lib.N11_3FinSeg
import IGBlueprint.Lib.N10_9TsFinC

/-!
# Node 14.1, uniqueness: the arc of a window

`arc_eq_part`: the arc between the last visit of the level `-A` before the first visit of the level `A` is a part
of the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTst
open IGBlueprint IGBlueprint.Lib.N10_9Fin.Ts
open IGBlueprint.Lib.N10_8Fin (high_mono low_mono high_not_low not_high_low)

/-- The times of the arc. -/
theorem arc_times {f : ℝ → Sph} (hf : Continuous f) {A : ℝ} (hA : 0 < A) (h0 : f 0 = pt 0) (h1 : f 1 = pole) :
    ∃ u t : ℝ, 0 ≤ u ∧ u < t ∧ t ≤ 1 ∧ f u ∈ atLevel (-A) ∧ f t ∈ atLevel A ∧ (∀ i ∈ Icc u t, f i ∈ band 0 A) ∧
      (∀ i ∈ Ico 0 t, low A (f i)) ∧ ∀ i ∈ Ioc u t, high (-A) (f i) := by
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ f ⁻¹' {p | ¬ low A p}) :=
    isCompact_Icc.inter_right ((N10_9Fin.isClosed_not_low A).preimage hf)
  obtain ⟨t, ⟨ht, ht'⟩, htm⟩ := hS.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by
    show ¬ low A (f 1); rw [h1]; exact high_not_low (Or.inl rfl)⟩
  have ht' : ¬ low A (f t) := ht'
  have ht0 : (0 : ℝ) ≠ t := fun e => ht' (by rw [← e, h0]; exact Or.inl rfl)
  have a1 : ∀ i ∈ Ico 0 t, low A (f i) := fun i hi => by_contra fun hn =>
    absurd (htm ⟨⟨hi.1, hi.2.le.trans ht.2⟩, hn⟩) (not_le.2 hi.2)
  have a2 : ∀ i ∈ Icc 0 t, ¬ high A (f i) := by
    have h2 : Ico 0 t ⊆ f ⁻¹' {p | ¬ high A p} := fun i hi h => high_not_low h (a1 i hi)
    have h3 := closure_minimal h2 ((N10_9Fin.isClosed_not_high A).preimage hf)
    rw [closure_Ico ht0] at h3
    exact h3
  have hT : IsCompact (Icc (0 : ℝ) t ∩ f ⁻¹' {p | ¬ high (-A) p}) :=
    isCompact_Icc.inter_right ((N10_9Fin.isClosed_not_high (-A)).preimage hf)
  obtain ⟨u, ⟨hu, hu'⟩, hum⟩ := hT.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, by
    show ¬ high (-A) (f 0); rw [h0]; exact fun h => high_not_low h (Or.inl rfl)⟩
  have hu' : ¬ high (-A) (f u) := hu'
  have hut : u < t := lt_of_le_of_ne hu.2 fun e => hu' (by rw [e]; exact not_low_high (by linarith) ht')
  have b1 : ∀ i ∈ Ioc u t, high (-A) (f i) := fun i hi => by_contra fun hn =>
    absurd (hum ⟨⟨hu.1.trans hi.1.le, hi.2⟩, hn⟩) (not_le.2 hi.1)
  have b2 : ∀ i ∈ Icc u t, ¬ low (-A) (f i) := by
    have h2 : Ioc u t ⊆ f ⁻¹' {p | ¬ low (-A) p} := fun i hi h => high_not_low (b1 i hi) h
    have h3 := closure_minimal h2 ((N10_9Fin.isClosed_not_low (-A)).preimage hf)
    rw [closure_Ioc hut.ne] at h3
    exact h3
  refine ⟨u, t, hu.1, hut, ht.2, ⟨hu', b2 u ⟨le_rfl, hut.le⟩⟩, ⟨a2 t ⟨ht.1, le_rfl⟩, ht'⟩, fun i hi => ?_, a1, b1⟩
  show ¬ high (0 + A) (f i) ∧ ¬ low (0 - A) (f i)
  rw [zero_add, zero_sub]
  exact ⟨a2 i ⟨hu.1.trans hi.1, hi.2⟩, b2 i hi⟩

/-- **The arc is a part of the chord.** -/
theorem arc_eq_part {c : Curve} (hc : halfChord c) {A : ℝ} (hA : 0 < A) :
    ∃ u t : ℝ, 0 ≤ u ∧ u < t ∧ t ≤ 1 ∧ c.run u ∈ atLevel (-A) ∧ c.run t ∈ atLevel A ∧ (∀ i ∈ Icc u t, c.run i ∈ band 0 A) ∧
      (∀ i ∈ Ico 0 t, low A (c.run i)) ∧ (∀ i ∈ Ioc u t, high (-A) (c.run i)) ∧ arc A c = c.part u t := by
  obtain ⟨u, t, hu, hut, ht, l1, l2, l3, l4, l5⟩ := arc_times (N17_2Window.continuous_run c) hA hc.1 hc.2.1
  refine ⟨u, t, hu, hut, ht, l1, l2, l3, l4, l5, ?_⟩
  have hF : ContinuousOn c.run unitInterval := (N17_2Window.continuous_run c).continuousOn
  have ht0 : 0 < t := hu.trans_lt hut
  have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have it : t ∈ unitInterval := ⟨ht0.le, ht⟩
  have iu : u ∈ unitInterval := ⟨hu, hut.le.trans ht⟩
  have e1 : c.through (atLevel A) = N11_3Fin.seg c.run 0 t := by
    conv_lhs => rw [N11_3Fin.seg_run c]
    refine (N11_3Fin.seg_through_eq hF i0 i1 (N14_1.isClosed_atLevel A) it (fun y hy hyt h => ?_) ?_).trans ?_
    · rw [show (0 : ℝ) + (1 - 0) * y = y by ring] at h
      exact h.2 (l4 y ⟨hy.1, hyt⟩)
    · rwa [show (0 : ℝ) + (1 - 0) * t = t by ring]
    · rw [show (0 : ℝ) + (1 - 0) * t = t by ring]
  have hx : (t - u) / t ∈ unitInterval := ⟨div_nonneg (sub_pos.2 hut).le ht0.le, (div_le_one ht0).2 (by linarith)⟩
  have ex : t + (0 - t) * ((t - u) / t) = u := by field_simp; ring
  have e2 : (N11_3Fin.seg c.run t 0).through (atLevel (-A)) = N11_3Fin.seg c.run t u := by
    refine (N11_3Fin.seg_through_eq hF it i0 (N14_1.isClosed_atLevel (-A)) hx (fun y hy hyt h => ?_) ?_).trans ?_
    · have h3 : y * t < t - u := (lt_div_iff₀ ht0).1 hyt
      exact h.1 (l5 _ ⟨by nlinarith, by nlinarith [hy.1]⟩)
    · rwa [ex]
    · rw [ex]
  unfold arc
  rw [e1, N11_3Fin.seg_rev hF i0 it, e2, N11_3Fin.seg_rev hF it iu]
  rfl

end IGBlueprint.Lib.N14_1FinTst

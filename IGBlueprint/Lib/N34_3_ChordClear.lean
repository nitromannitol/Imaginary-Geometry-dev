import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N6_3FinishMiss
import IGBlueprint.Lib.N34_3_Parameters

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N34_3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- A point of the closed half plane which is neither interior nor the pole is real. -/
theorem real_of_mem_closure_half {p : Sph} (h : p ∈ closure half) (hn : p ≠ pole)
    (hi : p ∉ half) : ∃ x : ℝ, p = realPt x := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hn
  | coe w =>
    have he : IsOpenEmbedding (fun z : ℂ => (z : OnePoint ℂ)) := OnePoint.isOpenEmbedding_coe
    have hw : w ∈ closure H := by
      have h1 := he.isOpenMap.preimage_closure_eq_closure_preimage he.continuous half
      have h2 : w ∈ (fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' closure half := h
      rw [h1] at h2
      have h3 : (fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' half = H :=
        preimage_image_eq H he.injective
      rwa [h3] at h2
    have h0 : 0 ≤ w.im := by
      have hc : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
      have hs : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz =>
        le_of_lt (show (0 : ℝ) < z.im from hz)
      exact closure_minimal hs hc hw
    have h1 : w.im ≤ 0 := by
      by_contra hh
      push Not at hh
      exact hi ⟨w, hh, rfl⟩
    have h2 : w.im = 0 := le_antisymm h1 h0
    refine ⟨w.re, ?_⟩
    show ((w : ℂ) : OnePoint ℂ) = (((w.re : ℂ)) : OnePoint ℂ)
    exact congrArg _ (Complex.ext (by simp) (by simp [h2]))

/-- The transit between the walls is a simple chord through the open half plane. -/
theorem ChordClear (k : ℝ) (hk : 0 < k) (hu : k ≤ 2) :
    ∀ᵐ c ∂chordal k (Word.adjacent (-k/2) (-k/2)),
      c.Simple ∧ c.start = pt 0 ∧ c.finish = pole ∧ c.openTrace ⊆ half := by
  have h2 : (-2 : ℝ) < -k/2 := by linarith
  have hw : (Word.adjacent (-k/2) (-k/2)).legal := N6_3FinishMiss.legal_adjacent h2 h2
  have hr : (Word.adjacent (-k/2) (-k/2)).ready := N5_2.ready_of_legal hw
  have ho : ordinary k := ⟨hk, by linarith⟩
  have ha : avoid k ≤ -k/2 := by
    show k/2 - 2 ≤ -k/2
    linarith
  have hread : ∀ s : Side, OpenReading (Word.adjacent (-k/2) (-k/2)) s s.ray (-k/2) := by
    intro s
    have hray : s.ray = (fun x : ℝ => s.sign * x) ⁻¹' Ioi 0 := rfl
    refine ⟨?_, ?_, Subset.rfl, ?_⟩
    · rw [hray]; exact isOpen_Ioi.preimage (continuous_const.mul continuous_id)
    · cases s
      · have : Side.left.ray = Iio (0 : ℝ) := by
          ext x
          simp [Side.ray, Side.sign]
        rw [this]; exact isConnected_Iio
      · have : Side.right.ray = Ioi (0 : ℝ) := by
          ext x
          simp [Side.ray, Side.sign]
        rw [this]; exact isConnected_Ioi
    · intro x _
      rw [N3_2.cum_adjacent_side _ _ _ (abs_nonneg x)]
      cases s <;> rfl
  filter_upwards [N4_5I.C3a k _ ho hr hw,
    N5_1Full.n5_1_full k _ .left _ _ ho hr (hread .left) ha,
    N5_1Full.n5_1_full k _ .right _ _ ho hr (hread .right) ha] with c hc hl hrr
  obtain ⟨hs, h0, h1, htr, -⟩ := hc
  refine ⟨hs, h0, h1, ?_⟩
  rintro p ⟨t, ht, rfl⟩
  have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have hmem : c.run t ∈ c.trace := ⟨t, htI, rfl⟩
  by_contra hi
  have hnp : c.run t ≠ pole := by
    intro h
    have : t = 1 := hs htI (right_mem_Icc.2 zero_le_one) (h.trans h1.symm)
    exact absurd this (ne_of_lt ht.2)
  obtain ⟨x, hx⟩ := real_of_mem_closure_half (htr hmem) hnp hi
  have hxt : x ∈ c.realTrace := by
    show realPt x ∈ c.trace
    rw [← hx]; exact hmem
  have hx0 : x = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine hl.le_bot ⟨hxt, ?_⟩
      show 0 < Side.left.sign * x
      simp only [Side.sign]
      linarith
    · refine hrr.le_bot ⟨hxt, ?_⟩
      show 0 < Side.right.sign * x
      simp only [Side.sign]
      linarith
  have : t = 0 := by
    refine hs htI (left_mem_Icc.2 zero_le_one) ?_
    rw [hx, hx0]
    exact h0.symm
  exact absurd this (ne_of_gt ht.1)

end IGBlueprint.Lib.N34_3

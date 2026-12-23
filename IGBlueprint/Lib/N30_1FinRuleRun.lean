import IGBlueprint.Lib.N30_1FinRule

/-!
# Node 30.1: a common arc has a common germ (`GoalRun`)

The change of time `y⁻¹ ∘ x` is continuous and injective on a short interval, hence strictly
monotone; the middle time gives the germ.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- The time change of a compact arc into a simple compact arc is continuous. -/
theorem contOn_time {x y : ℝ → ℂ} {c d : ℝ} (hy : ContinuousOn y (Icc c d))
    (hi : InjOn y (Icc c d)) {R : ℝ → ℝ} {S : Set ℝ} (hx : ContinuousOn x S)
    (hm : MapsTo R S (Icc c d)) (hR : ∀ r ∈ S, y (R r) = x r) : ContinuousOn R S := by
  have hemb : IsClosedEmbedding ((Icc c d).domRestrict y) :=
    (continuousOn_iff_continuous_domRestrict.1 hy).isClosedEmbedding (injOn_iff_injective.1 hi)
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun r : S => (⟨R r, hm r.2⟩ : Icc c d) := by
    rw [hemb.isInducing.continuous_iff]
    refine (continuousOn_iff_continuous_domRestrict.1 hx).congr fun r => ?_
    exact (hR r r.2).symm
  exact continuous_subtype_val.comp h1

theorem goalRun : GoalRun := by
  intro x y hx hy hloc a b c d hab _ hsub hinj
  obtain ⟨δ, hδ, -, hi⟩ := hloc a
  set w := min b (a + δ) with hw
  have haw : a < w := lt_min hab (by linarith)
  have hIb : Icc a w ⊆ Icc a b := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hId : Icc a w ⊆ Icc (a - δ) (a + δ) := Icc_subset_Icc (by linarith) (min_le_right _ _)
  have hex : ∀ r, ∃ q, r ∈ Icc a w → q ∈ Icc c d ∧ y q = x r := fun r => by
    by_cases hr : r ∈ Icc a w
    · obtain ⟨q, hq, h⟩ := hsub (mem_image_of_mem x (hIb hr))
      exact ⟨q, fun _ => ⟨hq, h⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose R hR using hex
  have hRc : ContinuousOn R (Icc a w) := contOn_time hy.continuousOn hinj hx.continuousOn
    (fun r hr => (hR r hr).1) fun r hr => (hR r hr).2
  have hRi : InjOn R (Icc a w) := fun p hp q hq he =>
    hi (hId hp) (hId hq) (by rw [← (hR p hp).2, ← (hR q hq).2, he])
  have hwb : w ≤ b := min_le_left _ _
  have hs : (a + w) / 2 ∈ Icc a w := ⟨by linarith, by linarith⟩
  refine ⟨(a + w) / 2, ⟨by linarith, by linarith⟩, R ((a + w) / 2), (hR _ hs).1, ?_⟩
  have hJ : Icc ((a + w) / 2 - (w - a) / 2) ((a + w) / 2 + (w - a) / 2) = Icc a w := by
    congr 1 <;> ring
  rcases hRc.strictMonoOn_of_injOn_Icc' haw.le hRi with hm | hm
  · refine Or.inl ⟨(w - a) / 2, by linarith, R, rfl, ?_, ?_, ?_⟩ <;> rw [hJ]
    · exact hRc
    · exact hm
    · exact fun r hr => (hR r hr).2
  · refine Or.inr ⟨(w - a) / 2, by linarith, fun r => -R r, rfl, ?_, ?_, ?_⟩ <;> rw [hJ]
    · exact hRc.neg
    · exact fun p hp q hq hpq => neg_lt_neg (hm hp hq hpq)
    · intro r hr
      show y (- -R r) = x r
      rw [neg_neg, (hR r hr).2]

end IGBlueprint.Lib.N30_1Fin

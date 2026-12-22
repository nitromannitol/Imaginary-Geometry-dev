import IGBlueprint.S33VisitsData

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 04: a compact set survives the stop iff it survives an early winner. -/

namespace IGBlueprint.Lib.N33_2

theorem Cover {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (K : Set ℂ) (hK : IsCompact K) :
    ∀ᵐ x ∂P, ∀ᶠ N : ℕ in atTop,
      (K ⊆ points (e.atTime S x) ↔ ∃ j < N, (S x < e.cursor j x ∧ e.cursor j x < e.T x ∧
       (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
       (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧
        K ⊆ points (e.atTime (e.cursor j) x)) := by
  filter_upwards [he.2, hl] with x hx hlt
  have hSfin : S x ≠ ⊤ := ne_top_of_lt hlt
  have hsS : ((S x).toNNReal : ℝ≥0∞) = S x := ENNReal.coe_toNNReal hSfin
  have hsT : ((S x).toNNReal : ℝ≥0∞) < e.T x := by rwa [hsS]
  have hmono : ∀ a : ℝ≥0, (a:ℝ≥0∞) < e.T x → ∀ b ≤ a, e.survivor a x ≤ e.survivor b x :=
    fun a ha => (hx.2 a ha).2.1
  have hback : ∀ j, S x < e.cursor j x → e.cursor j x < e.T x →
      K ⊆ points (e.atTime (e.cursor j) x) → K ⊆ points (e.atTime S x) := by
    intro j h1 h2 h3
    have hc : e.cursor j x ≠ ⊤ := ne_top_of_lt h2
    have hle := hmono (e.cursor j x).toNNReal (by rwa [ENNReal.coe_toNNReal hc]) (S x).toNNReal
      (ENNReal.toNNReal_mono hc h1.le)
    exact h3.trans hle
  by_cases hKs : K ⊆ points (e.atTime S x)
  · obtain ⟨t, hst, htT, hKt⟩ := (hx.2 _ hsT).2.2.1 K hKs hK
    obtain ⟨i, hi1, hi2⟩ := (hx.2 _ hsT).2.2.2 t hst htT
    rw [hsS] at hi1
    filter_upwards [eventually_gt_atTop i] with N hN
    refine ⟨fun _ => ?_, fun _ => hKs⟩
    obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image
      ((Finset.range N).filter fun k => S x < e.cursor k x) (fun k => e.cursor k x)
      ⟨i, by simp [hN, hi1]⟩
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hex : ∃ j, j < N ∧ S x < e.cursor j x ∧ e.cursor j x = e.cursor k x :=
      ⟨k, hk.1, hk.2, rfl⟩
    obtain ⟨hjN, hjS, hjk⟩ := Nat.find_spec hex
    have hmin : ∀ i' < N, S x < e.cursor i' x → e.cursor (Nat.find hex) x ≤ e.cursor i' x := by
      intro i' hi' h
      rw [hjk]
      exact hkmin i' (by simp [hi', h])
    have hjt : e.cursor (Nat.find hex) x < (t:ℝ≥0∞) := lt_of_le_of_lt (hmin i hN hi1) hi2
    have hjT := hjt.trans htT
    refine ⟨Nat.find hex, hjN, ⟨hjS, hjT, hmin, fun i' hi' heq => ?_⟩, ?_⟩
    · exact Nat.find_min hex hi' ⟨hi'.trans hjN, heq ▸ hjS, heq.trans hjk⟩
    · exact hKt.trans (hmono t htT _ (by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hjt.le))
  · filter_upwards with N
    exact ⟨fun h => (hKs h).elim, fun ⟨j, _, ⟨h1, h2, _⟩, h3⟩ => hback j h1 h2 h3⟩

end IGBlueprint.Lib.N33_2

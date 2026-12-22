import IGBlueprint.Lib.N33_2_Winner

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 19: the lagged winner event is read from the raw record. -/

namespace IGBlueprint.Lib.N33_2

/-- A time is the infimum of the rational times above it. -/
theorem iInf_rat_above (a : ℝ≥0∞) :
    (⨅ q : ℚ, if a ≤ (Real.toNNReal q : ℝ≥0∞) then (Real.toNNReal q : ℝ≥0∞) else ⊤) = a := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_iInf fun q => ?_)
  · obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
    have := iInf_le (fun q : ℚ => if a ≤ (Real.toNNReal q : ℝ≥0∞)
      then (Real.toNNReal q : ℝ≥0∞) else ⊤) q
    rw [if_pos h1.le] at this
    exact absurd (lt_of_le_of_lt this h2) (lt_irrefl _)
  · split_ifs with h
    · exact h
    · exact le_top

theorem RawLag {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (d : ℝ≥0) (_hd : 0 < d) (N j : ℕ)
    (hj : j < N) (K : Set ℂ) (hK : IsCompact K) :
    Known P (observed (e.raw (e.cursor j))) {x | (S x < e.cursor j x ∧ e.cursor j x < e.T x ∧
       (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
       (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧ e.cursor j x < S x + (d : ℝ≥0∞) ∧
        K ⊆ points (e.atTime (e.cursor j) x)} := by
  have hW := Winner U P e he F hf S hs hl N j hj univ MeasurableSet.univ K hK
  have hG : ∀ q : ℚ, ∃ G : Set (ℝ≥0∞ × Y), MeasurableSet G ∧ ∀ᵐ x ∂P,
      (S x ≤ (Real.toNNReal q : ℝ≥0∞) ∧ S x < e.cursor j x ∧ e.cursor j x < e.T x) ↔
        e.raw (e.cursor j) x ∈ G := by
    intro q
    obtain ⟨B, ⟨G, hGm, hGB⟩, hae⟩ := Earlier U P e he F hf S hs hl j
      {x | S x ≤ (Real.toNNReal q : ℝ≥0∞)} (hs.measurableSet_le' (Real.toNNReal q))
    refine ⟨G, hGm, hae.mono fun x hx => ?_⟩
    rw [← hGB] at hx
    exact hx
  choose G hGm hGae using hG
  obtain ⟨Sh, hSh⟩ : ∃ Sh : ℝ≥0∞ × Y → ℝ≥0∞, Sh = fun y =>
      ⨅ q : ℚ, if y ∈ G q then (Real.toNNReal q : ℝ≥0∞) else ⊤ := ⟨_, rfl⟩
  have hShm : Measurable Sh := by
    rw [hSh]
    exact Measurable.iInf fun q => Measurable.ite (hGm q) measurable_const measurable_const
  have hA : MeasurableSet {y : ℝ≥0∞ × Y | y.1 < Sh y + (d : ℝ≥0∞)} :=
    measurableSet_lt measurable_fst (hShm.add measurable_const)
  have hraw : Known P (observed (e.raw (e.cursor j)))
      (e.raw (e.cursor j) ⁻¹' {y : ℝ≥0∞ × Y | y.1 < Sh y + (d : ℝ≥0∞)}) :=
    ⟨_, ⟨_, hA, rfl⟩, .of_forall fun _ => Iff.rfl⟩
  refine known_ae (known_inter hW hraw) ?_
  filter_upwards [ae_all_iff.2 hGae] with x hx
  have hS : S x < e.cursor j x → e.cursor j x < e.T x → Sh (e.raw (e.cursor j) x) = S x := by
    intro h1 h2
    rw [hSh]
    refine Eq.trans (iInf_congr fun q => ?_) (iInf_rat_above (S x))
    have : e.raw (e.cursor j) x ∈ G q ↔ S x ≤ (Real.toNNReal q : ℝ≥0∞) :=
      (hx q).symm.trans ⟨fun h => h.1, fun h => ⟨h, h1, h2⟩⟩
    simp only [this]
  have hfst : (e.raw (e.cursor j) x).1 = e.cursor j x := rfl
  simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_univ, true_and, hfst]
  constructor
  · rintro ⟨hw, hlag, hKc⟩
    exact ⟨⟨hw, hKc⟩, by rwa [hS hw.1 hw.2.1]⟩
  · rintro ⟨⟨hw, hKc⟩, hlag⟩
    rw [hS hw.1 hw.2.1] at hlag
    exact ⟨hw, hlag, hKc⟩

end IGBlueprint.Lib.N33_2

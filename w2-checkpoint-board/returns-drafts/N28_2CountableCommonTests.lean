import IGBlueprint.Lib.N28_2DominatedCommonRule

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Simultaneous original LocalRule for all ordered pairs of a
countable recruited family, and all fixed observation-window and
argument-sheet tests in a countable list. The indices can be
chosen from the same actual field and receiver later. -/
theorem ae_countable_common_tests {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Countable ι] {X : ι→Type*} [∀ i,MeasurableSpace (X i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ : (i : ι)→Measure (X i)) [∀ i,IsProbabilityMeasure (μ i)]
    (Y : (i : ι)→Ω→X i) (hY : ∀ i,AEMeasurable (Y i) P)
    (hAC : ∀ i,P.map (Y i)≪μ i)
    {k : ℝ} (hk : flowing k) (b : ι→Background) (p : ι→Seed) (θ : ι→ℝ)
    (h : (i : ι)→X i→Fld (b i).U) (γ : (i : ι)→X i→Ray)
    (O : ℕ→Window) (l : ι→ℕ→ℕ→Sheet) (valid : ι→ℕ→ℕ→Prop)
    (hOn : ∀ i n a,valid i n a→OnSheet (μ i) k (b i) (p i) (θ i) (h i) (γ i) (O n) (l i n a))
    (T : GatePair→Set HField) (ht : Typical k T) :
    ∀ᵐ x∂P,∀ i j n a b',valid i n a→valid j n b'→
      (l i n a).field (O n) (p i) (h i (Y i x))=(l j n b').field (O n) (p j) (h j (Y j x))→
      ∀ (m₁ m₂ : ℤ) (s t : ℝ),
        let A := Passage.fromRay (b i).U (l i n a).z (γ i (Y i x)) (p i) (θ i) m₁
        let B := Passage.fromRay (b j).U (l j n b').z (γ j (Y j x)) (p j) (θ j) m₂
        A.freshAt B s t→A.pos s∈points (O n)→
        (l i n a).marked (b i).U (γ i (Y i x)) s m₁→
        (l j n b').marked (b j).U (γ j (Y j x)) t m₂→
          LocalRule k T ((l i n a).field (O n) (p i) (h i (Y i x))) A B s t := by
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro j
  apply ae_all_iff.2
  intro n
  apply ae_all_iff.2
  intro a
  apply ae_all_iff.2
  intro b'
  by_cases hi : valid i n a
  · by_cases hj : valid j n b'
    · let Z := fun x=>(Y i x,Y j x)
      have hZ : AEMeasurable Z P := (hY i).prodMk (hY j)
      haveI : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
      have h₁ : (P.map Z).map Prod.fst≪μ i := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hZ]
        exact hAC i
      have h₂ : (P.map Z).map Prod.snd≪μ j := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hZ]
        exact hAC j
      have hRule := ae_dominated_common_rule h₁ h₂ hk (hOn i n a hi) (hOn j n b' hj) T ht
      filter_upwards [ae_of_ae_map hZ hRule] with x hx _ _ hField m₁ m₂ s t hPair hPos hMark₁ hMark₂
      exact hx hField m₁ m₂ s t hPair hPos hMark₁ hMark₂
    · exact ae_of_all _ (fun x hi' hj'=>False.elim (hj hj'))
  · exact ae_of_all _ (fun x hi'=>False.elim (hi hi'))

end IGBlueprint.Lib.N28_2

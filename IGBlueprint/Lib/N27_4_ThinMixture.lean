import IGBlueprint.Lib.N27_4SingleFiber
import IGBlueprint.Lib.N27_4_CutFiber

/-! A property of almost every conditional law holds for one index of the mixture (Node 27.4, card 128). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem thin_mixture {Z : Type} [MeasurableSpace Z]
    {P : Measure HField} [IsProbabilityMeasure P] {R : HField → Z} (hr : Measurable R)
    {I : ℕ → Type} {Y : (n : ℕ) → I n → Type}
    [my : ∀ n i, MeasurableSpace (Y n i)]
    (L : ∀ n i, Measure (Y n i)) (T : ∀ n i, HField → Y n i)
    (E : (n : ℕ) → I n → Set HField) (he : ∀ n i, MeasurableSet (E n i))
    (ht : ∀ n i, AEMeasurable (T n i) (P.restrict (E n i)))
    {G : Set HField} (hpos : 0 < P G)
    (hgood : ∀ᵐ x ∂P, x ∈ G → ∀ᶠ n in atTop, ∀ i : I n,
      let Q := condDistrib id R P (R x)
      (∀ᵐ y ∂Q, y ∈ E n i) ∧ AEMeasurable (T n i) Q ∧ L n i ≪ Q.map (T n i)) :
    ∃ n, ∀ i : I n, L n i ≪ (P.restrict (E n i)).map (T n i) := by
  by_contra hcon
  push_neg at hcon
  choose i hi using hcon
  have hw : ∀ n, ∃ D : Set (Y n (i n)), MeasurableSet D ∧
      (P.restrict (E n (i n))).map (T n (i n)) D = 0 ∧ L n (i n) D ≠ 0 := by
    intro n
    by_contra h
    refine hi n (Measure.AbsolutelyContinuous.mk fun D hD h0 => ?_)
    by_contra h1
    exact h ⟨D, hD, h0, h1⟩
  choose D hD h0 h1 using hw
  have hall : ∀ᵐ y ∂P, ∀ n, y ∈ E n (i n) → T n (i n) y ∉ D n := by
    refine ae_all_iff.2 fun n => ?_
    have h := h0 n
    rw [Measure.map_apply_of_aemeasurable (ht n (i n)) (hD n)] at h
    exact (ae_restrict_iff' (he n (i n))).1 (measure_eq_zero_iff_ae_notMem.1 h)
  have hcd := ae_of_ae_map hr.aemeasurable (ae_ae_condDistrib_id hr.aemeasurable hall)
  obtain ⟨x, hxG, hx1, hx2⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae (hgood.and hcd))
  obtain ⟨n, hn⟩ := (hx1 hxG).exists
  obtain ⟨q1, q2, q3⟩ := hn (i n)
  refine h1 n (q3 ?_)
  rw [Measure.map_apply_of_aemeasurable q2 (hD n)]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [q1, hx2] with y hy1 hy2
  exact hy2 n hy1

end IGBlueprint.Lib.N27_4

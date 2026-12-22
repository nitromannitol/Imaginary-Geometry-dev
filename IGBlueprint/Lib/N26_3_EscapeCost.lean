import IGBlueprint.Lib.N26_3_CostBarrier

/-! 26.3: sets of a thick domain that leave every compact set have capacity tending to infinity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem escape_cost {U : Window} (hb : thickBoundary U) {x : ℂ} (hx : x ∈ points U)
    {K : ℕ → Set ℂ}
    (hK : ∀ n, IsCompact (K n) ∧ K n ⊆ points U ∧ IsPreconnected (K n) ∧ x ∈ K n)
    (hex : ∀ L : Set ℂ, IsCompact L → L ⊆ points U → ∀ᶠ n in atTop, ¬ K n ⊆ L) :
    Tendsto (fun n => capacity U (K n)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  choose V hVo hpV hVc using fun p : ((onSphere U)ᶜ : Set Sph) => cost_barrier hb hx M p.2
  have hOo : IsOpen (⋃ p, V p) := isOpen_iUnion hVo
  have hCc : IsCompact (⋃ p, V p)ᶜ := hOo.isClosed_compl.isCompact
  have hCU : (⋃ p, V p)ᶜ ⊆ onSphere U := fun s hs => by
    by_contra h
    exact hs (mem_iUnion.2 ⟨⟨s, h⟩, hpV ⟨s, h⟩⟩)
  set L := pt ⁻¹' (⋃ p, V p)ᶜ with hL
  have hLim : pt '' L = (⋃ p, V p)ᶜ :=
    image_preimage_eq_of_subset (hCU.trans (image_subset_range _ _))
  have hLc : IsCompact L := by
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.2 ?_
    change IsCompact (pt '' L)
    rw [hLim]
    exact hCc
  have hLU : L ⊆ points U := fun w hw => by
    obtain ⟨v, hv, he⟩ := hCU hw
    exact OnePoint.coe_injective he ▸ hv
  filter_upwards [hex L hLc hLU] with n hn
  obtain ⟨y, hyK, hyL⟩ := not_subset.1 hn
  have hyO : pt y ∈ ⋃ p, V p := by
    by_contra h
    exact hyL h
  obtain ⟨p, hp⟩ := mem_iUnion.1 hyO
  exact hVc p _ (hK n).1 (hK n).2.1 (hK n).2.2.1 (hK n).2.2.2 ⟨pt y, ⟨y, hyK, rfl⟩, hp⟩

end IGBlueprint.Lib.N26_3

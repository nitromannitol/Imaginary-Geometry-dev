import IGBlueprint.Lib.N53_5FinDefs

/-!
# Node 53.5: the other components, and the two lines

`boundStep`: below eight a third component lies in the gap, whose components are bounded; from eight on there is no third component.
`wallStep`: the gap is not empty, so the lines are distinct; at the smallest force the upper wall is the next sheet of the lower one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero lineArc_one lineArc_mid Icc_cases pk packed_trace mem_closure_upSet mem_closure_downSet
  mem_range_of_notMem lineArc_mem lineArc_continuousOn lineArc_range)
open IGBlueprint.Lib.N48_4Fin (line_iff)

/-- **The other components.** -/
theorem boundStep : BoundStep := by
  intro K p d X hs hf h8 A hA h1 h2
  have la := (line_iff.1 hs.1).2
  have lc := (line_iff.1 hs.2.1).2
  obtain ⟨-, -, -, -, c1, c2, -, -, b1, b2, -⟩ := hf
  have hAs : A ⊆ X.onLogᶜ := by obtain ⟨z, -, rfl⟩ := hA; exact connectedComponentIn_subset _ _
  have hAc : IsPreconnected A := by obtain ⟨z, -, rfl⟩ := hA; exact isPreconnected_connectedComponentIn
  -- two components with a common point are equal
  have key : ∀ {U : Set ℂ}, IsComp X.onLogᶜ U → ∀ z ∈ A, z ∈ U → A = U := by
    rintro _ ⟨y, hy, rfl⟩ z hz hzU
    obtain ⟨w, hw, rfl⟩ := hA
    rw [connectedComponentIn_eq hz, connectedComponentIn_eq hzU]
  have n1 : ∀ z ∈ A, z ∉ downSet (wallLines p d).1.pos := fun z hz h => h1 (key c1 z hz h)
  have n2 : ∀ z ∈ A, z ∉ upSet (wallLines p d).2.pos := fun z hz h => h2 (key c2 z hz h)
  have on : ∀ {e : Passage}, ProperLine e.pos → BackwardsOn X e.packedLine → ∀ t, e.pos t ∈ X.onLog := fun {e} he hb t => by
    refine hb.1 ?_
    rw [packed_trace he]
    have h3 : pk (e.pos t) ∈ lineArc e.pos '' Ioo 0 1 := by rw [lineArc_range]; exact mem_image_of_mem _ ⟨t, rfl⟩
    exact mem_image_of_mem _ (image_mono Ioo_subset_Icc_self h3)
  rcases lt_or_ge K 8 with hK | hK
  · have hG : A ⊆ sectorInterior p d := fun z hz => by
      constructor
      · by_contra h
        obtain ⟨t, rfl⟩ := mem_range_of_notMem la h (n1 z hz)
        exact hAs hz (on la b1 t)
      · by_contra h
        obtain ⟨t, rfl⟩ := mem_range_of_notMem lc (n2 z hz) h
        exact hAs hz (on lc b2 t)
    obtain ⟨z, hz, e⟩ := hA
    have hzA : z ∈ A := e ▸ mem_connectedComponentIn hz
    exact (((hs.2.2.2.2.2.2 hK).2 _ ⟨z, hG hzA, rfl⟩).isBounded.subset subset_closure).subset
      (hAc.subset_connectedComponentIn hzA hG)
  · exfalso
    obtain ⟨z, hz, e⟩ := hA
    have hzA : z ∈ A := e ▸ mem_connectedComponentIn hz
    refine hz ?_
    show packed z ∈ X.trace
    rw [h8 hK]
    exact .inr (.inr ⟨z, ⟨(mem_closure_upSet la).2 (n1 z hzA), (mem_closure_downSet lc).2 (n2 z hzA)⟩, rfl⟩)

/-- The line as an arc. -/
theorem packedLine_eq (a : Passage) : a.packedLine = Curve.ofFun fun t => pt (lineArc a.pos t) := by
  unfold Passage.packedLine
  congr 1
  funext t
  unfold lineArc
  split_ifs <;> rfl

/-- The projection of a line. -/
theorem map_line {a : Passage} (ha : ProperLine a.pos) :
    a.packedLine.map expPacked = Curve.ofFun fun t => expPacked (pt (lineArc a.pos t)) := by
  rw [packedLine_eq]
  refine N62_7Fin.map_ofFun (OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn ha)) ?_
  refine N42_4Fin.expPacked_cont.comp (lineArc_continuousOn ha) fun t ht => ?_
  rcases Icc_cases ht with rfl | rfl | h
  · rw [lineArc_zero]; exact .inr (.inr rfl)
  · rw [lineArc_one]; exact .inr (.inl rfl)
  · exact .inl (lineArc_mem h)

/-- **The two lines.** -/
theorem wallStep : WallStep := by
  intro K p hp
  filter_upwards [N46_3Fin.one_ae hp, N48_6Fin.shf_wall hp (π/2)] with x a1 a2
  have la := a1.str.la
  have lc := a1.str.lc
  refine ⟨fun e => ?_, fun hr => ?_⟩
  · obtain ⟨z, h1, h2⟩ := a1.shape.2.2.1
    have hT : range (wallLines p (sectorWalls p x.rep)).1.pos = range (wallLines p (sectorWalls p x.rep)).2.pos := by
      have h3 : ∀ {a c : Passage}, ProperLine a.pos → ProperLine c.pos → a.packedLine = c.packedLine → range a.pos ⊆ range c.pos := by
        rintro a c ha hc e _ ⟨t, rfl⟩
        have h4 : pk (a.pos t) ∈ lineArc a.pos '' Ioo 0 1 := by rw [lineArc_range]; exact mem_image_of_mem _ ⟨t, rfl⟩
        have h5 : pt (pk (a.pos t)) ∈ a.packedLine.trace := by
          rw [packed_trace ha]; exact mem_image_of_mem _ (image_mono Ioo_subset_Icc_self h4)
        rw [e, packed_trace hc] at h5
        obtain ⟨_, ⟨s, hs, rfl⟩, h6⟩ := h5
        have h6 := OnePoint.coe_injective h6
        have hs' := N29_5Fin.mem_Ioo_of_Diam hs (h6 ▸ N29_5Fin.pk_mem _)
        rw [lineArc_mid hs'] at h6
        exact ⟨_, N29_5Fin.pk_injective h6⟩
      exact (h3 la lc e).antisymm (h3 lc la e.symm)
    have h7 : z ∈ downSet (wallLines p (sectorWalls p x.rep)).2.pos := h2
    have h8 : z ∈ upSet (wallLines p (sectorWalls p x.rep)).1.pos := h1
    have h9 : upSet (wallLines p (sectorWalls p x.rep)).1.pos = upSet (wallLines p (sectorWalls p x.rep)).2.pos := by
      unfold upSet; rw [hT]
    rw [h9] at h8
    exact Set.disjoint_left.1 lc.sides.2.2.1 h8 h7
  · obtain ⟨hσ, -⟩ := N40_3Fin.sigma_facts hp
    have h2 : p.r / p.σ = π := by
      rw [hr, show period p.q / 2 = π * p.σ by show 2 * π * chi p.q / 2 = π * chi p.q; ring, mul_div_cancel_right₀ _ hσ.ne']
    have h3 : originRay p (3 * π / 2) x.rep = originRay p (π / 2) (shift x.rep (((1 : ℤ) : ℝ) * p.r)) := by
      rw [show 3 * π / 2 = π / 2 + p.r / p.σ by rw [h2]; ring, N40_4Fin.originRay_add hσ]
    have h4 : (wallLines p (sectorWalls p x.rep)).2.pos = deck 1 ∘ (wallLines p (sectorWalls p x.rep)).1.pos := by
      have := (a2 1).pos
      rw [← h3] at this
      exact this
    show (wallLines p (sectorWalls p x.rep)).1.packedLine.map expPacked = (wallLines p (sectorWalls p x.rep)).2.packedLine.map expPacked
    rw [map_line la, map_line lc]
    refine N1_2.ofFun_congr fun t ht => ?_
    rcases Icc_cases ht with rfl | rfl | h
    · rw [lineArc_zero, lineArc_zero]
    · rw [lineArc_one, lineArc_one]
    · rw [lineArc_mid h, lineArc_mid h, h4, N34_5FinPrj.expPacked_pk, N34_5FinPrj.expPacked_pk]
      exact congrArg pt (N29_1.exp_deck 1 _).symm

end IGBlueprint.Lib.N53_5Fin

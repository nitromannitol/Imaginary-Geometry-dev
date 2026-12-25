import MoT.S28K1E

/-!
# Piece 28.K1, proof, part 6: the components of the complement of the two projected walls

`isComp_iff`: they are the projections of the components of the band between the walls of one lift, and of the band between the upper wall
and the next sheet of the lower wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below below_deck deck_zero_comp mem_range_of_notMem Gap)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (below_trans proper_deck)

variable {a c : Passage} {e i e' i' : ℝ → ℝ}

theorem cont_proj : Continuous proj := OnePoint.continuous_coe.comp Complex.continuous_exp

theorem open_proj : IsOpenMap proj := OnePoint.isOpenEmbedding_coe.isOpenMap.comp Complex.isOpenMap_exp

theorem injOn_proj {S : Set ℂ} (h : InjOn Complex.exp S) : InjOn proj S := fun _ hx _ hy he => h hx hy (OnePoint.coe_injective he)

/-- In a disjoint union of two open sets the components are the components of the parts. -/
theorem comp_part {X : Type*} [TopologicalSpace X] {C S S' : Set X} (h : C = S ∪ S') (hS : IsOpen S) (hS' : IsOpen S')
    (hd : Disjoint S S') {w : X} (hw : w ∈ S) : connectedComponentIn C w = connectedComponentIn S w := by
  have hC : S ⊆ C := h ▸ subset_union_left
  refine Subset.antisymm ?_ (connectedComponentIn_mono w hC)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (hC hw)) ?_
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hS hS' hd
    ((connectedComponentIn_subset _ _).trans h.subset) ⟨w, mem_connectedComponentIn (hC hw), hw⟩

/-- An injective continuous open map carries components to components. -/
theorem image_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E : X → Y} {G : Set X} (hE : Continuous E) (ho : IsOpenMap E)
    (hG : IsOpen G) (hi : InjOn E G) {z : X} (hz : z ∈ G) : E '' connectedComponentIn G z = connectedComponentIn (E '' G) (E z) := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · exact (isPreconnected_connectedComponentIn.image _ hE.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩ (image_mono (connectedComponentIn_subset _ _))
  · set e : G → Y := fun x => E x with he
    have hei : Function.Injective e := fun x y h => Subtype.ext (hi x.2 y.2 h)
    have heo : IsOpenMap e := ho.comp hG.isOpenMap_subtype_val
    have hr : connectedComponentIn (E '' G) (E z) ⊆ range e := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := connectedComponentIn_subset _ _ hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have h1 : IsPreconnected (e ⁻¹' connectedComponentIn (E '' G) (E z)) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap hei heo hr
    have h2 := h1.image _ (continuous_subtype_val (p := (· ∈ G))).continuousOn
    obtain ⟨x, rfl⟩ := hr hw
    refine ⟨x, ?_, rfl⟩
    refine h2.subset_connectedComponentIn (x := z) ⟨⟨z, hz⟩, ?_, rfl⟩ ?_ ⟨x, hw, rfl⟩
    · exact mem_connectedComponentIn (mem_image_of_mem E hz)
    · rintro _ ⟨y, -, rfl⟩; exact y.2

/-- The complement of the two projected walls. -/
def Cpl (a c : Passage) : Region := planeRegion \ ((pj c).trace ∪ (pj a).trace)

/-- The band between the walls, and the band between the upper wall and the next sheet of the lower one. -/
abbrev band1 (a c : Passage) : Set ℂ := a.gapRegion c
abbrev band2 (a c : Passage) : Set ℂ := c.gapRegion (a.translate 1)

theorem Sec.isOpen1 (hS : Sec a c) : IsOpen (band1 a c) := N29_5Fin.isOpen_Gap hS.str.la hS.str.lc

theorem Sec.isOpen2 (hS : Sec a c) : IsOpen (band2 a c) := N29_5Fin.isOpen_Gap hS.str.lc (proper_deck hS.str.la 1)

theorem Sec.sub1 (hS : Sec a c) : band1 a c ⊆ Gap a.pos (deck 1 ∘ a.pos) := fun _ hz => ⟨hz.1, hS.str.h2.1 hz.2⟩

theorem Sec.sub2 (hS : Sec a c) : band2 a c ⊆ Gap a.pos (deck 1 ∘ a.pos) := fun _ hz => ⟨hS.str.h1.2 hz.1, hz.2⟩

theorem Sec.injGap (hS : Sec a c) : InjOn proj (Gap a.pos (deck 1 ∘ a.pos)) :=
  injOn_proj (N29_5Fin.bijOn_gap hS.str.la hS.baa).injOn

theorem Sec.disj (hS : Sec a c) : Disjoint (proj '' band1 a c) (proj '' band2 a c) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  have := hS.injGap (hS.sub2 hw) (hS.sub1 hz) e
  subst this
  exact disjoint_left.1 (N29_5Fin.disj hS.str.lc) hw.1 hz.2

theorem Sec.proj_off2 (hS : Sec a c) {z : ℂ} (hz : z ∈ band2 a c) : proj z ∉ proj '' range a.pos ∧ proj z ∉ proj '' range c.pos := by
  have la := hS.str.la
  have lc := hS.str.lc
  have hcc : Below c.pos (deck 1 ∘ c.pos) := hS.str.h2.trans (below_trans la lc hS.str.h1 1)
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, h⟩
    refine (N29_5Fin.bijOn_gap la hS.baa).mapsTo (hS.sub2 hz) (Or.inr ⟨_, ⟨t, rfl⟩, OnePoint.coe_injective h⟩)
  · rintro ⟨_, ⟨t, rfl⟩, h⟩
    obtain ⟨n, rfl⟩ := deck_exp h.symm
    rcases le_or_gt n 0 with h0 | h0
    · have h1 : Below (deck n ∘ c.pos) c.pos := by
        have := below_deck lc hcc h0; rwa [deck_zero_comp] at this
      exact h1.down (proper_deck lc n) t hz.1
    · exact ((below_trans la lc hS.str.h1 1).trans (below_deck lc hcc (show 1 ≤ n by omega))).up (proper_deck lc n) t hz.2

theorem Sec.cpl_eq (hS : Sec a c) (hc : Clk c e i) (ha : Clk a e' i') : Cpl a c = proj '' band1 a c ∪ proj '' band2 a c := by
  have la := hS.str.la
  have lc := hS.str.lc
  have hP : ∀ z, proj z ∉ proj '' range a.pos ∧ proj z ∉ proj '' range c.pos → proj z ∈ Cpl a c := fun z h => by
    refine ⟨⟨_, mem_univ _, rfl⟩, ?_⟩
    rw [hc.trace_eq, ha.trace_eq]
    have n0 : proj z ≠ pt 0 := fun h => Complex.exp_ne_zero z (OnePoint.coe_injective h)
    have n1 : proj z ≠ pole := OnePoint.coe_ne_infty _
    rintro ((h' | h' | h') | (h' | h' | h'))
    exacts [n0 h', n1 h', h.2 h', n0 h', n1 h', h.1 h']
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨⟨w, -, rfl⟩, h⟩
    rw [hc.trace_eq, ha.trace_eq] at h
    have h0 : w ∈ N29_5Fin.Slit a.pos := by
      rintro (rfl | ⟨_, ⟨t, rfl⟩, e⟩)
      · exact h (.inl (.inl rfl))
      · exact h (.inr (.inr (.inr ⟨_, ⟨t, rfl⟩, congrArg pt e⟩)))
    obtain ⟨y, hy, rfl⟩ := (N29_5Fin.bijOn_gap la hS.baa).surjOn h0
    have h1 : y ∉ range c.pos := fun ⟨t, e⟩ => h (.inl (.inr (.inr ⟨_, ⟨t, rfl⟩, by rw [e]; rfl⟩)))
    by_cases h2 : y ∈ N29_1.upSet c.pos
    · exact .inr ⟨y, ⟨h2, hy.2⟩, rfl⟩
    · refine .inl ⟨y, ⟨hy.1, ?_⟩, rfl⟩
      by_contra h3
      exact h1 (mem_range_of_notMem lc h2 h3)
  · rintro _ ⟨z, hz, rfl⟩; exact hP z (hS.proj_off hz)
  · rintro _ ⟨z, hz, rfl⟩; exact hP z (hS.proj_off2 hz)

/-- **The components of the complement of the two projected walls.** -/
theorem Sec.isComp_iff (hS : Sec a c) (hc : Clk c e i) (ha : Clk a e' i') (V : Region) : IsComp (Cpl a c) V ↔
    (∃ U, IsComp (band1 a c) U ∧ V = proj '' U) ∨ ∃ U, IsComp (band2 a c) U ∧ V = proj '' U := by
  have h := hS.cpl_eq hc ha
  have o1 := open_proj _ hS.isOpen1
  have o2 := open_proj _ hS.isOpen2
  have i1 : InjOn proj (band1 a c) := hS.injGap.mono hS.sub1
  have i2 : InjOn proj (band2 a c) := hS.injGap.mono hS.sub2
  have h' : Cpl a c = proj '' band2 a c ∪ proj '' band1 a c := h.trans (union_comm _ _)
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases h ▸ hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact .inl ⟨_, ⟨z, hz, rfl⟩, by rw [comp_part h o1 o2 hS.disj ⟨z, hz, rfl⟩, image_comp cont_proj open_proj hS.isOpen1 i1 hz]⟩
    · exact .inr ⟨_, ⟨z, hz, rfl⟩, by rw [comp_part h' o2 o1 hS.disj.symm ⟨z, hz, rfl⟩, image_comp cont_proj open_proj hS.isOpen2 i2 hz]⟩
  · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · exact ⟨proj z, h ▸ .inl ⟨z, hz, rfl⟩, by
        rw [comp_part h o1 o2 hS.disj ⟨z, hz, rfl⟩, image_comp cont_proj open_proj hS.isOpen1 i1 hz]⟩
    · exact ⟨proj z, h ▸ .inr ⟨z, hz, rfl⟩, by
        rw [comp_part h' o2 o1 hS.disj.symm ⟨z, hz, rfl⟩, image_comp cont_proj open_proj hS.isOpen2 i2 hz]⟩

/-- The upper wall and the next sheet of the lower wall are again two such walls, below the threshold case. -/
theorem Sec.next (hS : Sec a c) (H' : Str c (a.translate 1)) : Sec c (a.translate 1) := by
  refine ⟨H', .inl ⟨proper_deck hS.str.la 1, proper_deck hS.str.lc 1, below_trans hS.str.la hS.str.lc hS.str.h1 1, ?_, ?_, ?_⟩⟩
  · exact below_trans hS.str.lc (proper_deck hS.str.la 1) hS.str.h2 1
  · exact fun u v huv h => hS.str.na u v huv ((N77_2Fin.sub_trans 1).1 h)
  · exact fun u v huv h => hS.str.nc u v huv ((N77_2Fin.sub_trans 1).1 h)

/-- At the threshold the second band is empty. -/
theorem band2_empty (hS : Sec a c) {o : ℝ ≃o ℝ} (h : c.pos = (deck 1 ∘ a.pos) ∘ o) : band2 a c = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
  have h1 : c.above = (a.translate 1).above := N77_2Fin.up_congr (by rw [h, N77_2Fin.range_time]; rfl)
  have h2 : z ∈ (a.translate 1).above := h1 ▸ hz.1
  exact disjoint_left.1 (N29_5Fin.disj (proper_deck hS.str.la 1)) h2 hz.2

end MoT.S28K1

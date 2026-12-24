import IGBlueprint.Lib.N11_4TffChg
import IGBlueprint.Lib.N11_3FinAft
import IGBlueprint.Lib.N6_3FinBox

/-! # Node 11.4, the middle comparison: the common part in the half plane

`comp_pull`: a chart carries components to components. `enclosed_of`: a chord from the start stays in the closed common part until it hits a wall.
`cap_of`: the pole lies beyond the third gate, if the domain near the pole is seen from the first two gates and the pole is not on the common part. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tff
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg

theorem region_open {d : ChordData} (h : d.good) : IsOpen d.region :=
  N11_3Fin.open_img h.2.1.1 h.2.2 half_open Subset.rfl

theorem region_conn {d : ChordData} (h : d.good) : IsPreconnected d.region := h.2.1.1.2.1.2.isPreconnected

theorem inv_mem {d : ChordData} {p : Sph} (hp : p ∈ d.region) : InverseOn d.f half p ∈ half ∧ d.f (InverseOn d.f half p) = p :=
  Classical.epsilon_spec (p := fun y => y ∈ half ∧ d.f y = p) hp

/-- The inverse of a chart is continuous on the domain. -/
theorem inv_cont {d : ChordData} (h : d.good) : ContinuousOn (InverseOn d.f half) d.region := by
  refine (continuousOn_open_iff (region_open h)).2 fun O hO => ?_
  have e : d.region ∩ InverseOn d.f half ⁻¹' O = d.f '' (O ∩ half) := by
    ext p
    constructor
    · rintro ⟨hp, hO⟩
      exact ⟨_, ⟨hO, (inv_mem hp).1⟩, (inv_mem hp).2⟩
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      exact ⟨chart_mem hq', by show InverseOn d.f half (d.f q) ∈ O; rwa [inv_eq (chart_inj h) hq']⟩
  rw [e]
  exact N11_3Fin.open_img h.2.1.1 h.2.2 (hO.inter half_open) inter_subset_right

/-- **A chart carries components to components.** -/
theorem comp_pull {d : ChordData} (h : d.good) {Z W : Set Sph} (hW : ∀ p ∈ half, p ∈ W ↔ d.f p ∈ Z) {b : Sph} (hb : b ∈ half \ W) :
    inn d (connectedComponentIn (d.region \ Z) (d.f b)) = connectedComponentIn (half \ W) b := by
  have hb' : d.f b ∈ d.region \ Z := ⟨chart_mem hb.1, fun k => hb.2 ((hW b hb.1).2 k)⟩
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro p ⟨hp, hp'⟩
    have hs : connectedComponentIn (d.region \ Z) (d.f b) ⊆ d.region := (connectedComponentIn_subset _ _).trans sdiff_subset
    have h1 : IsPreconnected (InverseOn d.f half '' connectedComponentIn (d.region \ Z) (d.f b)) :=
      isPreconnected_connectedComponentIn.image _ ((inv_cont h).mono hs)
    refine h1.subset_connectedComponentIn ⟨_, mem_connectedComponentIn hb', inv_eq (chart_inj h) hb.1⟩ ?_
      ⟨_, hp', inv_eq (chart_inj h) hp⟩
    rintro _ ⟨q, hq, rfl⟩
    have hq' := inv_mem (hs hq)
    refine ⟨hq'.1, fun k => ?_⟩
    have := (hW _ hq'.1).1 k
    rw [hq'.2] at this
    exact (connectedComponentIn_subset _ _ hq).2 this
  · have hs : connectedComponentIn (half \ W) b ⊆ half := (connectedComponentIn_subset _ _).trans sdiff_subset
    refine ⟨hs hp, ?_⟩
    have h1 : IsPreconnected (d.f '' connectedComponentIn (half \ W) b) :=
      isPreconnected_connectedComponentIn.image _ ((chart_cont h).mono (hs.trans subset_closure))
    refine h1.subset_connectedComponentIn ⟨b, mem_connectedComponentIn hb, rfl⟩ ?_ ⟨p, hp, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨chart_mem (hs hq), fun k => (connectedComponentIn_subset _ _ hq).2 ((hW q (hs hq)).2 k)⟩

/-- **A chord from the start stays in the closed common part until it hits a wall.** -/
theorem enclosed_of {P : Partition 3} (hn : ∀ q ∈ closure P.common, q ∉ P.wall → P.common ∈ 𝓝[half] q)
    (h0 : pt 0 ∈ closure P.common) (hs : closure P.common ⊆ P.core '' closure half) : Enclosed P := by
  intro c hc h1
  refine Subset.trans ?_ hs
  set T := c.firstTime P.wall with hT
  have hT1 : T ≤ 1 := N2_9.firstTime_le_one c P.wall
  have hT0 : 0 ≤ T := le_csInf (insert_nonempty _ _) fun t ht => by
    rcases ht with rfl | ht
    · exact zero_le_one
    · exact ht.1.1
  have hoff : ∀ t ∈ Ico 0 T, c.run t ∉ P.wall := fun t ht k =>
    notMem_of_lt_csInf (show t < sInf _ from ht.2) ⟨0, by rintro s (rfl | hs); exacts [zero_le_one, hs.1.1]⟩
      (Or.inr ⟨⟨ht.1, ht.2.le.trans hT1⟩, k⟩)
  have hin : ∀ t ∈ Icc 0 T, c.run t ∈ closure half := fun t ht => hc ⟨t, ⟨ht.1, ht.2.trans hT1⟩, rfl⟩
  have hct : ContinuousOn c.run (Icc 0 T) := (N1_2.continuousOn_run c).mono (Icc_subset_Icc_right hT1)
  have key : c.run '' Ico 0 T ⊆ closure P.common := by
    rcases hT0.eq_or_lt with e | hpos
    · rw [← e, Ico_self, image_empty]; exact empty_subset _
    have hp : IsPreconnected (c.run '' Ico 0 T) := isPreconnected_Ico.image _ (hct.mono Ico_subset_Icc_self)
    set u : Set Sph := interior (closure P.common ∪ (closure half)ᶜ) with hu
    have h2 : c.run '' Ico 0 T ⊆ u ∪ (closure P.common)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases k : c.run t ∈ closure P.common
      · refine Or.inl ?_
        obtain ⟨O, hO, hqO, hOs⟩ := mem_nhdsWithin.1 (hn _ k (hoff t ht))
        refine mem_interior.2 ⟨O, fun p hp => ?_, hO, hqO⟩
        by_cases k' : p ∈ closure half
        · refine Or.inl (closure_mono hOs ?_)
          exact hO.inter_closure ⟨hp, k'⟩
        · exact Or.inr k'
      · exact Or.inr k
    have h3 : c.run '' Ico 0 T ∩ (u ∩ (closure P.common)ᶜ) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨t, ht, rfl⟩, hu', hk⟩
      rcases interior_subset hu' with k | k
      · exact hk k
      · exact k (hin t ⟨ht.1, ht.2.le⟩)
    rcases isPreconnected_iff_subset_of_disjoint.1 hp _ _ isOpen_interior isClosed_closure.isOpen_compl h2 h3 with k | k
    · rintro _ ⟨t, ht, rfl⟩
      exact (interior_subset (k ⟨t, ht, rfl⟩)).resolve_right fun k' => k' (hin t ⟨ht.1, ht.2.le⟩)
    · exact absurd (show c.run 0 ∈ closure P.common from (show c.run 0 = pt 0 from h1) ▸ h0) (k ⟨0, ⟨le_rfl, hpos⟩, rfl⟩)
  rw [N6_3Fin.trace_through]
  rintro _ ⟨t, ht, rfl⟩
  rcases hT0.eq_or_lt with e | hpos
  · have : t = 0 := le_antisymm (ht.2.trans e.ge) ht.1
    rw [this, show c.run 0 = pt 0 from h1]; exact h0
  · refine closure_minimal key isClosed_closure ?_
    refine (hct t ht).mono Ico_subset_Icc_self |>.mem_closure_image ?_
    rw [closure_Ico hpos.ne]; exact ht

/-- **The pole lies beyond the third gate.** -/
theorem cap_of {g : Fin 3 → Gate} (hg : ∀ i, Gt (g i)) {b : Sph} {K : Set Sph} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKh : K ⊆ half)
    (hKt : ∀ i : Fin 3, i ≠ 2 → Disjoint K (g i '' transverse)) (h2 : g 2 '' rect ⊆ K) (hp : K ∈ 𝓝[half] (pole : Sph))
    (hn : g 2 '' nea ⊆ connectedComponentIn (half \ arcs g) b) (hC : pole ∉ closure (connectedComponentIn (half \ arcs g) b)) :
    pole ∈ connectedComponentIn (closure half \ (g 2 '' transverse)) (g 2 (1 + rCenter)) := by
  have hpt : pole ∉ g 2 '' transverse := by
    rintro ⟨z, hz, e⟩
    exact (hg 2).fin (trans_sub hz) e
  obtain ⟨T, hT, hTn, hTc, hTh⟩ := half_local (q := pole) (s := K \ g 2 '' transverse)
    (inter_mem hp (mem_nhdsWithin_of_mem_nhds ((hg 2).closed_trans.isOpen_compl.mem_nhds hpt)))
  have hne : (𝓝[half] (pole : Sph)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 pole_mem_closure_half
  obtain ⟨y, hy⟩ := hne.nonempty_of_mem hTn
  have hpT : pole ∈ closure T := by
    refine mem_closure_iff_nhdsWithin_neBot.2 (hne.mono ?_)
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.2 hTn)
  set Y := connectedComponentIn (K \ g 2 '' transverse) y with hY
  have hTY : T ⊆ Y := hTc.subset_connectedComponentIn hy hT
  have hYs : Y ⊆ K \ g 2 '' transverse := connectedComponentIn_subset _ _
  have hYa : Y ⊆ half \ arcs g := fun p hp => ⟨hKh (hYs hp).1, fun k => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 k
    by_cases e : i = 2
    · subst e; exact (hYs hp).2 hi
    · exact disjoint_left.1 (hKt i e) (hYs hp).1 hi⟩
  rcases sides hKo hKc ((hg 2).open_rect rect_open Subset.rfl) h2 (hg 2).closed_trans (fun z hz k => (hg 2).rim_off hz (hKh k)) (hT hy) with
    ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
  · exfalso
    refine hC (closure_mono (hTY.trans ?_) hpT)
    rw [connectedComponentIn_eq (hn ⟨z, hz, rfl⟩)]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz' hYa
  · have hfa : g 2 '' fa ⊆ closure half \ (g 2 '' transverse) := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨subset_closure ((hg 2).maps hw.1), ?_⟩
      rintro ⟨w', hw', e⟩
      exact fa_off hw ((hg 2).inj (trans_sub hw') (rect_sub hw.1) e ▸ hw')
    have h1 : IsPreconnected (insert pole Y) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset (closure_mono hTY hpT) subset_closure)
    have h3 : IsPreconnected (insert pole Y ∪ g 2 '' fa) := h1.union (g 2 z) (Or.inr hz') ⟨z, hz, rfl⟩
      (fa_conn.image _ ((hg 2).cont.mono fun _ h => rect_sub h.1))
    have hm : (1 + rCenter : ℂ) ∈ fa := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> norm_num [rCenter]
    have h4 : insert pole Y ⊆ closure half \ (g 2 '' transverse) := by
      rintro p (rfl | hp)
      · exact ⟨pole_mem_closure_half, hpt⟩
      · exact ⟨subset_closure (hKh (hYs hp).1), (hYs hp).2⟩
    exact h3.subset_connectedComponentIn (Or.inr ⟨_, hm, rfl⟩) (union_subset h4 hfa) (Or.inl (mem_insert _ _))

end IGBlueprint.Lib.N11_4Tff

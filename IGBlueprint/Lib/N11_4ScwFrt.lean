import IGBlueprint.Lib.N11_4ScwRai
import IGBlueprint.Lib.N11_4FitChart

/-! # Node 11.4, the middle of a walk: the part before a gate

`front_front`: for two gates which lie each before the other, what is before both is joined to the second one before the first one (`side_or`, `cross_sep`).
`near_common`: near an end point of the line off the wall, the half plane belongs to the common part of a partition. `near_iff`: so one sees the same from
there in the core. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr

variable {far far' : Bool} {δ δ' : ℝ} {d : ChordData} {g g' : ℂ → Sph}

theorem front_sub (U : Region) (g : ℂ → Sph) : frontOf U g ⊆ U \ g '' transverse := connectedComponentIn_subset _ _

theorem trans_long : transverse ⊆ long := trans_sub.trans withRails_sub_long

theorem region_open (hd : d.good) : IsOpen d.region := hd.2.1.1.2.1.1

/-- A gate which is cut has a lift. -/
theorem Cuts.lift (hd : d.good) (h : Cuts far δ d g) : ∃ G, LiftOf d g G := by
  obtain ⟨G, h1, h2, h3⟩ := N11_4Tfr.exists_lift hd.2.1 hd.2.2 (h.cont.mono withRails_sub_long) fun p hp => h.inside p (rect_sub_long hp) hp.2
  exact ⟨G, h1, h2, h3⟩

/-- What lies behind the gate is not before it. -/
theorem Cuts.hi_not (hd : d.good) (h : Cuts far δ d g) {z : ℂ} (hz : z ∈ Hi) : g z ∉ frontOf d.region g := by
  obtain ⟨G, hG⟩ := h.lift hd
  intro k
  have hin := h.inside ⟨-1, 1/2⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have ho : g ⟨-1, 1/2⟩ ∉ g '' transverse := by
    rintro ⟨t, ht, e⟩
    have := h.inj (trans_long ht) (⟨by norm_num, by norm_num⟩ : (⟨-1, 1/2⟩ : ℂ) ∈ long) e
    have h0 := ht.2
    rw [this] at h0
    norm_num at h0
  have hm : g ⟨-1, 1/2⟩ ∈ frontOf d.region g := mem_connectedComponentIn ⟨hin, ho⟩
  have sub : ∀ p ∈ rect, g p = d.f (G p) := fun p hp => (hG.pic (rect_sub hp)).symm
  have hl : (⟨-1, 1/2⟩ : ℂ) ∈ Lo := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  refine cross_sep hG.cont (hG.inj h) hG.maps (fun q hq => ?_) (S := half ∩ d.f ⁻¹' frontOf d.region g)
    (ret_conn hd.2.1 hd.2.2 isPreconnected_connectedComponentIn ((front_sub _ _).trans sdiff_subset)) ?_ hl hz
    ⟨hG.maps hl.1, by rw [mem_preimage, ← sub _ hl.1]; exact hm⟩ ⟨hG.maps hz.1, by rw [mem_preimage, ← sub _ hz.1]; exact k⟩
  · obtain ⟨v, hv, -⟩ := hG.real h hq.1 (not_rect hq)
    exact ⟨v, hv⟩
  · rintro p ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨t, ht, rfl⟩
    exact (front_sub _ _ h2).2 ⟨t, ht, (hG.pic (trans_sub ht)).symm⟩

/-- The inner points of the long rectangle. -/
def inner : Set ℂ := {p | p ∈ long ∧ p.im ∈ Ioo 0 1}

theorem inner_conn : IsPreconnected inner := by
  have : inner = (Complex.reLm ⁻¹' Icc (-4) 4) ∩ (Complex.imLm ⁻¹' Ioo 0 1) := by
    ext z
    constructor
    · exact fun h => ⟨abs_le.1 h.1.1, h.2⟩
    · exact fun h => ⟨⟨abs_le.2 h.1, Ioo_subset_Icc_self h.2⟩, h.2⟩
  rw [this]
  exact (((convex_Icc _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)).isPreconnected

theorem rect_inner : rect ⊆ inner := fun _ h => ⟨rect_sub_long h, h.2⟩

/-- A gate which lies before another one lies there with all inner points. -/
theorem before_inner (h' : Cuts far' δ' d g') (hj : Disjoint (g '' long) (g' '' long)) (hc : g' rCenter ∈ frontOf d.region g) : g' '' inner ⊆ frontOf d.region g := by
  unfold frontOf at hc ⊢
  rw [connectedComponentIn_eq hc]
  refine (inner_conn.image _ (h'.cont.mono fun _ h => h.1)).subset_connectedComponentIn ⟨_, rect_inner rCenter_rect, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨h'.inside p hp.1 hp.2, fun ⟨t, ht, e⟩ => disjoint_left.1 hj ⟨t, trans_long ht, e⟩ ⟨p, hp.1, rfl⟩⟩

/-- **What is before both gates is joined to the second one before the first one.** -/
theorem front_front (hd : d.good) (h' : Cuts far' δ' d g') (hj : Disjoint (g '' long) (g' '' long)) (hc : g' rCenter ∈ frontOf d.region g)
    (hgc : IsClosed (g '' transverse)) {q : Sph} (hq : q ∈ frontOf d.region g) (hq' : q ∈ frontOf d.region g') : q ∈ frontOf (frontOf d.region g) g' := by
  have : LocallyConnectedSpace Sph := inferInstance
  have hin := before_inner h' hj hc
  have hm : (⟨-1, 1/2⟩ : ℂ) ∈ Lo := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hq2 : q ∈ frontOf d.region g \ g' '' transverse := ⟨hq, (front_sub _ _ hq').2⟩
  have key := side_or (U := frontOf d.region g) (((region_open hd).sdiff hgc).connectedComponentIn) isPreconnected_connectedComponentIn (g := g')
    (h'.cont.mono withRails_sub_long) (h'.inj.mono withRails_sub_long)
    (open_img rect_open (h'.cont.mono rect_sub_long) (h'.inj.mono rect_sub_long) fun z hz => hd.2.2 (h'.inside z (rect_sub_long hz) hz.2))
    ((image_mono rect_inner).trans hin) (fun z hz k => h'.rails z (withRails_sub_long hz.1) (not_rect hz) (front_sub _ _ k).1) hq2
  rcases key with k | k
  · have k1 := k ⟨_, hm, rfl⟩
    show q ∈ connectedComponentIn (frontOf d.region g \ g' '' transverse) (g' ⟨-1, 1/2⟩)
    rw [← connectedComponentIn_eq k1]
    exact mem_connectedComponentIn hq2
  · exfalso
    refine h'.hi_not hd mid_hi ?_
    have k1 := connectedComponentIn_mono q (sdiff_subset_sdiff_left ((front_sub d.region g).trans sdiff_subset) : frontOf d.region g \ g' '' transverse ⊆ d.region \ g' '' transverse)
      (k ⟨_, mid_hi, rfl⟩)
    show _ ∈ connectedComponentIn (d.region \ g' '' transverse) (g' ⟨-1, 1/2⟩)
    rwa [connectedComponentIn_eq hq']

theorem front_mono {U V : Region} (h : U ⊆ V) (g : ℂ → Sph) : frontOf U g ⊆ frontOf V g := connectedComponentIn_mono _ (sdiff_subset_sdiff_left h)

/-! ### Near the end points -/

/-- The two end points of the line have half neighbourhoods which are connected. -/
theorem half_nhds {e : Sph} (he : e = pt 0 ∨ e = pole) {W : Set Sph} (hW : IsClosed W) (hn : e ∉ W) :
    ∃ N ∈ 𝓝 e, IsPreconnected (half ∩ N) ∧ Disjoint N W := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hK : IsClosed (pt ⁻¹' W) := hW.preimage hpt
  rcases he with rfl | rfl
  · obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 0 hn
    refine ⟨pt '' Metric.ball 0 ε, (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self hε, rfl⟩, ?_, ?_⟩
    · have : half ∩ pt '' Metric.ball 0 ε = pt '' ({z : ℂ | 0 < z.im} ∩ Metric.ball 0 ε) := (image_inter OnePoint.coe_injective).symm
      rw [this]
      exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image _ hpt.continuousOn
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ k
      exact h hz k
  · have hc : IsCompact (pt ⁻¹' W) := by
      have h := ((OnePoint.isOpen_iff_of_mem (s := Wᶜ) hn).1 hW.isOpen_compl).2
      rw [preimage_compl, compl_compl] at h; exact h
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
    have hb : IsClosed (pt '' Metric.closedBall (0 : ℂ) (max R 1)) := ((isCompact_closedBall _ _).image hpt).isClosed
    refine ⟨(pt '' Metric.closedBall 0 (max R 1))ᶜ, hb.isOpen_compl.mem_nhds fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty _ e, ?_, ?_⟩
    · have : half ∩ (pt '' Metric.closedBall 0 (max R 1))ᶜ = pt '' (QuantumZipper.H ∩ {z : ℂ | max R 1 < ‖z‖}) := by
        ext p
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, h2⟩
          exact ⟨z, ⟨hz, not_le.1 fun k => h2 ⟨z, mem_closedBall_zero_iff.2 k, rfl⟩⟩, rfl⟩
        · rintro ⟨z, ⟨hz, h2⟩, rfl⟩
          refine ⟨⟨z, hz, rfl⟩, ?_⟩
          rintro ⟨w, hw, e⟩
          rw [OnePoint.coe_injective e] at hw
          exact absurd (mem_closedBall_zero_iff.1 hw) (not_le.2 h2)
      rw [this]
      exact (isConnected_exterior _ (lt_max_of_lt_right one_pos)).image _ hpt.continuousOn
    · refine disjoint_left.2 fun p hp k => hp ?_
      induction p using OnePoint.rec with
      | infty => exact absurd k hn
      | coe z => exact ⟨z, Metric.closedBall_subset_closedBall (le_max_left _ _) (hR k), rfl⟩

section part
variable {n N : ℕ} {B δ : ℝ} {P : Partition n}

theorem wall_closed (h : Partition.validW P N B δ) : IsClosed P.wall :=
  isClosed_iUnion_of_finite fun i => arc_closed (h.2.2.1 i).1

/-- **Near an end point off the wall the half plane belongs to the common part.** -/
theorem near_common (h : Partition.validW P N B δ) {e : Sph} (he : e = pt 0 ∨ e = pole) (hc : P.core e = e) (hw : e ∉ P.wall) :
    ∃ M ∈ 𝓝 e, half ∩ M ⊆ P.common := by
  obtain ⟨M, hM, hp, hd⟩ := half_nhds he (wall_closed h) hw
  refine ⟨M, hM, ?_⟩
  have hec : e ∈ closure half := by
    rcases he with rfl | rfl
    · exact zero_mem_closure_half
    · exact pole_mem_closure_half
  have h1 : e ∈ closure P.common := by
    have := core_mapsTo_closure h hec
    rwa [hc] at this
  obtain ⟨p, hpM, hpc⟩ := mem_closure_iff_nhds.1 h1 M hM
  obtain ⟨-, -, -, -, -, ⟨z, hz, ec⟩, -⟩ := h
  rw [ec] at hpc ⊢
  rw [connectedComponentIn_eq hpc]
  exact hp.subset_connectedComponentIn ⟨(connectedComponentIn_subset _ _ hpc).1, hpM⟩ fun x hx => ⟨hx.1, fun k => disjoint_left.1 hd hx.2 k⟩

/-- **From there one sees the same in the core.** -/
theorem near_iff (h : Partition.validW P N B δ) {e : Sph} (he : e = pt 0 ∨ e = pole) (hec : e ∈ closure half) (hc : P.core e = e) (hw : e ∉ P.wall) (S : Set Sph) :
    e ∈ closure (half ∩ P.d.f ⁻¹' S) ↔ e ∈ closure (half ∩ (P.d.f ∘ P.core) ⁻¹' S) := by
  obtain ⟨M, hM, hs⟩ := near_common h he hc hw
  have cc : ContinuousOn P.core (closure half) := h.2.2.2.2.1.1.1.2
  have ci : InjOn P.core (closure half) := h.2.2.2.2.1.2
  constructor
  · intro k
    set K := closure (half ∩ (P.d.f ∘ P.core) ⁻¹' S) with hK
    have hKh : K ⊆ closure half := closure_mono inter_subset_left
    have hKc : IsClosed (P.core '' K) := (isClosed_closure.isCompact.image_of_continuousOn (cc.mono hKh)).isClosed
    have h1 : e ∈ P.core '' K := by
      refine hKc.closure_subset_iff.2 ?_ (show e ∈ closure (P.common ∩ P.d.f ⁻¹' S) from mem_closure_iff_nhds.2 fun T hT => ?_)
      · rintro _ ⟨⟨x, hx, rfl⟩, h2⟩
        exact ⟨x, subset_closure ⟨hx, h2⟩, rfl⟩
      · obtain ⟨p, ⟨p1, p2⟩, p3, p4⟩ := mem_closure_iff_nhds.1 k _ (inter_mem hT hM)
        exact ⟨p, p1, hs ⟨p3, p2⟩, p4⟩
    obtain ⟨x, hx, ex⟩ := h1
    rwa [ci hec (hKh hx) (hc.trans ex.symm)]
  · intro k
    have h1 := ((cc e hec).mono (inter_subset_left.trans subset_closure : half ∩ (P.d.f ∘ P.core) ⁻¹' S ⊆ closure half)).mem_closure k
      (t := half ∩ P.d.f ⁻¹' S) fun x hx => ⟨common_subset_half h ⟨x, hx.1, rfl⟩, hx.2⟩
    rwa [hc] at h1

end part

end IGBlueprint.Lib.N11_4Scw

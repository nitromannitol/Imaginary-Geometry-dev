import IGBlueprint.Lib.N11_4SqhStg
import IGBlueprint.Lib.N11_4SqaPck
import IGBlueprint.Lib.N11_4SqaCap
import IGBlueprint.Lib.N11_4ArwNrm

/-! # Node 11.4, the middle of a walk: the change of charts after a part of the path

`Bs`: a path in the chart of the old chord and its picture in the chart of the chord with the gate shut. `exists_psi`: the change of charts `ψ` of what is left.
`exists_gate`: the gate in the old chart, if the path does not hide it. `fr_iff`: what lies before the gate in the chart. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqd (Low Top cutPart Inn)
open IGBlueprint.Lib.N11_4Sqa (Lg Fr Sd arc)

/-- A chart after a chart. -/
theorem comp_ext {f Z : SphereMap} {R : Region} (hf : Extended f half R) (hR : R ⊆ half) (hZ : Extended Z half (Z '' half)) (hZh : Z '' half ⊆ half) :
    Extended (f ∘ Z) half ((f ∘ Z) '' half) := by
  have hm : MapsTo Z half half := fun p hp => hZh ⟨p, hp, rfl⟩
  have hc : ContinuousOn (f ∘ Z) (closure half) := hf.2.comp hZ.2 fun p hp => closure_mono hZh (hZ.2.image_closure ⟨p, hp, rfl⟩)
  have hi : InjOn (f ∘ Z) half := hf.1.2.2.1.injOn.comp hZ.1.2.2.1.injOn hm
  refine ⟨⟨hf.1.1, ⟨?_, ?_, ?_⟩, hi.bijOn_image, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩
  · rw [image_comp]; exact N11_4Tfr.chart_open hf hR hZh hZ.1.2.1.1
  · exact N11_4Sqa.half_ne.image _
  · exact N11_4Sqa.conn_half.image _ (hc.mono subset_closure)
  · have h1 := hZ.1.2.2.2.2 z hz fun e => N14_1FinTrcFwd.pole_not (e ▸ hm hz)
    obtain ⟨w, hw, e⟩ := hm hz
    have h2 := hf.1.2.2.2.2 w ⟨w, hw, rfl⟩ fun e => N14_1FinTrcFwd.pole_not (hR (e ▸ hf.1.2.2.1.mapsTo ⟨w, hw, rfl⟩))
    have e1 : localCoord Z z = w := by show value (Z (pt z)) = w; rw [← e]; rfl
    have hn : ∀ᶠ z' in 𝓝 z, localCoord (f ∘ Z) z' = localCoord f (localCoord Z z') := by
      have ho : IsOpen (pt ⁻¹' half) := N17_2Far.isOpen_half.preimage OnePoint.continuous_coe
      filter_upwards [ho.mem_nhds hz] with z' hz'
      show value (f (Z (pt z'))) = value (f (pt (value (Z (pt z')))))
      rw [N17_2Chart.pt_value fun e => N14_1FinTrcFwd.pole_not (e ▸ hm hz')]
    rw [← e1] at h2
    exact (h2.comp z h1).congr_of_eventuallyEq hn

/-- **The path in the two charts.** -/
structure Bs (far : Bool) (N : ℕ) (B δ : ℝ) (g : ℂ → Sph) (E : Comparison 1) (Λ : ℂ → Sph) (h : SphereMap) (P : Set Sph) (Z : SphereMap) (u : Word)
    (P' : Set Sph) (Z' : SphereMap) (u' : Word) : Prop where
  hv : Comparison.validW E N B δ
  hs : Shut far δ g E
  hL : Low E g Λ
  hT : Top E Λ h
  S : Stg E.before.d.w P Z u
  S' : Stg E.alt.d.w P' Z' u'
  pic : h '' P' = P
  tip : h (Z' (pt 0)) = Z (pt 0)
  cl : P ⊆ closure E.before.common
  off : Disjoint P (Λ '' long)
  go : ∀ p ∈ E.before.common, p ∈ Z '' half → p ∈ (h ∘ Z') '' half

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} {Λ : ℂ → Sph} {h : SphereMap} {P : Set Sph} {Z : SphereMap} {u : Word}
  {P' : Set Sph} {Z' : SphereMap} {u' : Word}

namespace Stg
variable {w : Word} (S : Stg w P Z u)
include S

theorem maps : MapsTo Z half half := fun p hp => (S.up ⟨p, hp, rfl⟩).1
theorem upH : Z '' half ⊆ half := fun _ hp => (S.up hp).1
theorem clm : MapsTo Z (closure half) (closure half) := fun p hp => closure_mono S.upH (S.ext.2.image_closure ⟨p, hp, rfl⟩)
theorem injH : InjOn Z half := S.ext.1.2.2.1.injOn
theorem opn : IsOpen (Z '' half) := S.ext.1.2.1.1

/-- A point of the closed half plane over a point of what is left is an inner point. -/
theorem inner {p : Sph} (hp : p ∈ closure half) (h : Z p ∈ Z '' half) : p ∈ half := by
  by_contra hn; exact N11_4Sqd.bdry_out S.ext S.upH hp hn h

theorem uniq {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ half) (e : Z p = Z q) : p = q :=
  S.injH (S.inner hp (e ▸ ⟨q, hq, rfl⟩)) hq e

end Stg

namespace Bs
variable (H : Bs far N B δ g E Λ h P Z u P' Z' u')
include H

theorem hmap : MapsTo h (closure half) (closure half) := fun p hp => closure_mono (H.hL.cut_half H.hv H.hs) (H.hT.closed hp)

theorem hup : MapsTo h half half := fun p hp => H.hL.cut_half H.hv H.hs (H.hT.image ▸ ⟨p, hp, rfl⟩)

theorem mem_iff {p : Sph} (hp : p ∈ closure half) : h p ∈ P ↔ p ∈ P' := by
  rw [← H.pic]
  exact ⟨fun ⟨q, hq, e⟩ => H.hT.inj (H.S'.sub hq) hp e ▸ hq, fun h => ⟨p, h, rfl⟩⟩

theorem im_sub : (h ∘ Z') '' half ⊆ (half \ P) ∩ cutPart E Λ := by
  rintro _ ⟨p, hp, rfl⟩
  have h1 := H.S'.maps hp
  exact ⟨⟨H.hup h1, fun h2 => (H.S'.up ⟨p, hp, rfl⟩).2 ((H.mem_iff (subset_closure h1)).1 h2)⟩, H.hT.image ▸ ⟨_, h1, rfl⟩⟩

theorem im_cont : ContinuousOn (h ∘ Z') (closure half) := H.hT.ext.2.comp H.S'.ext.2 H.S'.clm

theorem im_conn : IsPreconnected ((h ∘ Z') '' half) := N11_4Sqa.conn_half.image _ (H.im_cont.mono subset_closure)

omit H in
theorem trans_sub : Λ '' transverse ⊆ Λ '' long := image_mono N11_4Scw.trans_long

/-- Near a point of the closed common part off the gate the half plane is the common part. -/
theorem near_common {q : Sph} (hq : q ∈ closure E.before.common) (hn : q ∉ Λ '' long) : E.before.common ∈ 𝓝[half] q := by
  obtain ⟨W, hW, hWn, hWc, hWh⟩ := half_local (q := q) (s := (Λ '' long)ᶜ) (nhdsWithin_le_nhds (H.hL.closed_long.isOpen_compl.mem_nhds hn))
  obtain ⟨O, hO, hqO, hOs⟩ := mem_nhdsWithin.1 hWn
  obtain ⟨c, hc, hc'⟩ := mem_closure_iff.1 hq O hO hqO
  exact mem_of_superset hWn (H.hL.join H.hv H.hs hWc (fun w hw => ⟨hWh hw, fun h => hW hw (trans_sub h)⟩) (hOs ⟨hc, N11_4Sqd.common_half H.hv hc'⟩) hc')

/-- Near the tip the chart comes from the common part. -/
theorem tip_common : ∀ᶠ p in 𝓝[half] (pt 0), Z p ∈ E.before.common := by
  have h1 := H.near_common (H.cl H.S.tip) (disjoint_left.1 H.off H.S.tip)
  have h2 : Tendsto Z (𝓝[half] (pt 0)) (𝓝[half] Z (pt 0)) := tendsto_nhdsWithin_iff.2
    ⟨(H.S.ext.2 _ N11_4.zero_mem_closure_half).mono_left (nhdsWithin_mono _ subset_closure), by filter_upwards [self_mem_nhdsWithin] with p hp using H.S.maps hp⟩
  exact h2 h1

theorem im_left : (h ∘ Z') '' half ⊆ Z '' half := by
  have hb : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 N11_4.zero_mem_closure_half
  obtain ⟨p, hp, hp'⟩ := (H.tip_common.and self_mem_nhdsWithin).exists
  exact H.S.absorb _ H.im_conn (fun q hq => (H.im_sub hq).1) ⟨Z p, H.go _ hp ⟨p, hp', rfl⟩, ⟨p, hp', rfl⟩⟩

/-- What is left in the new chart is what is left in the old one before the end of the gate, in one direction. -/
theorem im_cut : (h ∘ Z') '' half ⊆ Z '' half ∩ cutPart E Λ := fun q hq => ⟨H.im_left hq, (H.im_sub hq).2⟩

theorem im_ext : Extended (h ∘ Z') half ((h ∘ Z') '' half) :=
  comp_ext H.hT.ext (H.hL.cut_half H.hv H.hs) H.S'.ext H.S'.upH

/-- **The change of charts.** -/
theorem exists_psi : ∃ ψ : SphereMap, Extended ψ half (ψ '' half) ∧ MapsTo ψ half half ∧ EqOn (Z ∘ ψ) (h ∘ Z') (closure half) ∧ ψ (pt 0) = pt 0 := by
  have hm : ∀ z ∈ half, (h ∘ Z') z ∈ Z '' half := fun z hz => H.im_left ⟨z, hz, rfl⟩
  have hD : ∀ z, pt z ∈ half → DifferentiableAt ℂ (localCoord (h ∘ Z')) z := fun z hz => H.im_ext.1.2.2.2.2 z hz fun e =>
    N14_1FinTrcFwd.pole_not (H.S.upH (e ▸ hm _ hz))
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := chart_change H.S.ext H.S.upH (g := h ∘ Z') H.im_cont (fun z hz => hD z hz.1) (S := closure half) Subset.rfl
    fun q _ => by filter_upwards [self_mem_nhdsWithin] with z hz using hm z hz
  have e1 : half ∩ (h ∘ Z') ⁻¹' (Z '' half) = half := inter_eq_left.2 hm
  have e2 : closure half ∪ half = closure half := union_eq_left.2 subset_closure
  rw [e1, e2] at h1 h2
  rw [e1] at h3 h5
  have hi : InjOn φ half := fun p hp q hq e => H.im_ext.1.2.2.1.injOn hp hq (by
    rw [← h2 (subset_closure hp), ← h2 (subset_closure hq)]; exact congrArg Z e)
  have him : φ '' half = half ∩ Z ⁻¹' ((h ∘ Z') '' half) := by
    apply subset_antisymm
    · rintro _ ⟨p, hp, rfl⟩; exact ⟨h3 hp, p, hp, (h2 (subset_closure hp)).symm⟩
    · rintro q ⟨hq, p, hp, e⟩
      exact ⟨p, hp, H.S.injH (h3 hp) hq ((h2 (subset_closure hp)).trans e)⟩
  refine ⟨φ, ⟨⟨N1_2.isRegion_half, ⟨?_, N11_4Sqa.half_ne.image _, N11_4Sqa.conn_half.image _ (h1.mono subset_closure)⟩, hi.bijOn_image, h1.mono subset_closure,
    fun z hz _ => h5 z hz⟩, h1⟩, h3, h2, ?_⟩
  · rw [him]; exact (H.S.ext.2.mono subset_closure).isOpen_inter_preimage N17_2Far.isOpen_half H.im_ext.1.2.1.1
  · refine H.S.tip1 _ (h4 N11_4.zero_mem_closure_half) ?_
    rw [← H.tip]; exact h2 N11_4.zero_mem_closure_half

/-- The path hides the gate, or it leaves it. -/
theorem hid_or : Λ '' Inn ⊆ Z '' half ∨ Disjoint (Λ '' Inn) (Z '' half) := by
  by_cases hm : (Λ '' Inn ∩ Z '' half).Nonempty
  · left
    refine H.S.absorb _ (N11_4Sqd.inn_conv.isPreconnected.image _ (H.hL.cont.mono N11_4Sqd.inn_long)) ?_ hm
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨H.hL.maps hz, fun h => disjoint_left.1 H.off h ⟨z, N11_4Sqd.inn_long hz, rfl⟩⟩
  · exact .inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hm))

/-- **The gate in the old chart.** -/
theorem exists_gate (hi : Λ '' Inn ⊆ Z '' half) : ∃ G, Lg G ∧ EqOn (Z ∘ G) Λ long := by
  obtain ⟨G, gc, gu, gcl, ge⟩ := N11_4Sqa.exists_lift_long H.S.ext H.S.upH (q := Λ) H.hL.cont fun z hz => hi ⟨z, N11_4Sqd.rect_inn hz, rfl⟩
  have e : ∀ z ∈ long, Z (G z) = Λ z := ge
  refine ⟨G, ⟨gc, fun z hz z' hz' k => H.hL.inj H.hs hz hz' (by rw [← e z hz, ← e z' hz', k]), fun z hz => ?_, fun z hz hb => ?_⟩, ge⟩
  · have hl : z ∈ long := N11_4Sqb.strip_sub hz
    exact H.S.inner (gcl hl) (by rw [e z hl]; exact hi ⟨z, ⟨hl, hz.2⟩, rfl⟩)
  · obtain ⟨v, v0, ev⟩ := H.hL.real H.hs hz hb
    rcases N7_3Fin.closed_cases (gcl hz) with k | k | ⟨x, k⟩
    · exact absurd (H.S.maps k) (by rw [e z hz, ev]; exact N7_3Fin.realPt_not_half v)
    · have := e z hz
      rw [k, H.S.top, ev] at this; exact absurd this.symm (OnePoint.coe_ne_infty _)
    · refine ⟨x, ?_, k⟩
      rintro rfl
      have := e z hz
      rw [k, ← zero_real] at this
      exact disjoint_left.1 H.off H.S.tip ⟨z, hz, this.symm⟩

/-- The front in the chart of the chord. -/
theorem common_far : pole ∈ closure E.before.common ↔ far = false := by
  have h1 := H.hs.front false
  have hh := N11_4Sqd.common_half H.hv
  have e : half ∩ E.before.d.f ⁻¹' frontOf E.before.d.region g = E.before.common := by
    apply subset_antisymm
    · rintro q ⟨hq, k⟩
      rw [mem_preimage, ← h1] at k
      obtain ⟨p, hp, k⟩ := k
      rw [← N11_4Sqd.inj_f H.hv false (hh hp) hq k]; exact hp
    · exact fun q hq => ⟨hh hq, h1 ▸ ⟨q, hq, rfl⟩⟩
  rw [← e]; exact H.hs.cuts.side

theorem lim_pole : Tendsto Z (𝓝[half] pole) (𝓝[half] pole) := by
  have h0 := (H.S.ext.2 _ N4_5.pole_mem_closure_half).mono_left (nhdsWithin_mono _ (subset_closure (s := half)))
  rw [H.S.top] at h0
  exact tendsto_nhdsWithin_iff.2 ⟨h0, by filter_upwards [self_mem_nhdsWithin] with p hp using H.S.maps hp⟩

theorem tip_im : ∃ q ∈ half, Z q ∈ E.before.common := by
  have hb : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 N11_4.zero_mem_closure_half
  obtain ⟨p, hp, hp'⟩ := (H.tip_common.and self_mem_nhdsWithin).exists
  exact ⟨p, hp', hp⟩

/-- **What is left in the new chart** is what is left in the old one before the end of the gate. -/
theorem im_eq : (h ∘ Z') '' half = Z '' half ∩ cutPart E Λ := by
  refine H.im_cut.antisymm ?_
  rintro q ⟨hq, k | ⟨z, hz, rfl⟩⟩
  · exact H.go q k hq
  · -- the open gate
    have hi : Λ '' Inn ⊆ Z '' half := H.hid_or.resolve_right fun k => disjoint_left.1 k ⟨z, N11_4Sqd.rect_inn hz, rfl⟩ hq
    have hsub : Λ '' rect ⊆ cutPart E Λ := subset_union_right
    have hc := N11_4Tfr.ret_conn H.hT.ext (H.hL.cut_half H.hv H.hs) (rect_pre.image Λ (H.hL.cont.mono N11_4Scw.rect_sub_long)) hsub
    have m1 : (⟨-1, 1/2⟩ : ℂ) ∈ rect := ⟨by norm_num, by norm_num⟩
    obtain ⟨p₁, hp₁, e₁⟩ := H.go _ (H.hL.front_mem H.hv H.hs) (hi ⟨_, N11_4Sqd.rect_inn m1, rfl⟩)
    have hA := H.S'.absorb _ hc (fun p hp => ⟨hp.1, fun k => by
      obtain ⟨z', hz', e⟩ := hp.2
      exact disjoint_left.1 H.off ((H.mem_iff (subset_closure hp.1)).2 k) (e ▸ ⟨z', N11_4Scw.rect_sub_long hz', rfl⟩)⟩)
      ⟨Z' p₁, ⟨H.S'.maps hp₁, ⟨_, m1, Eq.symm e₁⟩⟩, ⟨p₁, hp₁, rfl⟩⟩
    have k : Λ z ∈ h '' half := H.hT.image ▸ hsub ⟨z, hz, rfl⟩
    obtain ⟨p, hp, e⟩ := k
    obtain ⟨p', hp', e'⟩ := hA ⟨hp, by rw [mem_preimage, e]; exact ⟨z, hz, rfl⟩⟩
    exact ⟨p', hp', by show h (Z' p') = _; rw [e', e]⟩

/-- A path which hides the gate leaves only a part of the common part, with the goal. -/
theorem hidden (hd : Disjoint (Λ '' Inn) (Z '' half)) : far = false ∧ (h ∘ Z') '' half = Z '' half := by
  have h1 : Z '' half ⊆ cutPart E Λ := by
    obtain ⟨q, hq, hq'⟩ := H.tip_im
    refine H.hL.cut_join H.hv H.hs (N11_4Sqa.conn_half.image _ (H.S.ext.2.mono subset_closure)) (fun p hp => ⟨H.S.upH hp, ?_⟩) ⟨q, hq, rfl⟩ (.inl hq')
    rintro ⟨z, hz, rfl⟩
    exact disjoint_left.1 hd ⟨z, (H.hL.half_iff H.hs hz.1).1 (H.S.upH hp), rfl⟩ hp
  refine ⟨H.common_far.1 ?_, by rw [H.im_eq]; exact inter_eq_left.2 h1⟩
  have hb : (𝓝[half] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 N4_5.pole_mem_closure_half
  refine mem_closure_of_tendsto (H.lim_pole.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  refine (h1 ⟨q, hq, rfl⟩).resolve_right ?_
  rintro ⟨z, hz, e⟩
  exact disjoint_left.1 hd ⟨z, N11_4Sqd.rect_inn hz, e⟩ ⟨q, hq, rfl⟩

section gate
variable {G : ℂ → Sph} (L : Lg G) (hG : EqOn (Z ∘ G) Λ long)
include L hG

/-- What lies before the gate in the old chart. -/
theorem fr_iff {q : Sph} (hq : q ∈ half) : q ∈ Fr G ↔ Z q ∈ E.before.common := by
  have e : ∀ z ∈ long, Z (G z) = Λ z := hG
  have ea : ∀ z ∈ arc 0, z ∈ long := N11_4Sqa.arc_long N11_4Sqa.four_zero
  have hc := H.S.ext.2
  -- a connected part off the middle line
  have key : ∀ C : Set Sph, IsPreconnected C → C ⊆ half \ G '' arc 0 → ∀ c ∈ C, Z c ∈ E.before.common → ∀ q ∈ C, Z q ∈ E.before.common := by
    intro C hC hs c hcC h1 q hqC
    refine H.hL.join H.hv H.hs (hC.image Z (hc.mono fun p hp => subset_closure (hs hp).1)) ?_ ⟨c, hcC, rfl⟩ h1 ⟨q, hqC, rfl⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨H.S.maps (hs hp).1, ?_⟩
    rintro ⟨z, hz, k⟩
    rw [← N11_4Sqa.arc_zero] at hz
    rw [← e z (ea z hz)] at k
    have hl : G z ∈ closure half := by
      by_cases hz' : z ∈ N11_4Sqb.strip
      · exact subset_closure (L.up z hz')
      · have hb : z.im = 0 ∨ z.im = 1 := by
          by_contra hb
          push Not at hb
          exact hz' ⟨(ea z hz).1, lt_of_le_of_ne (ea z hz).2.1 (Ne.symm hb.1), lt_of_le_of_ne (ea z hz).2.2 hb.2⟩
        obtain ⟨v, -, k'⟩ := L.line z (ea z hz) hb
        rw [k']; exact real_cl v
    exact (hs hp).2 ⟨z, hz, H.S.uniq hl (hs hp).1 k⟩
  have m1 : (⟨-1, 1/2⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  have m2 : (⟨1, 1/2⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  have f1 : Z (G ⟨-1, 1/2⟩) ∈ E.before.common := by rw [e _ m1]; exact H.hL.front_mem H.hv H.hs
  have f2 : Z (G ⟨1, 1/2⟩) ∉ E.before.common := by
    rw [e _ m2]; exact fun k => H.hL.beyond H.hv H.hs m2 (by norm_num) (subset_closure k)
  constructor
  · exact fun k => key _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) _ (mem_connectedComponentIn L.start) f1 q k
  · intro k
    have hn : q ∉ G '' arc 0 := by
      rintro ⟨z, hz, rfl⟩
      rw [e z (ea z hz)] at k
      have h1 : Λ z ∈ Λ '' transverse := ⟨z, N11_4Sqa.arc_zero ▸ hz, rfl⟩
      rw [H.hL.common_eq H.hv H.hs] at k
      exact connectedComponentIn_subset _ _ k (.inr h1)
    refine (L.two_sides ⟨hq, hn⟩).resolve_right fun k' => f2 ?_
    have k2 : G ⟨1, 1/2⟩ ∈ connectedComponentIn (half \ G '' arc 0) (G ⟨1, 1/2⟩) := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, k'⟩)
    exact key _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) q k' k _ k2

theorem cut_iff {q : Sph} (hq : q ∈ half) : q ∈ Fr G ∪ G '' rect ↔ Z q ∈ cutPart E Λ := by
  have e : ∀ z ∈ long, Z (G z) = Λ z := hG
  constructor
  · rintro (k | ⟨z, hz, rfl⟩)
    · exact .inl ((H.fr_iff L hG hq).1 k)
    · exact .inr ⟨z, hz, (e z (N11_4Scw.rect_sub_long hz)).symm⟩
  · rintro (k | ⟨z, hz, k⟩)
    · exact .inl ((H.fr_iff L hG hq).2 k)
    · rw [← e z (N11_4Scw.rect_sub_long hz)] at k
      exact .inr ⟨z, hz, H.S.injH (L.up z (N11_4Sqa.rect_strip hz)) hq k⟩

theorem fr_zero : pt 0 ∈ closure (Fr G) := by
  refine mem_closure_iff_nhdsWithin_neBot.2 ?_
  have hb : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 N11_4.zero_mem_closure_half
  refine hb.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
  filter_upwards [H.tip_common, self_mem_nhdsWithin] with p h1 h2 using (H.fr_iff L hG h2).2 h1

theorem fr_pole : pole ∈ closure (Fr G) ↔ far = false := by
  rw [← H.common_far]
  have hcl : pole ∈ closure half := N4_5.pole_mem_closure_half
  have h0 : Tendsto Z (𝓝[half] pole) (𝓝 pole) := by
    have := (H.S.ext.2 _ hcl).mono_left (nhdsWithin_mono _ subset_closure)
    rwa [H.S.top] at this
  constructor
  · intro k
    have hb : (𝓝[Fr G] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 k
    have hs : Fr G ⊆ half := fun q hq => (connectedComponentIn_subset _ _ hq).1
    refine mem_closure_of_tendsto (h0.mono_left (nhdsWithin_mono _ hs)) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using (H.fr_iff L hG (hs hq)).1 hq
  · intro k
    have h1 := H.near_common k (by rintro ⟨z, hz, k⟩; exact H.hL.ne_pole H.hs hz k)
    have h2 : Tendsto Z (𝓝[half] pole) (𝓝[half] pole) := tendsto_nhdsWithin_iff.2 ⟨h0, by filter_upwards [self_mem_nhdsWithin] with p hp using H.S.maps hp⟩
    have hb : (𝓝[half] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine mem_closure_iff_nhdsWithin_neBot.2 (hb.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)))
    filter_upwards [h2 h1, self_mem_nhdsWithin] with p h1 h2 using (H.fr_iff L hG h2).2 h1

end gate
end Bs
end IGBlueprint.Lib.N11_4Sqh

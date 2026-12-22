import IGBlueprint.Lib.N5_3FinGap

/-! A complementary gap between two chords is seen as the same marked disk from both chords. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region

variable {σ : Side} {c y : Curve} {p q p' q' : Pocket}

/-- Each curve is pasted on the appropriate side of the other. -/
structure Duo (c y : Curve) (σ : Side) : Prop where
  good : Good c
  fwd : Pasted c y σ
  bwd : Pasted y c σ.opp

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem Duo.symm (D : Duo c y σ) : Duo y c σ.opp :=
  ⟨good_pasted D.fwd,D.bwd,(opp_opp σ).symm ▸ D.fwd⟩

theorem ray_disjoint {s : Side} {x : ℝ} (h : x ∈ s.ray) : x ∉ s.opp.ray := by
  intro h'
  change 0 < s.sign * x at h
  change 0 < s.opp.sign * x at h'
  rw [N6_6.opp_sign] at h'
  linarith [neg_mul s.sign x]

theorem exists_dil (hp : p.ofChord c) {a : ℝ} (ha : 0 < a) :
    ∃ q : Pocket, q.ofChord c ∧ q.side = p.side ∧ q.dom = p.dom ∧
      EqOn q.chart (p.chart ∘ dilation a) (closure half) := by
  have hg := PocketExist.stripChart_dil hp.2.2.2.2.1 ha
  have hbank : ∀ side, bank (PocketExist.dilChart p.chart a) side = bank p.chart side :=
    PocketExist.bank_dilChart ha
  have hreal : ∀ t ∈ p.side.ray, ∃ r : ℝ, PocketExist.dilChart p.chart a (realPt t) = realPt r := by
    intro t ht
    have hm : PocketExist.dilChart p.chart a (realPt t) ∈ p.base := by
      change _ ∈ bank p.chart p.side
      rw [← hbank]
      exact ⟨realPt t,⟨t,ht,rfl⟩,rfl⟩
    obtain ⟨r,-,hr⟩ := hp.2.2.2.2.2.1 hm
    exact ⟨r,hr.symm⟩
  obtain ⟨α,hα⟩ := N4_5.exists_calibrated hg ((dom_in hp).trans sdiff_subset) hreal
  let q : Pocket := ⟨p.side,p.first,p.last,p.dom,PocketExist.dilChart p.chart a,α⟩
  have hb : q.base = p.base := hbank p.side
  refine ⟨q,⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hg,hb.symm ▸ hp.2.2.2.2.2.1,
    hb.symm ▸ hp.2.2.2.2.2.2.1,(hbank p.side.opp).trans hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1,hα⟩,rfl,rfl,fun z hz => PocketExist.dilChart_of hz⟩

/-- The side is determined by the domain. -/
theorem side_of_near (hp : p.ofChord c) (hq : q.ofChord c) (h : p.dom = q.dom) : p.side = q.side := by
  have h1 : (1:ℝ) = p.side.sign * p.side.sign := (N6_6.sign_mul_self _).symm
  have hray : p.side.sign ∈ p.side.ray := by change 0 < p.side.sign * p.side.sign; rw [← h1]; exact one_pos
  have hm : p.chart (realPt p.side.sign) ∈ p.base := mem_image_of_mem _ ⟨_,hray,rfl⟩
  obtain ⟨x,hx,he⟩ := hp.2.2.2.2.2.1 hm
  have hn : realPt x ∉ c.trace := fun h' => disjoint_left.1 hp.2.2.2.2.2.2.1 hm (he ▸ h')
  have hcl : realPt x ∈ closure (onSphere q.dom) := by
    rw [← h,he]; exact base_closure hp hm
  obtain ⟨t,ht,he'⟩ := N6_6Pocket.exists_base hq hn hcl
  have hm' : q.chart (realPt t) ∈ q.base := mem_image_of_mem _ ⟨t,ht,rfl⟩
  obtain ⟨x',hx',e⟩ := hq.2.2.2.2.2.1 hm'
  have : x' = x := N4_5D.realPt_inj (e.trans he')
  subst this
  exact N6_6.side_eq_of_sign hx hx'

/-- The pasted curve avoids the pockets on the other side of the chord. -/
theorem other_side (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ.opp) :
    Disjoint (onSphere p.dom) y.trace := by
  rw [disjoint_left]
  intro z hz hy
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.1 (h.2.2.2.2.2 hy) _ (dom_region hp).1 hz
  obtain ⟨q,⟨hq,hqs⟩,hwq⟩ := mem_iUnion₂.1 hw'
  have hcl := (h.2.2.2.1 q hq hqs).2 hwq
  have he := region_eq (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq) (dom_closed hp)
    (dom_closed hq) ⟨w,hw,dom_closed hq ⟨hcl,dom_in hp hw⟩⟩
  have hd : p.dom = q.dom := SetLike.coe_injective (Set.image_injective.mpr OnePoint.coe_injective he)
  have := side_of_near hp hq hd
  rw [hs,hqs] at this
  cases σ <;> exact absurd this (by decide)

theorem dom_image (hp : p.ofChord c) : MapsTo p.chart half (onSphere p.dom) := by
  rw [← N9_8.image_half hp]; exact mapsTo_image _ _

/-- The image in the original half-plane of a pocket of the branch. -/
def cell (p q : Pocket) : Region := p.chart '' onSphere q.dom

theorem cell_sub (hp : p.ofChord c) (hq : q.ofChord (p.branch y)) : cell p q ⊆ onSphere p.dom := by
  rintro _ ⟨z,hz,rfl⟩
  exact dom_image hp (dom_in hq hz).1

theorem cell_off (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord (p.branch y)) : cell p q ⊆ half \ (c.trace ∪ y.trace) := by
  rintro _ ⟨z,hz,rfl⟩
  have h1 := dom_in hp (cell_sub hp hq (mem_image_of_mem _ hz))
  refine ⟨h1.1,fun h' => h'.elim h1.2 ?_⟩
  exact avoid_closed hc h hp hs (subset_closure (dom_in hq hz).1) (dom_in hq hz).2

theorem cell_chart (hp : p.ofChord c) (hq : q.ofChord (p.branch y)) :
    StripChart (p.chart ∘ q.chart) (cell p q) (p.chart ((p.branch y).run q.first))
      (p.chart ((p.branch y).run q.last)) := by
  have hn : pole ∉ onSphere p.dom := by rintro ⟨z,-,hz⟩; exact OnePoint.coe_ne_infty z hz
  exact N17_2Comp.stripChart_comp hn hp.2.2.2.2.1 hq.2.2.2.2.1 ((dom_in hq).trans sdiff_subset)

theorem cell_region (hp : p.ofChord c) (hq : q.ofChord (p.branch y)) : IsRegion (cell p q) :=
  (cell_chart hp hq).1.1.1.2.1

/-- Connected sets off both curves that meet a cell are contained in it. -/
theorem cell_max (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord (p.branch y)) {K : Region} (hK : IsPreconnected K)
    (hKo : K ⊆ half \ (c.trace ∪ y.trace)) (hi : (K ∩ cell p q).Nonempty) : K ⊆ cell p q := by
  have hKc : K ⊆ half \ c.trace := fun z hz => ⟨(hKo hz).1,fun h => (hKo hz).2 (Or.inl h)⟩
  have h1 : K ⊆ onSphere p.dom := hK.subset_of_closure_inter_subset (dom_region hp).1
    (hi.mono (inter_subset_inter_right _ (cell_sub hp hq)))
    ((inter_subset_inter_right _ hKc).trans (dom_closed hp))
  have h1' : K ⊆ closure (onSphere p.dom) := h1.trans subset_closure
  set I := InverseOn p.chart (closure half)
  have hI : ContinuousOn I K := (N6_6Branch.inverse_continuous hp).mono h1'
  have h2 : ∀ z ∈ K, I z ∈ half ∧ p.chart (I z) = z := by
    intro z hz
    obtain ⟨w,hw,e⟩ : ∃ w ∈ half, p.chart w = z := by
      have := h1 hz; rwa [← N9_8.image_half hp] at this
    have : I z = w := by rw [← e]; exact N6_6Branch.inverse_at hp (subset_closure hw)
    rw [this]; exact ⟨hw,e⟩
  have h3 : I '' K ⊆ half \ (p.branch y).trace := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨(h2 z hz).1,fun hb => (hKo hz).2 (Or.inr ?_)⟩
    have := N6_6Compose.map_branch hp h.2.1 (h.2.2.2.1 p hp hs) hb
    rwa [(h2 z hz).2] at this
  have h4 : I '' K ⊆ onSphere q.dom := by
    refine (hK.image I hI).subset_of_closure_inter_subset (dom_region hq).1 ?_
      ((inter_subset_inter_right _ h3).trans (dom_closed hq))
    obtain ⟨z,hz,w,hw,e⟩ := hi
    refine ⟨w,⟨z,hz,?_⟩,hw⟩
    rw [← e]; exact N6_6Branch.inverse_at hp (subset_closure (dom_in hq hw).1)
  intro z hz
  exact ⟨I z,h4 (mem_image_of_mem _ hz),(h2 z hz).2⟩

theorem shore_image (hp : p.ofChord c) {z : Sph} (hz : z ∈ shore p.side.opp) :
    p.chart z ∈ c.trace := by
  rcases shore_cases hz with rfl|⟨x,hx,rfl⟩
  · rw [chart_pole hp]; exact N9_8.run_mem_trace _ _
  rcases hx.lt_or_eq with h|h
  · refine N6_6Compose.opp_mem hp ?_
    rw [N6_6.opp_sign] at h; linarith
  · have h0 : x = 0 := (mul_eq_zero.1 h.symm).resolve_left (N6_6Pocket.sign_ne_zero _)
    rw [h0,show realPt 0 = pt 0 by simp [realPt],chart_zero hp]
    exact N9_8.run_mem_trace _ _

/-- Boundary values of the composed chart of a gap. -/
theorem gap_boundary (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord (p.branch y)) (hqs : q.side = σ.opp) {z : Sph} (hz : z ∈ closure half)
    (hm : p.chart (q.chart z) ∈ c.trace ∩ y.trace) : z = pt 0 ∨ z = pole := by
  have hb := branch_good h hp hs
  rcases half_cases hz with h1|rfl|⟨x,rfl⟩
  · exact ((cell_off hc h hp hs hq (mem_image_of_mem _ (dom_image hq h1))).2 (Or.inl hm.1)).elim
  · exact Or.inr rfl
  left
  rcases lt_trichotomy (q.side.sign * x) 0 with hx|hx|hx
  · exfalso
    have hx' : x ∈ q.side.opp.ray := by
      change 0 < q.side.opp.sign * x; rw [N6_6.opp_sign]; linarith
    obtain ⟨-,h2⟩ := arc_off_shore hb hq hx'
    have h3 := chart_closed hq (N9_8.realPt_mem_closure_half x)
    rw [hqs,← hs] at h2
    rcases half_cases h3 with h4|h4|⟨r,h4⟩
    · exact (dom_in hp (dom_image hp h4)).2 hm.1
    · exact h2 (h4 ▸ N14_1.pole_mem_closure_ray _)
    rcases lt_trichotomy (p.side.sign * r) 0 with hr|hr|hr
    · refine h2 (h4 ▸ subset_closure (N9_8.mem_physicalRay.2 ?_))
      rw [N6_6.opp_sign]; linarith
    · have h0 : r = 0 := (mul_eq_zero.1 hr).resolve_left (N6_6Pocket.sign_ne_zero _)
      exact h2 (h4 ▸ h0 ▸ N14_1.zero_mem_closure_ray _)
    · rw [h4] at hm
      exact disjoint_left.1 hp.2.2.2.2.2.2.1 (mem_image_of_mem _ ⟨r,hr,rfl⟩) hm.1
  · rw [(mul_eq_zero.1 hx).resolve_left (N6_6Pocket.sign_ne_zero _)]; simp [realPt]
  · refine (avoid_closed hc h hp hs (chart_closed hq hz) ?_ hm.2).elim
    exact disjoint_left.1 hq.2.2.2.2.2.2.1 (mem_image_of_mem _ ⟨x,hx,rfl⟩)

theorem gap_marks (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord (p.branch y)) (hqs : q.side = σ.opp) {t : ℝ} (ht : t = q.first ∨ t = q.last) :
    p.chart ((p.branch y).run t) ∈ c.trace ∩ y.trace := by
  have hb := branch_good h hp hs
  refine ⟨shore_image hp ?_,N6_6Compose.map_branch hp h.2.1 (h.2.2.2.1 p hp hs)
    (N9_8.run_mem_trace _ _)⟩
  have hl := left_contacts hq (hqs.trans (by rw [hs]) : q.side = p.side.opp)
  rcases ht with rfl|rfl
  · exact hl.1.2
  · exact hl.2.2

/-- **Matching of gaps.** -/
theorem gap_match (D : Duo c y σ) (hp' : p'.ofChord y) (hs' : p'.side = σ.opp)
    (hq' : q'.ofChord (p'.branch c)) (hqs' : q'.side = σ) :
    ∃ p q : Pocket, p.ofChord c ∧ p.side = σ ∧ q.ofChord (p.branch y) ∧ q.side = σ.opp ∧
      EqOn (p'.chart ∘ q'.chart) (p.chart ∘ q.chart) (closure half) := by
  have D' := D.symm
  have hG' := cell_region hp' hq'
  have hoff' : cell p' q' ⊆ half \ (c.trace ∪ y.trace) := by
    rw [union_comm]; exact cell_off D'.good D'.fwd hp' hs' hq'
  obtain ⟨z₀,hz₀⟩ := hG'.2.nonempty
  have hz₀' := hoff' hz₀
  obtain ⟨p,hp,hz₀p⟩ := exists_pocket_at D.good ⟨hz₀'.1,fun h => hz₀'.2 (Or.inl h)⟩
  have hs : p.side = σ := by
    by_contra hne
    have hsop : p.side = σ.opp := by
      cases hσ : σ <;> cases hps : p.side <;> simp_all [Side.opp]
    have hoffp : onSphere p.dom ⊆ half \ (y.trace ∪ c.trace) := fun z hz =>
      ⟨(dom_in hp hz).1,fun h => h.elim (disjoint_left.1 (other_side D.fwd hp hsop) hz) (dom_in hp hz).2⟩
    have e : onSphere p.dom = cell p' q' := by
      refine Subset.antisymm (cell_max D'.fwd hp' hs' hq' (dom_region hp).2.isPreconnected hoffp
        ⟨z₀,hz₀p,hz₀⟩) ?_
      refine hG'.2.isPreconnected.subset_of_closure_inter_subset (dom_region hp).1 ⟨z₀,hz₀,hz₀p⟩
        ((inter_subset_inter_right _ fun z hz => ?_).trans (dom_closed hp))
      exact ⟨(hoff' hz).1,fun h => (hoff' hz).2 (Or.inl h)⟩
    have hray : q'.side.sign ∈ q'.side.ray := by
      change 0 < q'.side.sign * q'.side.sign; rw [N6_6.sign_mul_self]; exact one_pos
    have hmb : q'.chart (realPt q'.side.sign) ∈ q'.base := mem_image_of_mem _ ⟨_,hray,rfl⟩
    set w := q'.chart (realPt q'.side.sign)
    have hwc : p'.chart w ∉ c.trace := avoid_closed D'.good D'.fwd hp' hs'
      (chart_closed hq' (N9_8.realPt_mem_closure_half _)) (disjoint_left.1 hq'.2.2.2.2.2.2.1 hmb)
    have hwy : p'.chart w ∈ y.trace := by
      refine shore_image hp' (subset_closure ?_)
      have := hq'.2.2.2.2.2.1 hmb
      rwa [hs',opp_opp,← hqs']
    have hcl : p'.chart w ∈ closure (onSphere p.dom) := by
      rw [e]
      refine ((chart_cont hp').mono (closure_mono ((dom_in hq').trans sdiff_subset))).image_closure ?_
      exact mem_image_of_mem _ (base_closure hq' hmb)
    rcases closed_cases hp hcl with h|h|⟨t,-,h⟩
    · exact disjoint_left.1 (other_side D.fwd hp hsop) h hwy
    · exact hwc (D.bwd.2.2.1 _ ⟨hwy,hsop ▸ hp.2.2.2.2.2.1 h⟩)
    · exact hwc (h ▸ N9_8.run_mem_trace _ _)
  have hb := branch_good D.fwd hp hs
  obtain ⟨ζ,hζ,hζe⟩ : ∃ w ∈ half, p.chart w = z₀ := by rwa [← N9_8.image_half hp] at hz₀p
  have hζn : ζ ∉ (p.branch y).trace := fun h => hz₀'.2 (Or.inr (hζe ▸
    N6_6Compose.map_branch hp D.fwd.2.1 (D.fwd.2.2.2.1 p hp hs) h))
  obtain ⟨q,hq,hζq⟩ := exists_pocket_at hb ⟨hζ,hζn⟩
  have hoff := cell_off D.good D.fwd hp hs hq
  have hmem : z₀ ∈ cell p q := ⟨ζ,hζq,hζe⟩
  have e : cell p' q' = cell p q := Subset.antisymm
    (cell_max D.fwd hp hs hq hG'.2.isPreconnected hoff' ⟨z₀,hz₀,hmem⟩)
    (cell_max D'.fwd hp' hs' hq' (cell_region hp hq).2.isPreconnected
      (by rw [union_comm]; exact hoff) ⟨z₀,hmem,hz₀⟩)
  have hqs : q.side = σ.opp := by
    by_contra hne
    have hsq : q.side = p.side := by
      rw [hs]; cases hσ : σ <;> cases hps : q.side <;> simp_all [Side.opp]
    have hray : q.side.sign ∈ q.side.ray := by
      change 0 < q.side.sign * q.side.sign; rw [N6_6.sign_mul_self]; exact one_pos
    have hmb : q.chart (realPt q.side.sign) ∈ q.base := mem_image_of_mem _ ⟨_,hray,rfl⟩
    set w := q.chart (realPt q.side.sign)
    have h1 := hp.2.2.2.2.2.1 (N6_6Compose.composite_base hq hsq hmb)
    obtain ⟨x,hx,hxe⟩ := h1
    have hwy : p.chart w ∉ y.trace := avoid_closed D.good D.fwd hp hs
      (chart_closed hq (N9_8.realPt_mem_closure_half _)) (disjoint_left.1 hq.2.2.2.2.2.2.1 hmb)
    have hcl : p.chart w ∈ closure (onSphere p'.dom) := by
      refine closure_mono (cell_sub hp' hq') ?_
      rw [e]
      refine ((chart_cont hp).mono (closure_mono ((dom_in hq).trans sdiff_subset))).image_closure ?_
      exact mem_image_of_mem _ (base_closure hq hmb)
    rw [← hxe] at hcl hwy
    obtain ⟨t,ht,hte⟩ := N6_6Pocket.exists_base hp' hwy hcl
    obtain ⟨x',hx',e'⟩ := hp'.2.2.2.2.2.1 (mem_image_of_mem p'.chart ⟨t,ht,rfl⟩)
    have : x' = x := N4_5D.realPt_inj (e'.trans hte)
    subst this
    rw [hs'] at hx'
    rw [hs] at hx
    exact ray_disjoint hx hx'
  have hF := cell_chart hp hq
  have hF' := cell_chart hp' hq'
  have hn : pole ∉ cell p q := fun h => by
    obtain ⟨z,-,hz⟩ := (hoff h).1; exact OnePoint.coe_ne_infty z hz
  have hsurj : ∀ z ∈ closure half, ∃ w ∈ closure half, p.chart (q.chart w) = p'.chart (q'.chart z) := by
    intro z hz
    have h1 : p'.chart (q'.chart z) ∈ closure (cell p' q') := by
      have h2 : MapsTo (p'.chart ∘ q'.chart) half (cell p' q') := hF'.1.1.1.2.2.1.mapsTo
      exact closure_mono h2.image_subset (hF'.1.1.2.image_closure (mem_image_of_mem _ hz))
    rw [e] at h1
    have h3 : closure (cell p q) ⊆ (p.chart ∘ q.chart) '' closure half := by
      refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn hF.1.1.2).isClosed
      rw [← hF.1.1.1.2.2.1.image_eq]; exact image_mono subset_closure
    exact h3 h1
  have f0 : p.chart (q.chart (pt 0)) = p.chart ((p.branch y).run q.first) := hF.1.2.1
  have f1 : p.chart (q.chart pole) = p.chart ((p.branch y).run q.last) := hF.1.2.2
  have f0' : p'.chart (q'.chart (pt 0)) = p'.chart ((p'.branch c).run q'.first) := hF'.1.2.1
  have f1' : p'.chart (q'.chart pole) = p'.chart ((p'.branch c).run q'.last) := hF'.1.2.2
  have hqs'' : q'.side = σ.opp.opp := hqs'.trans (opp_opp σ).symm
  have g0 := gap_marks D'.fwd hp' hs' hq' hqs'' (Or.inl rfl)
  have g1 := gap_marks D'.fwd hp' hs' hq' hqs'' (Or.inr rfl)
  have k0 := gap_marks D.fwd hp hs hq hqs (Or.inl rfl)
  have k1 := gap_marks D.fwd hp hs hq hqs (Or.inr rfl)
  obtain ⟨w0,hw0,e0⟩ := hsurj _ zero_half
  obtain ⟨w1,hw1,e1⟩ := hsurj _ N17_2Chart.pole_mem
  have hends : p.chart ((p.branch y).run q.first) = p'.chart ((p'.branch c).run q'.first) ∧
      p.chart ((p.branch y).run q.last) = p'.chart ((p'.branch c).run q'.last) := by
    have hne : pt 0 ≠ pole := OnePoint.coe_ne_infty _
    have hne' : w0 ≠ w1 := fun h => hne (hF'.2 zero_half N17_2Chart.pole_mem
      (by change p'.chart _ = p'.chart _; rw [← e0,← e1,h]))
    rcases gap_boundary D.good D.fwd hp hs hq hqs hw0 (by rw [e0,f0']; exact g0.symm) with h0|h0 <;>
      rcases gap_boundary D.good D.fwd hp hs hq hqs hw1 (by rw [e1,f1']; exact g1.symm) with h1|h1
    · exact (hne' (h0.trans h1.symm)).elim
    · rw [h0] at e0; rw [h1] at e1
      exact ⟨f0.symm.trans (e0.trans f0'),f1.symm.trans (e1.trans f1')⟩
    · exfalso
      rw [h0] at e0; rw [h1] at e1
      obtain ⟨v0,hv0,ev0⟩ := k0.2
      obtain ⟨v1,hv1,ev1⟩ := k1.2
      obtain ⟨s0,hs0,es0⟩ := g0.2
      obtain ⟨s1,hs1,es1⟩ := g1.2
      have hlt := branch_clock D.fwd hp hs (time_mem hq).1 (time_mem hq).2 hv0 hv1 ev0.symm ev1.symm
        hq.2.1
      have hlt' := branch_clock D'.fwd hp' hs' (time_mem hq').1 (time_mem hq').2 hs0 hs1 es0.symm
        es1.symm hq'.2.1
      have h2 := common_order D.good D.fwd hs0 hs1 hv1 hv0
        (es0.trans (f0'.symm.trans (e0.symm.trans (f1.trans ev1.symm))))
        (es1.trans (f1'.symm.trans (e1.symm.trans (f0.trans ev0.symm)))) hlt'
      exact lt_asymm hlt h2
    · exact (hne' (h0.trans h1.symm)).elim
  rw [e,← hends.1,← hends.2] at hF'
  obtain ⟨a,ha,hE⟩ := N17_2Chart.stripChart_unique hn hF' hF
  obtain ⟨q₁,hq₁,hqs₁,-,hqe⟩ := exists_dil hq ha
  refine ⟨p,q₁,hp,hs,hq₁,hqs₁.trans hqs,fun z hz => ?_⟩
  rw [hE hz]
  change p.chart (q.chart _) = p.chart (q₁.chart z)
  rw [hqe hz]; rfl

end IGBlueprint.Lib.N5_3Fin

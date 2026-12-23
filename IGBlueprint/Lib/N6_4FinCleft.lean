import IGBlueprint.Lib.N5_3FinHold

/-!
# Node 6.4: two holders with the same ends

`Cleft σ c d α β α' β'`: the chords `c`, `d` have the gap `(α, β)`, respectively `(α', β')`, in their
contacts with the shore of the side `σ`, and agree before and after it. Then every other excursion
disk of `c` is an excursion disk of `d` (`disk_transfer`), with the same law (`arm_transfer`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace IGBlueprint.Lib.N6_4Fin
open IGBlueprint N6_6Region N5_3Fin
open N3_2 (heightOf height_cont)

variable {σ : Side} {c d : Curve} {p q : Pocket} {a b u v α β α' β' : ℝ}

theorem arc_sub (hd : d.Simple) {K : Set Sph} (hK : IsPreconnected K)
    (hsub : K ⊆ d.run '' Icc 0 1) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h1 : d.run s ∈ K) (h2 : d.run t ∈ K) : d.run '' Icc s t ⊆ K := by
  rintro _ ⟨r, hr, rfl⟩
  by_contra hn
  have hr0 : r ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hcl : ∀ x y : ℝ, IsClosed (d.run '' Icc x y) := fun x y =>
    (isCompact_Icc.image (N17_2Window.continuous_run d)).isClosed
  obtain ⟨z, hzK, ⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩ := isPreconnected_closed_iff.1 hK
    (d.run '' Icc 0 r) (d.run '' Icc r 1) (hcl _ _) (hcl _ _) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := hsub hz
      rcases le_total x r with h | h
      · exact Or.inl ⟨x, ⟨hx.1, h⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨h, hx.2⟩, rfl⟩)
    ⟨_, h1, ⟨s, ⟨hs.1, hr.1⟩, rfl⟩⟩ ⟨_, h2, ⟨t, ⟨hr.2, ht.2⟩, rfl⟩⟩
  have hxy : y = x := hd ⟨hr0.1.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans hr0.2⟩ he
  have : x = r := le_antisymm hx.2 (hxy ▸ hy.1)
  exact hn (this ▸ hzK)

/-- Two chords which agree off one gap of their contact sets. -/
structure Cleft (σ : Side) (c d : Curve) (α β α' β' : ℝ) : Prop where
  hc : Good c
  hd : Good d
  cα : α ∈ contacts σ c
  cβ : β ∈ contacts σ c
  lt : α < β
  gap : Disjoint (Ioo α β) (contacts σ c)
  dα : α' ∈ contacts σ d
  dβ : β' ∈ contacts σ d
  lt' : α' < β'
  gap' : Disjoint (Ioo α' β') (contacts σ d)
  eα : c.run α = d.run α'
  eβ : c.run β = d.run β'
  lo : c.run '' Icc 0 α = d.run '' Icc 0 α'
  hi : c.run '' Icc β 1 = d.run '' Icc β' 1

theorem Cleft.symm (h : Cleft σ c d α β α' β') : Cleft σ d c α' β' α β :=
  ⟨h.hd, h.hc, h.dα, h.dβ, h.lt', h.gap', h.cα, h.cβ, h.lt, h.gap, h.eα.symm, h.eβ.symm,
    h.lo.symm, h.hi.symm⟩

theorem trace_run (c : Curve) : c.trace = c.run '' Icc 0 1 := rfl

section share

variable (hd : Good d)

include hd in
/-- The last contact before the common time is not higher for the first chord. -/
theorem height_lo (cα : α ∈ contacts σ c) (hαa : α ≤ a) (dα : α' ∈ contacts σ d)
    (gap' : Disjoint (Ioo α' β') (contacts σ d)) (huβ : u < β') (hu : u ≤ 1)
    (hi : c.run '' Icc 0 a ⊆ d.run '' Icc 0 u) :
    heightOf (c.run α) ≤ heightOf (d.run α') := by
  obtain ⟨t, ht, he⟩ := hi ⟨α, ⟨cα.1.1, hαa⟩, rfl⟩
  have htc : t ∈ contacts σ d := ⟨⟨ht.1, ht.2.trans hu⟩, by
    show d.run t ∈ shore σ
    rw [he]; exact cα.2⟩
  rw [← he]
  refine (contact_order hd).monotoneOn htc dα (le_of_not_gt fun h => ?_)
  exact disjoint_left.1 gap' ⟨h, ht.2.trans_lt huβ⟩ htc

include hd in
theorem height_hi (cβ : β ∈ contacts σ c) (hβb : b ≤ β) (dβ : β' ∈ contacts σ d)
    (gap' : Disjoint (Ioo α' β') (contacts σ d)) (hαv : α' < v) (hv : 0 ≤ v)
    (hi : c.run '' Icc b 1 ⊆ d.run '' Icc v 1) :
    heightOf (d.run β') ≤ heightOf (c.run β) := by
  obtain ⟨t, ht, he⟩ := hi ⟨β, ⟨hβb, cβ.1.2⟩, rfl⟩
  have htc : t ∈ contacts σ d := ⟨⟨hv.trans ht.1, ht.2⟩, by
    show d.run t ∈ shore σ
    rw [he]; exact cβ.2⟩
  rw [← he]
  refine (contact_order hd).monotoneOn dβ htc (le_of_not_gt fun h => ?_)
  exact disjoint_left.1 gap' ⟨hαv.trans_le ht.1, h⟩ htc

end share

/-- **Two holders with the same ends have one cleft.** The common pieces reach into it. -/
theorem cleft_of_share (hc : Good c) (hd : Good d) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) (hi : c.part 0 a = d.part 0 u)
    (hf : c.part b 1 = d.part v 1)
    (hs : Disjoint ((c.part a b).trace ∪ (d.part u v).trace) (shore σ)) :
    ∃ α β α' β', Cleft σ c d α β α' β' ∧ α < a ∧ b < β ∧ α' < u ∧ v < β' := by
  rw [N15_1.trace_part c ha.le hab hb.le, N15_1.trace_part d hu.le huv hv.le] at hs
  have hi' : c.run '' Icc 0 a = d.run '' Icc 0 u := by
    rw [← N15_1.trace_part c le_rfl ha.le (hab.trans hb.le), hi,
      N15_1.trace_part d le_rfl hu.le (huv.trans hv.le)]
  have hf' : c.run '' Icc b 1 = d.run '' Icc v 1 := by
    rw [← N15_1.trace_part c (ha.le.trans hab) hb.le le_rfl, hf,
      N15_1.trace_part d (hu.le.trans huv) hv.le le_rfl]
  have nc : ∀ t ∈ Icc a b, t ∉ contacts σ c := fun t ht h =>
    disjoint_left.1 hs (Or.inl ⟨t, ht, rfl⟩) h.2
  have nd : ∀ t ∈ Icc u v, t ∉ contacts σ d := fun t ht h =>
    disjoint_left.1 hs (Or.inr ⟨t, ht, rfl⟩) h.2
  obtain ⟨α, cα, β, cβ, hαβ, gap⟩ := gap_ends hc ⟨ha.le, hab.trans hb.le⟩
    (nc a ⟨le_rfl, hab⟩)
  obtain ⟨α', dα, β', dβ, hαβ', gap'⟩ := gap_ends hd ⟨hu.le, huv.trans hv.le⟩
    (nd u ⟨le_rfl, huv⟩)
  have hbβ : b < β := lt_of_not_ge fun h => nc β ⟨hαβ.2.le, h⟩ cβ
  have hvβ : v < β' := lt_of_not_ge fun h => nd β' ⟨hαβ'.2.le, h⟩ dβ
  have eα : c.run α = d.run α' := height_inj cα.2 dα.2 (le_antisymm
    (height_lo hd cα hαβ.1.le dα gap' hαβ'.2 (huv.trans hv.le) hi'.le)
    (height_lo hc dα hαβ'.1.le cα gap hαβ.2 (hab.trans hb.le) hi'.ge))
  have eβ : c.run β = d.run β' := height_inj cβ.2 dβ.2 (le_antisymm
    (height_hi hc dβ hvβ.le cβ gap (hαβ.1.trans_le hab) (ha.le.trans hab) hf'.ge)
    (height_hi hd cβ hbβ.le dβ gap' (hαβ'.1.trans_le huv) (hu.le.trans huv) hf'.le))
  have hcon : ∀ (e : Curve) (x y : ℝ), IsPreconnected (e.run '' Icc x y) := fun e x y =>
    isPreconnected_Icc.image _ (N17_2Window.continuous_run e).continuousOn
  have h00 : c.run 0 = d.run 0 := (show c.run 0 = pt 0 from hc.2.1).trans
    (show d.run 0 = pt 0 from hd.2.1).symm
  have h11 : c.run 1 = d.run 1 := (show c.run 1 = pole from hc.2.2.1).trans
    (show d.run 1 = pole from hd.2.2.1).symm
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have lo1 : c.run '' Icc 0 α ⊆ d.run '' Icc 0 1 := (image_mono (Icc_subset_Icc_right hαβ.1.le)).trans
    (hi'.le.trans (image_mono (Icc_subset_Icc_right (huv.trans hv.le))))
  have lo2 : d.run '' Icc 0 α' ⊆ c.run '' Icc 0 1 := (image_mono (Icc_subset_Icc_right hαβ'.1.le)).trans
    (hi'.ge.trans (image_mono (Icc_subset_Icc_right (hab.trans hb.le))))
  have hi1 : c.run '' Icc β 1 ⊆ d.run '' Icc 0 1 := (image_mono (Icc_subset_Icc_left hbβ.le)).trans
    (hf'.le.trans (image_mono (Icc_subset_Icc_left (hu.le.trans huv))))
  have hi2 : d.run '' Icc β' 1 ⊆ c.run '' Icc 0 1 := (image_mono (Icc_subset_Icc_left hvβ.le)).trans
    (hf'.ge.trans (image_mono (Icc_subset_Icc_left (ha.le.trans hab))))
  refine ⟨α, β, α', β', ⟨hc, hd, cα, cβ, hαβ.1.trans hαβ.2, gap, dα, dβ, hαβ'.1.trans hαβ'.2, gap',
    eα, eβ, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩, hαβ.1, hbβ, hαβ'.1, hvβ⟩
  · exact arc_sub hc.1 (hcon d 0 α') lo2 z0 cα.1 ⟨0, ⟨le_rfl, dα.1.1⟩, h00.symm⟩
      ⟨α', ⟨dα.1.1, le_rfl⟩, eα.symm⟩
  · exact arc_sub hd.1 (hcon c 0 α) lo1 z0 dα.1 ⟨0, ⟨le_rfl, cα.1.1⟩, h00⟩
      ⟨α, ⟨cα.1.1, le_rfl⟩, eα⟩
  · exact arc_sub hc.1 (hcon d β' 1) hi2 cβ.1 z1 ⟨β', ⟨le_rfl, dβ.1.2⟩, eβ.symm⟩
      ⟨1, ⟨dβ.1.2, le_rfl⟩, h11.symm⟩
  · exact arc_sub hd.1 (hcon c β 1) hi1 dβ.1 z1 ⟨β, ⟨le_rfl, cβ.1.2⟩, eβ⟩
      ⟨1, ⟨cβ.1.2, le_rfl⟩, h11⟩

/-! ### The other disks -/

variable (h : Cleft σ c d α β α' β')

include h in
theorem other_times (hp : p.ofChord c) (hs : p.side = σ) (hn : ¬(p.first = α ∧ p.last = β)) :
    p.last ≤ α ∨ β ≤ p.first := by
  obtain ⟨hf, hl⟩ := left_contacts hp hs
  have hg := disjoint_left.1 (gap_left h.hc hp hs)
  have hg' := disjoint_left.1 h.gap
  by_contra! hcon
  refine hn ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun h1 => hg' ⟨h1, hcon.2⟩ hf
  · exact le_of_not_gt fun h1 => hg ⟨h1, hcon.1⟩ h.cα
  · exact le_of_not_gt fun h1 => hg ⟨hcon.2, h1⟩ h.cβ
  · exact le_of_not_gt fun h1 => hg' ⟨hcon.1, h1⟩ hl

include h in
theorem arc_in_trace {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h1 : t ≤ α ∨ β ≤ t) :
    c.run t ∈ d.trace := by
  rcases h1 with h1 | h1
  · obtain ⟨s, hs, he⟩ := h.lo.le ⟨t, ⟨ht.1, h1⟩, rfl⟩
    exact ⟨s, ⟨hs.1, hs.2.trans h.dα.1.2⟩, he⟩
  · obtain ⟨s, hs, he⟩ := h.hi.le ⟨t, ⟨h1, ht.2⟩, rfl⟩
    exact ⟨s, ⟨h.dβ.1.1.trans hs.1, hs.2⟩, he⟩

include h in
/-- A contact of `d` is a point of `c`. -/
theorem shore_trace {z : Sph} (hz : z ∈ shore σ) (hd : z ∈ d.trace) : z ∈ c.trace := by
  obtain ⟨t, ht, rfl⟩ := hd
  refine arc_in_trace h.symm ht ?_
  by_contra! hcon
  exact disjoint_left.1 h.gap' ⟨hcon.1, hcon.2⟩ ⟨ht, hz⟩

include h in
theorem not_both (hp : p.ofChord c) (hs : p.side = σ) (hn : ¬(p.first = α ∧ p.last = β)) :
    ¬(c.run α ∈ closure (onSphere p.dom) ∧ c.run β ∈ closure (onSphere p.dom)) := by
  rintro ⟨h1, h2⟩
  have h1' := (run_mem hp h.hc.1 h.cα.1).1 h1
  have h2' := (run_mem hp h.hc.1 h.cβ.1).1 h2
  rcases other_times h hp hs hn with h3 | h3
  · linarith [h2'.2, h.lt]
  · linarith [h1'.1, h.lt]

include h in
/-- The disk is a disk of the complement of the second chord. -/
theorem dom_other (hp : p.ofChord c) (hs : p.side = σ) (hn : ¬(p.first = α ∧ p.last = β)) :
    onSphere p.dom ⊆ half \ d.trace ∧
      closure (onSphere p.dom) ∩ (half \ d.trace) ⊆ onSphere p.dom := by
  have hot := other_times h hp hs hn
  have harc : ∀ t ∈ Icc p.first p.last, t ≤ α ∨ β ≤ t := fun t ht =>
    hot.imp ht.2.trans fun h1 => h1.trans ht.1
  constructor
  · intro z hz
    refine ⟨(dom_in hp hz).1, ?_⟩
    have hoc := (dom_in hp hz).2
    rintro ⟨t, ht, rfl⟩
    by_cases hm : t ≤ α' ∨ β' ≤ t
    · exact hoc (arc_in_trace h.symm ht hm)
    push Not at hm
    have hM : IsPreconnected (d.run '' Ioo α' β') :=
      isPreconnected_Ioo.image _ (N17_2Window.continuous_run d).continuousOn
    have hsub : d.run '' Ioo α' β' ⊆ onSphere p.dom := by
      refine hM.subset_of_closure_inter_subset (dom_region hp).1 ⟨_, ⟨t, hm, rfl⟩, hz⟩ ?_
      rintro _ ⟨hy, ⟨s, hs', rfl⟩⟩
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨h.dα.1.1.trans hs'.1.le, hs'.2.le.trans h.dβ.1.2⟩
      rcases closed_cases hp hy with h1 | h1 | ⟨r, hr, he⟩
      · exact h1
      · exact (disjoint_left.1 h.gap' hs' ⟨hsI, left_base hp hs h1⟩).elim
      · exfalso
        have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hr.1, hr.2.trans hp.2.2.1⟩
        rcases harc r hr with h1 | h1
        · obtain ⟨x, hx, hxe⟩ := h.lo.le ⟨r, ⟨hrI.1, h1⟩, rfl⟩
          have := h.hd.1 ⟨hx.1, hx.2.trans h.dα.1.2⟩ hsI (hxe.trans he)
          linarith [hx.2, hs'.1]
        · obtain ⟨x, hx, hxe⟩ := h.hi.le ⟨r, ⟨h1, hrI.2⟩, rfl⟩
          have := h.hd.1 ⟨h.dβ.1.1.trans hx.1, hx.2⟩ hsI (hxe.trans he)
          linarith [hx.1, hs'.2]
    have hcl : d.run '' Icc α' β' ⊆ closure (onSphere p.dom) := by
      rw [← closure_Ioo h.lt'.ne]
      exact (image_closure_subset_closure_image (N17_2Window.continuous_run d)).trans
        (closure_mono hsub)
    refine not_both h hp hs hn ⟨?_, ?_⟩
    · rw [h.eα]; exact hcl ⟨α', left_mem_Icc.2 h.lt'.le, rfl⟩
    · rw [h.eβ]; exact hcl ⟨β', right_mem_Icc.2 h.lt'.le, rfl⟩
  · rintro z ⟨hz, hh, hnt⟩
    rcases closed_cases hp hz with h1 | h1 | ⟨t, ht, rfl⟩
    · exact h1
    · obtain ⟨t, -, rfl⟩ := hp.2.2.2.2.2.1 h1
      exact ((N4_5B.realPt_mem_frontier t).2 hh).elim
    · exact (hnt (arc_in_trace h ⟨hp.1.trans ht.1, ht.2.trans hp.2.2.1⟩ (harc t ht))).elim

theorem base_sub (hp : p.ofChord c) (hs : p.side = σ) (hq : q.ofChord d)
    (hd : p.dom = q.dom) (hsh : ∀ z ∈ shore σ, z ∈ d.trace → z ∈ c.trace) : p.base ⊆ q.base := by
  intro z hz
  have h1 := base_closure hp hz
  rw [hd] at h1
  rcases closed_cases hq h1 with h2 | h2 | ⟨t, -, rfl⟩
  · obtain ⟨t, -, rfl⟩ := hp.2.2.2.2.2.1 hz
    exact ((N4_5B.realPt_mem_frontier t).2 (dom_in hq h2).1).elim
  · exact h2
  · exact (disjoint_left.1 hp.2.2.2.2.2.2.1 hz
      (hsh _ (left_base hp hs hz) (N9_8.run_mem_trace d t))).elim

theorem ends_of_base (hc : Good c) (hd : Good d) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord d) (hqs : q.side = σ) (hb : p.base = q.base) :
    c.run p.first = d.run q.first ∧ c.run p.last = d.run q.last := by
  have h1 := height_base hc hp hs
  rw [hb, height_base hd hq hqs] at h1
  obtain ⟨p1, p2⟩ := left_contacts hp hs
  obtain ⟨q1, q2⟩ := left_contacts hq hqs
  have o1 : heightOf (c.run p.first) < heightOf (c.run p.last) := contact_order hc p1 p2 hp.2.1
  have o2 : heightOf (d.run q.first) < heightOf (d.run q.last) := contact_order hd q1 q2 hq.2.1
  have e1 := congrArg sInf h1
  have e2 := congrArg sSup h1
  rw [csInf_Ioo o1, csInf_Ioo o2] at e1
  rw [csSup_Ioo o1, csSup_Ioo o2] at e2
  exact ⟨height_inj p1.2 q1.2 e1.symm, height_inj p2.2 q2.2 e2.symm⟩

include h in
/-- **The other disks are common.** -/
theorem disk_transfer (hp : p.ofChord c) (hs : p.side = σ) (hn : ¬(p.first = α ∧ p.last = β)) :
    ∃ q : Pocket, q.ofChord d ∧ q.side = σ ∧ q.dom = p.dom ∧ ¬(q.first = α' ∧ q.last = β') ∧
      q.entry = p.entry ∧ q.exit = p.exit := by
  obtain ⟨hD1, hD2⟩ := dom_other h hp hs hn
  obtain ⟨z, hz⟩ : p.base.Nonempty :=
    ⟨_, ⟨_, ⟨p.side.sign, by cases p.side <;> simp [Side.ray, Side.sign], rfl⟩, rfl⟩⟩
  obtain ⟨x, hx, rfl⟩ := hp.2.2.2.2.2.1 hz
  have hzc : realPt x ∉ c.trace := disjoint_left.1 hp.2.2.2.2.2.2.1 hz
  have hzd : realPt x ∉ d.trace := fun h1 => hzc (shore_trace h (left_base hp hs hz) h1)
  obtain ⟨q, hq, hxq, -⟩ := N6_6Pocket.exists_ispec h.hd.1 h.hd.2.1 h.hd.2.2.1 h.hd.2.2.2 hzd
  have hqs : q.side = σ := by
    obtain ⟨y, hy, he⟩ := hq.2.2.2.2.2.1 hxq
    have e := N4_5D.realPt_inj he
    subst y
    rw [hs] at hx
    exact N6_6.side_eq_of_sign hy hx
  have heq := region_at (dom_region hq) (dom_region hp) (dom_in hq) hD1 (dom_closed hq) hD2 hzd
    (base_closure hq hxq) (base_closure hp hz)
  have hdom : q.dom = p.dom := SetLike.coe_injective
    ((Set.image_injective.mpr OnePoint.coe_injective) heq)
  have hbase : q.base = p.base := Subset.antisymm
    (base_sub hq hqs hp hdom fun z h1 h2 => shore_trace h.symm h1 h2)
    (base_sub hp hs hq hdom.symm fun z h1 h2 => shore_trace h h1 h2)
  obtain ⟨e1, e2⟩ := ends_of_base h.hd h.hc hq hqs hp hs hbase
  refine ⟨q, hq, hqs, hdom, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    refine not_both h hp hs hn ⟨?_, ?_⟩
    · rw [h.eα, ← hdom, ← h1, run_mem hq h.hd.1 ⟨hq.1, hq.2.1.le.trans hq.2.2.1⟩]
      exact left_mem_Icc.2 hq.2.1.le
    · rw [h.eβ, ← hdom, ← h2, run_mem hq h.hd.1 ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩]
      exact right_mem_Icc.2 hq.2.1.le
  · rw [entry_eq hq, entry_eq hp, e1]
  · rw [exit_eq hq, exit_eq hp, e2]

/-- Pockets of two chords with one disk and one pair of ends carry the same law. -/
theorem arm_transfer {k : ℝ} (hk : 0 < k) (hp : p.ofChord c) (hq : q.ofChord d)
    (hs : p.side = q.side) (hd : p.dom = q.dom) (he : p.entry = q.entry) (hx : p.exit = q.exit)
    {w v v' : Word} {b : ℝ} (hv : p.readsWord w v b) (hv' : q.readsWord w v' b) :
    inChart p.chart (chordal k v) = inChart q.chart (chordal k v') := by
  have h1 := hq.2.2.2.2.1
  rw [← hd, ← entry_eq hq, ← exit_eq hq, ← he, ← hx, entry_eq hp, exit_eq hp] at h1
  obtain ⟨a, ha, he⟩ := N17_2Chart.stripChart_unique
    (fun h => N17_2Comp.pole_not_mem_half (dom_in hp h).1) hp.2.2.2.2.1 h1
  have h := read_dilated hs ha he hv
  rw [inChart_dilated hk hv.1 ha (chart_cont hq) he,
    N14_1.chordal_eq_of_cum hk h.1 hv'.1 fun s r hr => read_unique h hv' (fun _ _ => rfl) s hr]

end IGBlueprint.Lib.N6_4Fin

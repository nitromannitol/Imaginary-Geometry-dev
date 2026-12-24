import IGBlueprint.Lib.N79_1RulWtrZon

/-!
# Step 1b of 79.1, `TrackStep`: the path stays in the region between two contacts

`in_room`: between its visits of two consecutive contacts the path is, off the walls, in the room between them. `in_tail`: after the visit of the last
contact it is, off the walls, in the last region, if it ends far to the right.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint N29_1 N29_5Fin N79_1RulPas

variable {F K P : ℝ → ℂ} {M ρ σ s s' w w' u u' t y : ℝ}

/-- A simple path between the walls, from the common beginning, which is at the contact `F s` at time `u`. -/
structure Way (F K P : ℝ → ℂ) (u s : ℝ) : Prop where
  cont : ContinuousOn P (Icc 0 1)
  inj : InjOn P (Icc 0 1)
  beg : P 0 = F 0
  mid : ∀ t ∈ Icc (0:ℝ) 1, P t ∈ Mid F K
  re : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (P t).re
  u0 : 0 ≤ u
  u1 : u ≤ 1
  at_ : P u = F s
  s0 : 0 ≤ s
  sK : F s ∈ range K

variable (T : Two F K M ρ σ)
include T

theorem time_pos {r : ℝ} (h : 0 ≤ (F r).re ∨ 0 ≤ (K r).re) : 0 ≤ r := by
  by_contra hr
  have h1 := T.neg r (not_le.1 hr)
  rw [← T.same r (not_le.1 hr).le] at h
  rcases h with h | h <;> linarith

theorem wall_after (W : Way F K P u s) (hw : F s = K w) (hut : u < t) (hty : t ≤ y) (hy : y ≤ 1) (hR : Reach F K s (P y)) :
    (∀ r, P t = F r → s < r) ∧ ∀ r, P t = K r → w < r := by
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨W.u0.trans hut.le, hty.trans hy⟩
  have hne : P t ≠ F s := fun h => hut.ne' (W.inj ht ⟨W.u0, W.u1⟩ (h.trans W.at_.symm))
  constructor
  · intro r e
    obtain ⟨x, hx, hx'⟩ := from_wall W.cont W.inj W.mid W.u0 hut hty hy W.at_ hR T.pF.cont rfl (fun t => line_range_mid T.pF T.below)
      (time_pos T (Or.inl (e ▸ W.re t ht))) e
    refine lt_of_le_of_ne (T.pF.inj hx' ▸ hx.2) fun h => hne (by rw [e, h])
  · intro r e
    obtain ⟨x, hx, hx'⟩ := from_wall W.cont W.inj W.mid W.u0 hut hty hy W.at_ hR T.pK.cont (T.same 0 le_rfl).symm
      (fun t => ⟨T.below.up T.pK t, (range_notMem_sides T.pK t).1⟩) (time_pos T (Or.inr (e ▸ W.re t ht))) e
    refine lt_of_le_of_ne (T.pK.inj (hx'.trans hw) ▸ hx.2) fun h => hne (by rw [e, ← h, hw])

theorem wall_before (W : Way F K P u' s') (hw : F s' = K w') (ht0 : 0 ≤ t) (htu : t < u') :
    (∀ r, P t = F r → r < s') ∧ ∀ r, P t = K r → r < w' := by
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨ht0, htu.le.trans W.u1⟩
  have key : ¬ Reach F K s' (P t) := fun h => by
    obtain ⟨x, hx, hx'⟩ := h P t ht0 (W.cont.mono (Icc_subset_Icc_right ht.2)) W.beg (fun r hr => W.mid r ⟨hr.1, hr.2.trans ht.2⟩) rfl
    have := W.inj ⟨hx.1, hx.2.trans ht.2⟩ ⟨W.u0, W.u1⟩ (hx'.trans W.at_.symm)
    linarith [hx.2]
  exact ⟨fun r e => not_le.1 fun h => key (e ▸ reach_first T W.s0 W.sK h), fun r e => not_le.1 fun h => key (e ▸ reach_second T W.s0 hw h)⟩

omit T in
theorem gap_open (hF : ProperLine F) (hK : ProperLine K) : IsOpen (Gap F K) := hF.sides.1.inter hK.sides.2.1

/-- The last visit of the walls before a time in the gap. -/
theorem back_touch (hc : ContinuousOn P (Icc 0 1)) (hu : 0 ≤ u) (hut : u < t) (ht : t ≤ 1) (h : P u ∉ Gap F K) (hG : P t ∈ Gap F K) :
    ∃ t₁ ∈ Ico u t, P t₁ ∉ Gap F K ∧ P t₁ ∈ closure (connectedComponentIn (Gap F K) (P t)) := by
  have hc' : ContinuousOn P (Icc u t) := hc.mono (Icc_subset_Icc hu ht)
  have hS : IsClosed (Icc u t ∩ P ⁻¹' (Gap F K)ᶜ) := hc'.preimage_isClosed_of_isClosed isClosed_Icc (gap_open T.pF T.pK).isClosed_compl
  have hb : BddAbove (Icc u t ∩ P ⁻¹' (Gap F K)ᶜ) := ⟨t, fun x hx => hx.1.2⟩
  obtain ⟨h1, h2⟩ := hS.csSup_mem ⟨u, ⟨le_rfl, hut.le⟩, h⟩ hb
  set x := sSup (Icc u t ∩ P ⁻¹' (Gap F K)ᶜ)
  have hxt : x < t := lt_of_le_of_ne h1.2 fun e => h2 (by rw [e]; exact hG)
  have hall : ∀ r ∈ Ioc x t, P r ∈ Gap F K := fun r hr => by
    by_contra h3
    exact absurd (le_csSup hb ⟨⟨h1.1.trans hr.1.le, hr.2⟩, h3⟩) (not_le.2 hr.1)
  have hsub : P '' Ioc x t ⊆ connectedComponentIn (Gap F K) (P t) :=
    (isPreconnected_Ioc.image _ (hc'.mono fun r hr => ⟨h1.1.trans hr.1.le, hr.2⟩)).subset_connectedComponentIn ⟨t, ⟨hxt, le_rfl⟩, rfl⟩
      (by rintro _ ⟨r, hr, rfl⟩; exact hall r hr)
  refine ⟨x, ⟨h1.1, hxt⟩, h2, closure_mono hsub ?_⟩
  have h4 : ContinuousWithinAt P (Ioc x t) x := (hc' x h1).mono fun r hr => ⟨h1.1.trans hr.1.le, hr.2⟩
  exact h4.mem_closure_image (by rw [closure_Ioc hxt.ne]; exact ⟨le_rfl, hxt.le⟩)

/-- The next visit of the walls after a time in the gap. -/
theorem next_touch (hc : ContinuousOn P (Icc 0 1)) (h0 : 0 ≤ t) (hty : t ≤ y) (hy : y ≤ 1) (hG : P t ∈ Gap F K) :
    (∃ t₂ ∈ Ioc t y, P t₂ ∉ Gap F K ∧ P t₂ ∈ closure (connectedComponentIn (Gap F K) (P t))) ∨ P y ∈ connectedComponentIn (Gap F K) (P t) := by
  have hc' : ContinuousOn P (Icc t y) := hc.mono (Icc_subset_Icc h0 hy)
  have hS : IsClosed (Icc t y ∩ P ⁻¹' (Gap F K)ᶜ) := hc'.preimage_isClosed_of_isClosed isClosed_Icc (gap_open T.pF T.pK).isClosed_compl
  rcases (Icc t y ∩ P ⁻¹' (Gap F K)ᶜ).eq_empty_or_nonempty with he | hne
  · right
    have hall : ∀ r ∈ Icc t y, P r ∈ Gap F K := fun r hr => by
      by_contra h3
      exact (he ▸ (⟨hr, h3⟩ : r ∈ Icc t y ∩ P ⁻¹' (Gap F K)ᶜ) : r ∈ (∅ : Set ℝ))
    exact (isPreconnected_Icc.image _ hc').subset_connectedComponentIn ⟨t, ⟨le_rfl, hty⟩, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hall r hr)
      ⟨y, ⟨hty, le_rfl⟩, rfl⟩
  left
  have hb : BddBelow (Icc t y ∩ P ⁻¹' (Gap F K)ᶜ) := ⟨t, fun x hx => hx.1.1⟩
  obtain ⟨h1, h2⟩ := hS.csInf_mem hne hb
  set x := sInf (Icc t y ∩ P ⁻¹' (Gap F K)ᶜ)
  have hxt : t < x := lt_of_le_of_ne h1.1 fun e => h2 (by rw [← e]; exact hG)
  have hall : ∀ r ∈ Ico t x, P r ∈ Gap F K := fun r hr => by
    by_contra h3
    exact absurd (csInf_le hb ⟨⟨hr.1, hr.2.le.trans h1.2⟩, h3⟩) (not_le.2 hr.2)
  have hsub : P '' Ico t x ⊆ connectedComponentIn (Gap F K) (P t) :=
    (isPreconnected_Ico.image _ (hc'.mono fun r hr => ⟨hr.1, hr.2.le.trans h1.2⟩)).subset_connectedComponentIn ⟨t, ⟨le_rfl, hxt⟩, rfl⟩
      (by rintro _ ⟨r, hr, rfl⟩; exact hall r hr)
  refine ⟨x, ⟨hxt, h1.2⟩, h2, closure_mono hsub ?_⟩
  have h4 : ContinuousWithinAt P (Ico t x) x := (hc' x h1).mono fun r hr => ⟨hr.1, hr.2.le.trans h1.2⟩
  exact h4.mem_closure_image (by rw [closure_Ico hxt.ne]; exact ⟨hxt.le, le_rfl⟩)

/-- The first contact of the region of `P t` is not after `s'` when the path has not been at `F s'`; it is on the walls. -/
theorem on_wall (W : Way F K P u s) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (h : P r ∉ Gap F K) : (∃ x, P r = F x) ∨ ∃ x, P r = K x := by
  rcases mid_cases T.pF T.pK (W.mid r hr) with ⟨x, hx⟩ | ⟨x, hx⟩ | h1
  · exact Or.inl ⟨x, hx.symm⟩
  · exact Or.inr ⟨x, hx.symm⟩
  · exact absurd h1 h

/-- A contact is not in the gap. -/
theorem contact_off {r : ℝ} : F r ∉ Gap F K := fun h => (range_notMem_sides T.pF r).1 h.1

/-- **Between two consecutive contacts** the path is, off the walls, in the room between them. -/
theorem in_room {V : Set ℂ} (hV : Room F K s s' V) (W : Way F K P u s) (W' : Way F K P u' s') (ht : t ∈ Ioo u u') (hG : P t ∈ Gap F K) :
    P t ∈ V := by
  have R := T.room_facts hV
  obtain ⟨w, hw⟩ := W.sK
  obtain ⟨w', hw'⟩ := W'.sK
  have hw := hw.symm
  have hw' := hw'.symm
  have ht0 : 0 ≤ t := W.u0.trans ht.1.le
  have ht1 : t ≤ 1 := ht.2.le.trans W'.u1
  have hR : Reach F K s (P u') := W'.at_ ▸ reach_first T W.s0 W.sK R.lt.le
  obtain ⟨t₁, m1, n1, c1⟩ := back_touch T W.cont W.u0 ht.1 ht1 (W.at_ ▸ contact_off T) hG
  obtain ⟨t₂, m2, n2, c2⟩ := (next_touch T W.cont ht0 ht.2.le W'.u1 hG).resolve_right fun h =>
    contact_off T (r := s') (W'.at_ ▸ connectedComponentIn_subset _ _ h)
  obtain ⟨x, c, hxc, a1, a2, hz⟩ := zone T hG
  -- the region begins before `s'`
  have hxs : x < s' := by
    obtain ⟨b1, b2⟩ := wall_before T W' hw' (W.u0.trans m1.1) (m1.2.trans ht.2)
    rcases on_wall T W ⟨W.u0.trans m1.1, m1.2.le.trans ht1⟩ n1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact (a1 r (hr ▸ c1)).trans_lt (b1 r hr)
    · by_contra h
      exact absurd (((line_le T.pF T.pK T.below hw' hxc).1 (not_lt.1 h)).trans (a2 r (hr ▸ c1))) (not_le.2 (b2 r hr))
  -- and ends after `s`
  obtain ⟨b1, b2⟩ := wall_after T W hw (ht.1.trans m2.1) m2.2 W'.u1 hR
  have hxs' : x ≤ s := not_lt.1 fun h => R.free x ⟨h, hxs⟩ ⟨c, hxc.symm⟩
  rcases hz with ⟨x', c', hxc', hlt, free, a3, a4, hr⟩ | ⟨free, -⟩
  · have h1 : s < x' := by
      rcases on_wall T W ⟨ht0.trans m2.1.le, m2.2.trans W'.u1⟩ n2 with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact (b1 r hr).trans_le (a3 r (hr ▸ c2))
      · by_contra h
        exact absurd ((a4 r (hr ▸ c2)).trans ((line_le T.pF T.pK T.below hxc' hw).1 (not_lt.1 h))) (not_le.2 (b2 r hr))
    have e1 : x = s := le_antisymm hxs' (not_lt.1 fun h => free s ⟨h, h1⟩ W.sK)
    have e2 : x' = s' := le_antisymm (not_lt.1 fun h => free s' ⟨hxs, h⟩ W'.sK) (not_lt.1 fun h => R.free x' ⟨h1, h⟩ ⟨c', hxc'.symm⟩)
    subst e1; subst e2
    rw [Two.room_eq T.pK hV hr]
    exact mem_connectedComponentIn hG
  · exact absurd W'.sK (free s' hxs)

/-- **After the last contact** the path is, off the walls, in the last region. -/
theorem in_tail {V : Set ℂ} (hV : Tail F K σ V) (W : Way F K P u σ) (hfar : ρ < (P 1).re) (hut : u < t) (ht1 : t ≤ 1) (hG : P t ∈ Gap F K) :
    P t ∈ V := by
  obtain ⟨w, hw⟩ := W.sK
  have hw := hw.symm
  have ht0 : 0 ≤ t := W.u0.trans hut.le
  have hR : Reach F K σ (P 1) := reach_far T W.s0 W.sK hfar
  obtain ⟨t₁, m1, n1, c1⟩ := back_touch T W.cont W.u0 hut ht1 (W.at_ ▸ contact_off T) hG
  obtain ⟨x, c, hxc, a1, a2, hz⟩ := zone T hG
  have hxσ : x ≤ σ := T.last x ⟨c, hxc.symm⟩
  rcases hz with ⟨x', c', hxc', hlt, free, a3, a4, hr⟩ | ⟨free, hr⟩
  · exfalso
    have h1 : x' ≤ σ := T.last x' ⟨c', hxc'.symm⟩
    rcases next_touch T W.cont ht0 ht1 le_rfl hG with ⟨t₂, m2, n2, c2⟩ | h
    · obtain ⟨b1, b2⟩ := wall_after T W hw (hut.trans m2.1) m2.2 le_rfl hR
      rcases on_wall T W ⟨ht0.trans m2.1.le, m2.2⟩ n2 with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact absurd ((a3 r (hr ▸ c2)).trans h1) (not_le.2 (b1 r hr))
      · exact absurd ((a4 r (hr ▸ c2)).trans ((line_le T.pF T.pK T.below hxc' hw).1 h1)) (not_le.2 (b2 r hr))
    · exact absurd ((T.room_facts hr).left _ h) (not_le.2 hfar)
  · have e1 : x = σ := le_antisymm hxσ (not_lt.1 fun h => free σ h W.sK)
    subst e1
    rw [tail_eq T.pK hV hr]
    exact mem_connectedComponentIn hG

end IGBlueprint.Lib.N79_1RulWtr

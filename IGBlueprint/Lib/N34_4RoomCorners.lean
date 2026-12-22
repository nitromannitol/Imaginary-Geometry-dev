import IGBlueprint.Lib.N34_4RoomEndsDefs
import IGBlueprint.Lib.N34_4_MarkedLens

/-! # 34.4 `room_ends`: the entry and the exit of a room are the corners of its two arcs. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

open private room_boundary from IGBlueprint.Lib.N34_4_MarkedLens

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

private lemma packed_inj : Function.Injective packed := fun a b h => by
  rw [packed_eq, packed_eq] at h
  exact dia_injective (OnePoint.coe_injective h)

private lemma packed_cont : Continuous packed := by
  have : packed = fun z => pt (dia z) := funext packed_eq
  rw [this]
  exact OnePoint.continuous_coe.comp continuous_dia

/-- The arc of a wall between the two marks, read on the line itself. -/
private lemma line_arc {a : Passage} (ha : a.line) {c0 c1 : ℂ} (hne : c0 ≠ c1)
    (h : a.packedLine.precedes (packed c0) (packed c1)) :
    ∃ s0 s1 : ℝ, s0 < s1 ∧ a.pos s0 = c0 ∧ a.pos s1 = c1 ∧
      (a.packedLine.between (packed c0) (packed c1)).openTrace =
        packed '' (a.pos '' Ioo s0 s1) := by
  have hp := properLine_of_line ha
  obtain ⟨-, htr, hpre, -, hop⟩ := curve_facts (line_facts hp).1 (line_facts hp).2
  rw [packedLine_eq] at h ⊢
  have h1 := h.1
  have h2 := h.2.1
  rw [htr] at h1 h2
  obtain ⟨u0, hu0, e0⟩ := h1
  obtain ⟨u1, hu1, e1⟩ := h2
  have mem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c : ℂ, packedPath a.pos u = packed c →
      u ∈ Ioo (0 : ℝ) 1 ∧ a.pos (logit u) = c := by
    intro u _ c e
    have e' : phi a.pos u = dia c := by
      rw [packed_eq] at e
      exact OnePoint.coe_injective e
    have hre : |(dia c).re| < 1 := abs_squeeze_lt c.re
    have h0 : 0 < u := by
      by_contra hn
      rw [phi, if_pos (not_lt.1 hn)] at e'
      rw [← e'] at hre
      norm_num at hre
    have h1 : u < 1 := by
      by_contra hn
      rw [phi, if_neg (not_le.2 h0), if_pos (not_lt.1 hn)] at e'
      rw [← e'] at hre
      norm_num at hre
    refine ⟨⟨h0, h1⟩, ?_⟩
    rw [phi_of_mem _ ⟨h0, h1⟩] at e'
    exact dia_injective e'
  have m0 := mem u0 hu0 c0 e0
  have m1 := mem u1 hu1 c1 e1
  have hmono : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u < v → logit u < logit v := by
    intro u hu v hv huv
    have hu' : 0 < 1 - u := sub_pos.2 hu.2
    have hv' : 0 < 1 - v := sub_pos.2 hv.2
    refine Real.log_lt_log (div_pos hu.1 hu') ?_
    rw [div_lt_div_iff₀ hu' hv']
    nlinarith
  have hlt : u0 < u1 := by
    rw [← e0, ← e1] at h
    refine lt_of_le_of_ne ((hpre u0 hu0 u1 hu1).1 h) fun e => hne ?_
    rw [← m0.2, ← m1.2, e]
  refine ⟨logit u0, logit u1, hmono _ m0.1 _ m1.1 hlt, m0.2, m1.2, ?_⟩
  rw [← e0, ← e1, hop u0 hu0 u1 hu1 hlt]
  have hval : ∀ w ∈ Ioo (0 : ℝ) 1, packedPath a.pos w = packed (a.pos (logit w)) := by
    intro w hw
    rw [packed_eq]
    exact congrArg pt (phi_of_mem _ hw)
  have hsub : ∀ w ∈ Ioo u0 u1, w ∈ Ioo (0 : ℝ) 1 := fun w hw =>
    ⟨m0.1.1.trans hw.1, hw.2.trans m1.1.2⟩
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    rw [hval w (hsub w hw)]
    exact mem_image_of_mem _ (mem_image_of_mem _
      ⟨hmono _ m0.1 _ (hsub w hw) hw.1, hmono _ (hsub w hw) _ m1.1 hw.2⟩)
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hw := logistic_mem s
    refine ⟨logistic s, ⟨?_, ?_⟩, by rw [hval _ hw, logit_logistic]⟩
    · by_contra hn
      have : logit (logistic s) ≤ logit u0 := by
        rcases (not_lt.1 hn).lt_or_eq with h | h
        · exact (hmono _ hw _ m0.1 h).le
        · rw [h]
      rw [logit_logistic] at this
      exact absurd hs.1 (not_lt.2 this)
    · by_contra hn
      have : logit u1 ≤ logit (logistic s) := by
        rcases (not_lt.1 hn).lt_or_eq with h | h
        · exact (hmono _ m1.1 _ hw h).le
        · rw [h]
      rw [logit_logistic] at this
      exact absurd hs.2 (not_lt.2 this)

/-- The entry and the exit of an incident room are common points of its walls, and the two
arcs between them bound it. -/
theorem room_corners (l : Lens) (a c : Passage) (ha : a.line) (hc : c.line) (hl : l.incident a c)
    (hcpt : IsCompact (closure (points l.dom))) :
    ∃ c0 c1 : ℂ, ∃ s0 s1 t0 t1 : ℝ, l.entry = packed c0 ∧ l.exit = packed c1 ∧
      RoomCorners a c (points l.dom) c0 c1 s0 s1 t0 t1 := by
  obtain ⟨hv, -, hpa, hpc, hoa, hoc⟩ := hl
  have hb := hv.2.2.2.1
  have hroom : closure l.room = packed '' closure (points l.dom) :=
    (image_closure_of_isCompact hcpt packed_cont.continuousOn).symm
  have h0 : pt 0 ∈ closure half := by
    rw [N29_5.closure_half]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (by simp))
  have hpo : pole ∈ closure half := by
    rw [N29_5.closure_half]
    exact mem_insert _ _
  have he : l.entry ∈ closure l.room := hb.mapsTo h0
  have hx : l.exit ∈ closure l.room := hb.mapsTo hpo
  rw [hroom] at he hx
  obtain ⟨c0, -, e0⟩ := he
  obtain ⟨c1, -, e1⟩ := hx
  have hne : c0 ≠ c1 := by
    intro h
    have : l.entry = l.exit := by rw [← e0, ← e1, h]
    exact OnePoint.coe_ne_infty (0 : ℂ) (hb.injOn h0 hpo this)
  rw [← e0, ← e1] at hpa hpc
  obtain ⟨s0, s1, hs, a0, a1, haop⟩ := line_arc ha hne hpa
  obtain ⟨t0, t1, ht, b0, b1, hcop⟩ := line_arc hc hne hpc
  rw [e0, e1] at haop hcop
  have hbankR : bank l.chart .right = packed '' (a.pos '' Ioo s0 s1) := hoa.symm.trans haop
  have hbankL : bank l.chart .left = packed '' (c.pos '' Ioo t0 t1) := hoc.symm.trans hcop
  have hbd := room_boundary hv
  have hin : ∀ q : ℂ, packed q ∈ closure l.room \ l.room → q ∈ closure (points l.dom) := by
    intro q hq
    have h := hq.1
    rw [hroom] at h
    obtain ⟨q', hq', e⟩ := h
    exact packed_inj e ▸ hq'
  have hbank : ∀ s : Side, bank l.chart s = (fun x : ℝ => l.chart (pt x)) '' s.ray := by
    intro s
    unfold bank Side.physicalRay
    rw [image_image]
    rfl
  have hreal : ∀ x : ℝ, pt (x : ℂ) ∈ closure half := by
    intro x
    rw [N29_5.closure_half]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (by simp))
  refine ⟨c0, c1, s0, s1, t0, t1, e0.symm, e1.symm, ⟨hs, ht, a0, b0, a1, b1, ?_, ?_, ?_, ?_⟩⟩
  · rintro q hq
    refine hin q ?_
    rw [hbd]
    exact Or.inl (Or.inr (hbankR ▸ mem_image_of_mem _ hq))
  · rintro q hq
    refine hin q ?_
    rw [hbd]
    exact Or.inr (hbankL ▸ mem_image_of_mem _ hq)
  · refine disjoint_left.2 fun q hqa hqc => ?_
    have m1 : packed q ∈ bank l.chart .right := hbankR ▸ mem_image_of_mem _ hqa
    have m2 : packed q ∈ bank l.chart .left := hbankL ▸ mem_image_of_mem _ hqc
    rw [hbank] at m1 m2
    obtain ⟨x, hx, ex⟩ := m1
    obtain ⟨y, hy, ey⟩ := m2
    have hxy : x = y := Complex.ofReal_injective
      (OnePoint.coe_injective (hb.injOn (hreal x) (hreal y) (ex.trans ey.symm)))
    have h1 : 0 < Side.right.sign * x := hx
    have h2 : 0 < Side.left.sign * y := hy
    rw [← hxy] at h2
    simp only [Side.sign] at h1 h2
    linarith
  · intro q hq
    have hopen : IsOpen (points l.dom) := l.dom.isOpen
    rw [hopen.frontier_eq] at hq
    have h1 : packed q ∈ closure l.room := by
      rw [hroom]
      exact mem_image_of_mem _ hq.1
    have h2 : packed q ∉ l.room := by
      rintro ⟨q', hq', e⟩
      exact hq.2 (packed_inj e ▸ hq')
    have h3 : packed q ∈ closure l.room \ l.room := ⟨h1, h2⟩
    rw [hbd] at h3
    rcases h3 with ((h | h) | h) | h
    · have : q = c0 := packed_inj (h.trans e0.symm)
      exact Or.inl ⟨s0, ⟨le_rfl, hs.le⟩, a0.trans this.symm⟩
    · have : q = c1 := packed_inj ((mem_singleton_iff.1 h).trans e1.symm)
      exact Or.inl ⟨s1, ⟨hs.le, le_rfl⟩, a1.trans this.symm⟩
    · rw [hbankR] at h
      obtain ⟨q', hq', e⟩ := h
      exact Or.inl (image_mono Ioo_subset_Icc_self (packed_inj e ▸ hq'))
    · rw [hbankL] at h
      obtain ⟨q', hq', e⟩ := h
      exact Or.inr (image_mono Ioo_subset_Icc_self (packed_inj e ▸ hq'))

end IGBlueprint.Lib.N34_4

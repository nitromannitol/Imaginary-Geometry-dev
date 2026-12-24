import IGBlueprint.Lib.N77_5FinPrdFgoCfg
import IGBlueprint.Lib.N34_4PinchEnd

/-!
# 77.5, geometry given the first path: the ends of the lens

`vertex`: a contact of the two walls on the closed room is one of the two ends. `ends_eq`: the lens with the exterior part begins and ends where
this part does, and the inner tip is on its boundary. `chart_ext`: its chart, read in the sphere.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd.Fgo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lineArc Below)
open IGBlueprint.Lib.N77_5FinFst.Len
open IGBlueprint.Lib.N77_5Second (gap Triple Span)

local notation "𝕀" => unitInterval

variable {a b : Passage} {x : DirectedPair} {l : Lens}

/-- **Contacts of the walls** on the closed room are the ends of the lens. -/
theorem vertex (ho : orderedLifts a b x) (hl : l.incident a (a.translate 1)) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀)
    (e : lineArc a.pos u = lineArc (a.translate 1).pos v) (hcl : pt (lineArc a.pos u) ∈ closure l.room) :
    pt (lineArc a.pos u) = l.entry ∨ pt (lineArc a.pos u) = l.exit := by
  obtain ⟨Tr, hab, -⟩ := N77_5Second.triple_of ho
  by_cases hu' : u ∈ Ioo (0 : ℝ) 1
  · have hv' := N29_5Fin.mem_Ioo_of_Diam hv (e ▸ N29_5Fin.lineArc_mem hu')
    rw [N77_5Second.arc_mid hu'] at hcl ⊢
    rw [N29_5Fin.lineArc_mid hu', N29_5Fin.lineArc_mid hv'] at e
    exact N34_4.pinch_is_end l a _ Tr.ha Tr.hc hl hab _ (N77_5Second.mem_closure_packed.1 hcl) ⟨_, rfl⟩ ⟨_, (N29_5Fin.pk_injective e).symm⟩
  -- the ends of the line are not inside a wall, and not in the room
  have hv' : v ∉ Ioo (0 : ℝ) 1 := fun h => hu' (N29_5Fin.mem_Ioo_of_Diam hu (e ▸ N29_5Fin.lineArc_mem h))
  have wall : ∀ {c : Passage} {r : ℝ}, c.line → r ∈ 𝕀 → r ∉ Ioo (0 : ℝ) 1 → c.packedLine.precedes l.entry l.exit →
      pt (lineArc c.pos r) ∉ (c.packedLine.between l.entry l.exit).openTrace := by
    intro c r hc hr hr' hp h
    obtain ⟨s, t, Sp⟩ := N77_5Second.exists_span hl.1 hc hp
    rw [(N77_5Second.between_span hc Sp).2] at h
    obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := h
    have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨Sp.s0.1.trans_lt hy.1, hy.2.trans_le Sp.t1.2⟩
    rw [N77_5Second.arc_inj hc (Ioo_subset_Icc_self hy') hr he] at hy'
    exact hr' hy'
  rw [← N77_5Second.room_closed l hl.1] at hcl
  obtain ⟨ζ, hζ, hζe⟩ := hcl
  rcases N13_1Fin.shut_cases hζ with rfl | h | rfl | ⟨s, y, hy, rfl⟩
  · exact .inr hζe.symm
  · exfalso
    obtain ⟨w, -, hw⟩ := hl.1.2.1 h
    rw [hζe] at hw
    have h1 : lineArc a.pos u ∈ N29_5Fin.Diam := by
      rw [← OnePoint.coe_injective hw]; exact N29_5Fin.pk_mem w
    exact hu' (N29_5Fin.mem_Ioo_of_Diam hu h1)
  · exact .inl hζe.symm
  · exfalso
    have h1 : pt (lineArc a.pos u) ∈ bank l.chart s := ⟨realPt (s.sign * y), ⟨_, by
      show 0 < s.sign * (s.sign * y)
      cases s <;> simpa [Side.sign] using hy, rfl⟩, hζe⟩
    cases s
    · rw [← hl.2.2.2.2.2] at h1
      rw [e] at h1
      exact wall Tr.hc hv hv' hl.2.2.2.1 h1
    · rw [← hl.2.2.2.2.1] at h1
      exact wall Tr.ha hu hu' hl.2.2.1 h1

variable {A D E M F : Curve} {O : Set Sph} {x' : DirectedPair} {a' b' : Passage} {n : ℤ} {T U T' U' σ₁ σ₂ : ℝ} {θ₁ θ₂ t : ℝ → ℝ}

theorem deck_line {c : Passage} (hc : ProperLine c.pos) (m : ℤ) : ContinuousOn (fun s => pt (lineArc (deck m ∘ c.pos) s)) 𝕀 :=
  OnePoint.continuous_coe.comp_continuousOn (N29_5Fin.lineArc_continuousOn (N77_2Fin.proper_deck hc m))

/-- The lift of `M` in the lens, in packed coordinates. -/
theorem Cfg.run_room (H : Cfg A D E M F O x x' a b a' b' n T U T' U' σ₁ σ₂ θ₁ θ₂ t) {m : ℤ}
    (hm : ∀ σ ∈ Ioo σ₁ σ₂, deck m (b'.pos (N29_5Fin.lt σ)) ∈ points l.dom) {σ : ℝ} (hσ : σ ∈ Ioo σ₁ σ₂) :
    pt (lineArc (deck m ∘ b'.pos) σ) ∈ l.room := by
  rw [N29_5Fin.lineArc_mid (H.mem01 hσ)]
  exact ⟨_, hm σ hσ, rfl⟩

/-- **The ends of the lens are the ends of the exterior part**, and the tip of the inner stub is on its boundary. -/
theorem Cfg.ends_eq (H : Cfg A D E M F O x x' a b a' b' n T U T' U' σ₁ σ₂ θ₁ θ₂ t) (hl : l.incident a (a.translate 1))
    (hm : ∀ σ ∈ Ioo σ₁ σ₂, deck n (b'.pos (N29_5Fin.lt σ)) ∈ points l.dom) :
    l.entry = pt (lineArc (deck n ∘ b'.pos) σ₁) ∧ l.exit = pt (lineArc (deck n ∘ b'.pos) σ₂) ∧ A.finish ∈ closure (pt '' l.physical) := by
  have ha := H.ho.1.1
  have hT := H.S.TU
  have cl : ∀ σ ∈ Icc σ₁ σ₂, pt (lineArc (deck n ∘ b'.pos) σ) ∈ closure l.room := by
    intro σ hσ
    have h1 : σ ∈ closure (Ioo σ₁ σ₂) := by rw [closure_Ioo H.tm.h12.ne]; exact hσ
    exact ((deck_line H.pb' n σ ⟨H.tm.h1.1.trans hσ.1, hσ.2.trans H.tm.h2.2⟩).mono fun s hs => Ioo_subset_Icc_self (H.mem01 hs)).mem_closure h1
      fun s hs => H.run_room hm hs
  have e0 : deck (n - n + 0) ∘ a.pos = a.pos := by rw [sub_self, add_zero]; exact N29_5Fin.deck_zero_comp _
  have e1 : deck (n - n + 1) ∘ a.pos = (a.translate 1).pos := by rw [sub_self, zero_add]; rfl
  obtain ⟨u, hu, hu1⟩ := H.start_on (.inl rfl) n
  obtain ⟨u', hu', hu1'⟩ := H.start_on (.inr rfl) n
  obtain ⟨v, hv, hv1⟩ := H.finish_on (.inl rfl) n
  obtain ⟨v', hv', hv1'⟩ := H.finish_on (.inr rfl) n
  rw [e0] at hu1 hv1
  rw [e1] at hu1' hv1'
  have uI : ∀ {u}, u ∈ Ico 0 T → u ∈ 𝕀 := fun hu => ⟨hu.1, hu.2.le.trans H.hT.2⟩
  have vI : ∀ {v}, v ∈ Icc U 1 → v ∈ 𝕀 := fun hv => ⟨H.hU.1.trans hv.1, hv.2⟩
  have k1 := vertex H.ho hl (uI hu) (uI hu') (hu1.symm.trans hu1') (hu1 ▸ cl σ₁ ⟨le_rfl, H.tm.h12.le⟩)
  have k2 := vertex H.ho hl (vI hv) (vI hv') (hv1.symm.trans hv1') (hv1 ▸ cl σ₂ ⟨H.tm.h12.le, le_rfl⟩)
  obtain ⟨s, r, Sp⟩ := N77_5Second.exists_span hl.1 ha hl.2.2.1
  rw [Sp.entry, Sp.exit] at k1 k2
  have huv : u < v := hu.2.trans (hT.trans_le hv.1)
  have inj := @N77_5Second.arc_inj a ha
  have hsr := Sp.lt
  have es : u = s := by
    rcases k1 with h | h
    · exact inj (uI hu) Sp.s0 h
    · have h1 := inj (uI hu) Sp.t1 h
      rcases k2 with h' | h'
      · have := inj (vI hv) Sp.s0 h'; linarith
      · have := inj (vI hv) Sp.t1 h'; linarith
  have er : v = r := by
    rcases k2 with h | h
    · have := inj (vI hv) Sp.s0 h; linarith
    · exact inj (vI hv) Sp.t1 h
  subst es er
  refine ⟨by rw [Sp.entry, hu1], by rw [Sp.exit, hv1], ?_⟩
  have h1 : pt (lineArc a.pos T) ∈ closure l.room := by
    refine N77_5Second.openTrace_closure hl.1 .right ?_
    rw [← hl.2.2.2.2.1, (N77_5Second.between_span ha Sp).2]
    exact ⟨_, ⟨T, ⟨hu.2, hT.trans_le hv.1⟩, rfl⟩, rfl⟩
  rw [N77_5Second.arc_mid H.S.mT] at h1
  have h2 := N77_5Second.mem_closure_packed.1 h1
  rw [← H.S.tT, ex_mid H.S.mT]
  have h3 : Continuous fun z => pt (Complex.exp z) := OnePoint.continuous_coe.comp Complex.continuous_exp
  exact map_mem_closure (f := fun z => pt (Complex.exp z)) h3 h2 fun z hz => ⟨_, ⟨z, hz, rfl⟩, rfl⟩

/-- **The chart of the lens, read in the sphere.** -/
theorem chart_ext (ho : orderedLifts a b x) (hl : l.incident a (a.translate 1)) : Extended (lensMap l) half (pt '' l.physical) := by
  obtain ⟨Tr, -, -⟩ := N77_5Second.triple_of ho
  obtain ⟨⟨hU, hmaps, hcont, hbij, -⟩, ⟨w, -, hdom⟩, -⟩ := hl
  have hUg : points l.dom ⊆ gap a (a.translate 1) := by rw [hdom]; exact connectedComponentIn_subset _ _
  have hi := (gap_bij ho).injOn.mono hUg
  have hcl : ∀ z ∈ closure half, l.chart z ∈ closure (packed '' gap a (a.translate 1)) := fun z hz =>
    closure_mono (image_mono hUg) (hbij.mapsTo hz)
  have hc : ContinuousOn (lensMap l) (closure half) :=
    ((N34_3.continuousOn_expPacked_gap (closure (gap a (a.translate 1)))).mono
      (N34_3.closure_packed_gap (N77_5Second.pl Tr.ha) (N77_5Second.pl Tr.hc))).comp hcont hcl
  -- inside
  have val : ∀ z ∈ half, ∃ w ∈ points l.dom, l.chart z = packed w ∧ unpack (l.chart z) = w ∧ lensMap l z = pt (Complex.exp w) := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hmaps hz
    have h1 : unpack (l.chart z) = w := by
      rw [← he]
      exact N34_3.packed_injective (Classical.epsilon_spec (p := fun z => packed z = packed w) ⟨w, rfl⟩)
    exact ⟨w, hw, he.symm, h1, by show expPacked _ = _; rw [← he]; exact N34_3.expPacked_packed_gap w⟩
  have hopn : IsOpen (points l.dom) := l.dom.isOpen
  have hcon : IsConnected (points l.dom) := by
    refine ⟨⟨w, ?_⟩, ?_⟩
    · obtain ⟨p, ⟨z, hz, rfl⟩⟩ := hU.2.1.2.nonempty
      rw [hdom] at hz ⊢
      exact mem_connectedComponentIn (by by_contra h; rw [connectedComponentIn_eq_empty h] at hz; exact hz)
    · rw [hdom]; exact isPreconnected_connectedComponentIn
  refine ⟨⟨hU.1, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, hc.mono subset_closure, ?_⟩, hc⟩
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ hopn)
  · exact (hcon.image _ Complex.continuous_exp.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  · intro z hz
    obtain ⟨w, hw, -, -, h⟩ := val z hz
    exact ⟨_, ⟨w, hw, rfl⟩, h.symm⟩
  · intro z hz z' hz' h
    obtain ⟨w, hw, h1, -, h2⟩ := val z hz
    obtain ⟨w', hw', h1', -, h2'⟩ := val z' hz'
    rw [h2, h2'] at h
    have := hi hw hw' (OnePoint.coe_injective h)
    exact hbij.injOn (subset_closure hz) (subset_closure hz') (by rw [h1, h1', this])
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨z, hz, h⟩ := hU.2.2.1.surjOn (show pt w ∈ onSphere l.dom from ⟨w, hw, rfl⟩)
    obtain ⟨w', -, -, h1, h2⟩ := val z hz
    have : w' = w := h1.symm.trans (OnePoint.coe_injective h)
    exact ⟨z, hz, by rw [h2, this]⟩
  · intro z hz _
    have h1 := hU.2.2.2.2 z hz (OnePoint.coe_ne_infty _)
    refine h1.cexp.congr_of_eventuallyEq ?_
    have hzH : z ∈ H := N6_6.mem_of_pt_mem_half hz
    have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hHo.mem_nhds hzH] with y hy
    obtain ⟨w, -, -, h3, h4⟩ := val (pt y) ⟨y, hy, rfl⟩
    show value (lensMap l (pt y)) = Complex.exp (value (pt (unpack (l.chart (pt y)))))
    rw [h4, h3]; rfl

end IGBlueprint.Lib.N77_5FinPrd.Fgo

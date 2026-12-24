import IGBlueprint.Lib.N11_4TfaFgol

/-! # Node 11.4, the middle comparison with the corrected third gate (copy of `N11_4TffArc`): the arcs

`Sit.arc_in`: an arc of the stroke lies in the common part, but for its start. So it has exactly one lift to each of the two charts and to the core
(`exists_lift`), and these correspond (`Sit.arcs`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4TfaF
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tff

/-- **A curve over which a map is one to one has exactly one lift.** -/
theorem exists_lift {f : SphereMap} (hf : ContinuousOn f (closure half)) {c : Curve} (hc : c.trace ⊆ f '' closure half)
    (hu : ∀ u ∈ closure half, ∀ v ∈ closure half, f u = f v → f u ∈ c.trace → u = v) :
    (c.map (InverseOn f (closure half))).trace ⊆ closure half ∧ (c.map (InverseOn f (closure half))).map f = c ∧
      ∀ w : Curve, w.trace ⊆ closure half → w.map f = c → w = c.map (InverseOn f (closure half)) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hct : IsClosed c.trace := N9_8.isClosed_trace c
  have hcK := hct.isCompact
  set K' : Set Sph := closure half ∩ f ⁻¹' c.trace with hK'
  have hKc : IsCompact K' := (hf.preimage_isClosed_of_isClosed isClosed_closure hct).isCompact
  have hsp : ∀ y ∈ c.trace, InverseOn f (closure half) y ∈ closure half ∧ f (InverseOn f (closure half) y) = y := fun y hy =>
    N14_1.inverseOn_spec (hc hy)
  have him : f '' K' = c.trace := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => hp.2) fun y hy => ?_
    obtain ⟨p, hp, rfl⟩ := hc hy
    exact ⟨p, ⟨hp, hy⟩, rfl⟩
  have hi : InjOn f K' := fun u hu' v hv e => hu u hu'.1 v hv.1 e hu'.2
  have hg : ContinuousOn (InverseOn f (closure half)) c.trace := by
    have h := N14_1.continuousOn_inverseOn hKc (hf.mono inter_subset_left) hi
    rw [him] at h
    refine h.congr fun y hy => ?_
    have h1 := N14_1.inverseOn_spec (f := f) (K := K') (him ▸ hy)
    exact hu _ (hsp y hy).1 _ h1.1.1 ((hsp y hy).2.trans h1.2.symm) ((hsp y hy).2.symm ▸ hy)
  have hm : MapsTo (InverseOn f (closure half)) c.trace (closure half) := fun y hy => (hsp y hy).1
  refine ⟨?_, ?_, fun w hw e => ?_⟩
  · rw [N6_4Fin.trace_map_on hcK Subset.rfl hg]; exact hm.image_subset
  · rw [N17_2Chart.map_map hcK hK Subset.rfl hg hm hf, N17_2Chart.map_congr (f := f ∘ InverseOn f (closure half)) (g := id) Subset.rfl fun y hy => (hsp y hy).2]
    exact N1_1.map_id c
  · have ht : f '' w.trace = c.trace := by rw [← N6_4Fin.trace_map_on hK hw hf, e]
    have hmw : MapsTo f w.trace c.trace := fun p hp => ht ▸ mem_image_of_mem f hp
    have hwc := (N9_8.isClosed_trace w).isCompact
    rw [← e, N17_2Chart.map_map hwc hcK Subset.rfl (hf.mono hw) hmw hg, N17_2Chart.map_congr (g := id) Subset.rfl fun q hq => ?_]
    · exact (N1_1.map_id w).symm
    · have h1 := hsp _ (hmw hq)
      exact hu _ h1.1 _ (hw hq) h1.2 (h1.2.symm ▸ hmw hq)

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B : ℝ}
  {alt : (ℝ × ℝ) × Key → ChordData} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {g₀ : MidChord → Fin 2 → Gate}
  {g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate} {G : (ℝ × ℝ) × Key × Key → ℂ → Sph} {γ : (ℝ × ℝ) × Key → Gate} {x : MidChord}

local notation "d₁" => alt (trim J₀ J₁ κ x)
local notation "Φ₁" => trio (phys (MidChord.key J₀ J₁ κ x)) (G (MidChord.key J₀ J₁ κ x))
local notation "g'" => trio (g₁ (trim J₀ J₁ κ x)) (γ (trim J₀ J₁ κ x))
local notation "Fl" => iUnion fun t => Curve.trace (MidChord.c x t)
local notation "Hu" => hull J₁ κ (MidChord.D₁ x)
local notation "Wi" => window J₁ (MidChord.D₁ x)
local notation "bb" => basePt J₀ J₁ κ phys x
local notation "Va" => part (ChordData.region (MidChord.d x)) Φ₁ bb

namespace Sit

variable {φ : SphereMap} (H : Sit J₀ J₁ κ r₀ r₁ ρ N₀ B₀ N B alt phys g₀ g₁ G γ x) (F : Phi J₀ J₁ κ alt phys g₁ G γ x φ)
  {co : SphereMap} (S : Cor J₀ J₁ κ g₁ γ x co)

local notation "g₀'" => trio (g₀ x) (φ ∘ γ (trim J₀ J₁ κ x))

include H

/-- The gates of the picture miss the arcs. -/
theorem arc_gates {m : Curve} (hm : x.Arc J₀ J₁ κ m) : ∀ i, Disjoint m.trace (Φ₁ i '' withRails) := by
  obtain ⟨U, V, -, -, -, h⟩ := H.first.part
  refine fin3 (fun i => ?_) (H.far.arcs m hm)
  rw [trio_cast]
  exact (h m hm).2.mono_right (subset_iUnion (fun i => phys (x.key J₀ J₁ κ) i '' withRails) i)

theorem arc_open {m : Curve} (hm : x.Arc J₀ J₁ κ m) : m.openTrace ⊆ Va := by
  obtain ⟨U, V, hU, -, -, h⟩ := H.first.part
  have h1 : m.openTrace ⊆ connectedComponentIn (x.d.region \ two Φ₁) bb := by
    rw [two_eq]; exact hU ▸ (h m hm).1
  have hr := N1_2.continuousOn_run m
  have hc : IsPreconnected m.openTrace := isPreconnected_Ioo.image _ (hr.mono Ioo_subset_Icc_self)
  have hs : m.openTrace ⊆ m.trace := image_mono Ioo_subset_Icc_self
  rcases H.pic.arc H.nea_part hc h1 ((H.arc_gates hm 2).mono hs (image_mono trans_sub)) with k | k
  · exact k
  · refine absurd (closure_mono k ?_) H.tip_off
    have h2 : m.run 0 ∈ closure (m.run '' Ioo 0 1) := by
      refine ((hr 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self).mem_closure_image ?_
      rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
    exact (show m.run 0 = x.d.launch from hm.start) ▸ h2

/-- The end of an arc lies in the common part. -/
theorem arc_end {m : Curve} (hm : x.Arc J₀ J₁ κ m) : m.finish ∈ Va := by
  have hr := N1_2.continuousOn_run m
  have h1 : m.finish ∈ closure Va := by
    refine closure_mono (H.arc_open hm) (((hr 1 ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self).mem_closure_image ?_)
    rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  have hd : Continuous (dilation (Real.exp (-(J₁.e.sign * x.height₁ J₁ κ)))) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have h2 : (zoomEnd J₁.e (x.height₁ J₁ κ) m).finish = dilation (Real.exp (-(J₁.e.sign * x.height₁ J₁ κ))) m.finish :=
    (N62_7Fin.exists_clocked (hd.comp_continuousOn hr)).elim fun _ h => h.finish
  have h3 : m.finish ∈ (half \ Fl) ∩ Wi := by
    have h : m.finish ∈ N11_4Tfa.midArea J₁ κ x := by
      refine ⟨(zoomEnd J₁.e (x.height₁ J₁ κ) m).finish, ?_, ?_⟩
      · obtain ⟨z, hz, e⟩ := hm.finish
        exact ⟨z, hz.1, e⟩
      · rw [h2]
        have h := N8_1Fin.dil_cancel (Real.exp_pos (J₁.e.sign * x.height₁ J₁ κ)).ne' m.finish
        rwa [← Real.exp_neg] at h
    exact ⟨⟨N11_4Tfa.mid_half H.E.ok₁ H.a₁ h, fun k => by obtain ⟨t, ht⟩ := mem_iUnion.1 k; exact disjoint_left.1 (H.far.boxOff m hm t) h ht⟩, N11_4Tfa.mid_window H.E.ok₁ H.a₁ h⟩
  have hcl : IsClosed (Fl ∪ x.P.trace) := (isClosed_iUnion_of_finite fun t => N9_8.isClosed_trace (x.c t)).union (N9_8.isClosed_trace x.P)
  have h4 : m.finish ∈ x.d.region := by
    obtain ⟨z, -, e⟩ := H.ok.region
    have h5 : m.finish ∈ closure x.d.region := closure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset) h1
    rw [e] at h5 ⊢
    exact comp_closed (N11_4Tff.half_open.sdiff hcl) h5 ⟨h3.1.1, fun k => k.elim h3.1.2 (H.wi_off (subset_closure h3.1.1) h3.2)⟩
  refine comp_closed (H.pic.o₀.sdiff H.pic.three_closed) h1 ⟨h4, fun k => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 k
  exact disjoint_left.1 (H.arc_gates hm i) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ (image_mono trans_sub hi)

/-- **An arc lies in the common part, but for its start.** -/
theorem arc_in {m : Curve} (hm : x.Arc J₀ J₁ κ m) {p : Sph} (hp : p ∈ m.trace) : p = x.d.launch ∨ p ∈ Va := by
  obtain ⟨t, ht, rfl⟩ := hp
  rcases ht.1.eq_or_lt with h | h
  · exact Or.inl (h ▸ hm.start)
  rcases ht.2.eq_or_lt with h' | h'
  · exact Or.inr (h' ▸ H.arc_end hm)
  · exact Or.inr (H.arc_open hm ⟨t, ⟨h, h'⟩, rfl⟩)

/-- Over an arc the chart of a chord is one to one. -/
theorem one_of {d : ChordData} (hd : d.good) (hg : d.goal ∉ d.region) (hV : Va ⊆ d.region)
    (ht : ∀ u ∈ closure half, d.f u = x.d.launch → u = pt 0) {m : Curve} (hm : x.Arc J₀ J₁ κ m) :
    ∀ u ∈ closure half, ∀ v ∈ closure half, d.f u = d.f v → d.f u ∈ m.trace → u = v := by
  intro u hu v hv e h
  rcases H.arc_in hm h with k | k
  · rw [ht u hu k, ht v hv (e ▸ k)]
  · have h1 : ∀ w ∈ closure half, d.f w ∈ d.region → w ∈ half := fun w hw k' => by_contra fun k => N11_4Tch.bdry_off hd hg hw k k'
    exact chart_inj hd (h1 u hu (hV k)) (h1 v hv (hV (e ▸ k))) e

include F S

/-- **The arcs in the common coordinates.** -/
theorem arcs {m : Curve} (hm : x.Arc J₀ J₁ κ m) : ∃ a : Curve, a.trace ⊆ closure half ∧ a.map (x.d.f ∘ (φ ∘ co)) = m ∧
    m.map (InverseOn x.d.f (closure half)) = a.map (φ ∘ co) ∧ m.map (InverseOn (d₁).f (closure half)) = a.map co ∧
    Disjoint (a.map (φ ∘ co)).trace (⋃ i, g₀' i '' withRails) ∧ Disjoint (a.map co).trace (⋃ i, g' i '' withRails) ∧
    ∀ w : Curve, w.trace ⊆ closure half → w.map x.d.f = m → w = a.map (φ ∘ co) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hV₀ : Va ⊆ x.d.region := (connectedComponentIn_subset _ _).trans sdiff_subset
  have u₀ := H.one_of H.ok.good H.goal₀' hV₀ H.first.tip₀ hm
  have u₁ := H.one_of H.first.good₁ H.goal₁' H.pic.part_right H.first.tip₁ hm
  have cco : ContinuousOn co (closure half) := S.1.1.2
  have mco : MapsTo co (closure half) (closure half) := fun z hz => H.seen₁.2.dom_cl (H.core_dom S hz)
  have cph : ContinuousOn (φ ∘ co) (closure half) := F.cont.comp cco (H.core_dom S)
  have mph : MapsTo (φ ∘ co) (closure half) (closure half) := fun z hz => F.cl (H.core_dom S hz)
  have c₁ := chart_cont H.first.good₁
  have c₀ := chart_cont H.ok.good
  have ecm : EqOn (x.d.f ∘ (φ ∘ co)) ((d₁).f ∘ co) (closure half) := fun z hz => F.eq (H.core_dom S hz)
  have lz : (d₁).f (pt 0) = x.d.launch := H.first.start₁
  have t₀ : m.trace ⊆ x.d.f '' closure half := fun p hp => by
    rcases H.arc_in hm hp with rfl | k
    · exact ⟨pt 0, zero_mem_closure_half, rfl⟩
    · obtain ⟨q, hq, e⟩ := hV₀ k
      exact ⟨q, subset_closure hq, e⟩
  have t₁ : m.trace ⊆ (d₁).f '' closure half := fun p hp => by
    rcases H.arc_in hm hp with rfl | k
    · exact ⟨pt 0, zero_mem_closure_half, lz⟩
    · obtain ⟨q, hq, e⟩ := H.pic.part_right k
      exact ⟨q, subset_closure hq, e⟩
  have t₂ : m.trace ⊆ ((d₁).f ∘ co) '' closure half := fun p hp => by
    rcases H.arc_in hm hp with rfl | k
    · exact ⟨pt 0, zero_mem_closure_half, by show (d₁).f (co (pt 0)) = _; rw [S.1.2.1]; exact lz⟩
    · obtain ⟨q, hq, rfl⟩ := H.pic.part_right k
      have hq' : q ∈ inn d₁ Va := ⟨hq, k⟩
      rw [H.seen₁.1, ← core_img S] at hq'
      obtain ⟨w, hw, rfl⟩ := hq'
      exact ⟨w, subset_closure hw, rfl⟩
  obtain ⟨a1, a2, -⟩ := exists_lift (f := (d₁).f ∘ co) (c₁.comp cco mco) t₂ fun u hu v hv e h =>
    S.2 hu hv (u₁ _ (mco hu) _ (mco hv) e h)
  obtain ⟨-, -, b3⟩ := exists_lift c₀ t₀ u₀
  obtain ⟨-, -, d3⟩ := exists_lift c₁ t₁ u₁
  set a := m.map (InverseOn ((d₁).f ∘ co) (closure half)) with ha
  have tph : (a.map (φ ∘ co)).trace = (φ ∘ co) '' a.trace := N6_4Fin.trace_map_on hK a1 cph
  have tco : (a.map co).trace = co '' a.trace := N6_4Fin.trace_map_on hK a1 cco
  have e1 : a.map (x.d.f ∘ (φ ∘ co)) = m := (N17_2Chart.map_congr a1 ecm).trans a2
  have e2 : (a.map (φ ∘ co)).map x.d.f = m := (N17_2Chart.map_map hK hK a1 cph mph c₀).trans e1
  have e3 : (a.map co).map (d₁).f = m := (N17_2Chart.map_map hK hK a1 cco mco c₁).trans a2
  have s2 : (a.map (φ ∘ co)).trace ⊆ closure half := by rw [tph]; exact (mph.mono_left a1).image_subset
  have s3 : (a.map co).trace ⊆ closure half := by rw [tco]; exact (mco.mono_left a1).image_subset
  have e4 := b3 _ s2 e2
  refine ⟨a, a1, e1, e4.symm, (d3 _ s3 e3).symm, ?_, ?_, fun w hw e => (b3 w hw e).trans e4.symm⟩
  · refine disjoint_left.2 fun p hp k => ?_
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 k
    have h1 : x.d.f (g₀' i z) ∈ m.trace := by
      rw [← e2, N6_4Fin.trace_map_on hK s2 c₀]; exact ⟨_, hp, rfl⟩
    exact disjoint_left.1 (H.arc_gates hm i) h1 ⟨z, hz, (H.place₀ F i hz).symm⟩
  · refine disjoint_left.2 fun p hp k => ?_
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 k
    have h1 : (d₁).f (g' i z) ∈ m.trace := by
      rw [← e3, N6_4Fin.trace_map_on hK s3 c₁]; exact ⟨_, hp, rfl⟩
    exact disjoint_left.1 (H.arc_gates hm i) h1 ⟨z, hz, (H.place₁ i hz).symm⟩

end Sit

end IGBlueprint.Lib.N11_4TfaF

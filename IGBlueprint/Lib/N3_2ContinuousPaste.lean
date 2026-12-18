import IGBlueprint.Lib.N3_2SmallDisk

/-! Continuity at an accumulation point of component intervals.
At most two exceptional disks matter near a point: those crossing
the endpoints of a smaller neighborhood. -/
set_option autoImplicit false
noncomputable section
open Metric Set Filter Topology
namespace IGBlueprint.Lib.N3_2

variable {c : Curve} {y : ℝ → Sph}

theorem interval_exists (hc : Free c) {x : ℝ} (hx : x ∈ unitInterval) (hn : x ∉ contacts c) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = .left ∧ x ∈ Ioo p.first p.last := by
  obtain ⟨a,ha,b,hb,hu,hd⟩ := gap_ends hc hx hn
  obtain ⟨p,hp,hs,hf,hl⟩ := between_contacts hc ha hb (hu.1.trans hu.2) hd
  exact ⟨p,hp,hs,by rwa [hf,hl]⟩

theorem control_one (hc : Free c)
    (hpiece : ∀ p : Pocket, p.ofChord c → p.side = .left → ContinuousOn y (Icc p.first p.last))
    {t : ℝ} {U : Set Sph} (hu : U ∈ 𝓝 (y t)) (a : ℝ) :
    ∀ᶠ x in 𝓝 t, ∀ p : Pocket, p.ofChord c → p.side = .left →
      a ∈ Ioo p.first p.last → x ∈ Icc p.first p.last → y x ∈ U := by
  by_cases h : ∃ p : Pocket, p.ofChord c ∧ p.side = .left ∧ a ∈ Ioo p.first p.last
  swap
  · exact Eventually.of_forall fun _ p hp hs ha => (h ⟨p,hp,hs,ha⟩).elim
  obtain ⟨q,hq,ht,ha⟩ := h
  have hq' : ∀ᶠ x in 𝓝 t, x ∈ Icc q.first q.last → y x ∈ U := by
    by_cases hm : t ∈ Icc q.first q.last
    · exact eventually_nhdsWithin_iff.mp ((hpiece q hq ht t hm).eventually hu)
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with x hx h'
    exact (hx h').elim
  filter_upwards [hq'] with x hx p hp hs hmem
  obtain ⟨hf,hl⟩ := times_of_dom hc hp hq (dom_of_overlap hc hp hs hq ht hmem ha)
  rwa [hf,hl]

theorem continuous_pieces (hc : Free c)
    (he : EqOn y c.run (contacts c))
    (hpiece : ∀ p : Pocket, p.ofChord c → p.side = .left → ContinuousOn y (Icc p.first p.last))
    (himage : ∀ p : Pocket, p.ofChord c → p.side = .left →
      MapsTo y (Icc p.first p.last) (closure (onSphere p.dom))) :
    ContinuousOn y unitInterval := by
  intro t ht
  by_cases hn : t ∈ contacts c
  swap
  · obtain ⟨p,hp,hs,h⟩ := interval_exists hc ht hn
    exact ((hpiece p hp hs).continuousAt (Icc_mem_nhds h.1 h.2)).continuousWithinAt
  intro U hu
  have hu' : U ∈ 𝓝 (c.run t) := he hn ▸ hu
  obtain ⟨δ,hδ,hsmall⟩ := small_disk hc hn hu'
  have hnear : Ioo (t-δ/2) (t+δ/2) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  change ∀ᶠ x in 𝓝[unitInterval] t, y x ∈ U
  rw [eventually_nhdsWithin_iff]
  have hct : ContinuousAt c.run t := (N17_2Window.continuous_run c).continuousAt
  filter_upwards [hnear,hct.preimage_mem_nhds hu',control_one hc hpiece hu (t-δ/2),
      control_one hc hpiece hu (t+δ/2)] with x hx hcx hleft hright hx'
  by_cases hn' : x ∈ contacts c
  · rw [he hn'];exact hcx
  obtain ⟨p,hp,hs,h⟩ := interval_exists hc hx' hn'
  have hm := Ioo_subset_Icc_self h
  by_cases hlo : t-δ < p.first
  · by_cases hhi : p.last < t+δ
    · exact hsmall p hp hs hlo hhi (himage p hp hs hm)
    exact hright p hp hs ⟨h.1.trans hx.2,by linarith⟩ hm
  exact hleft p hp hs ⟨by linarith,hx.1.trans h.2⟩ hm

end IGBlueprint.Lib.N3_2

import IGBlueprint.Lib.N3_2ContinuousPaste

/-! Injectivity reduces to injectivity within a single component.
Points on a common boundary are detected on the holder itself. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open N6_6Region

variable {c : Curve} {y : ℝ → Sph} {p q : Pocket} {x : ℝ}

theorem disks_eq_off_trace (hp : p.ofChord c) (hq : q.ofChord c) {z : Sph}
    (hz : z ∉ c.trace) (hu : z ∈ closure (onSphere p.dom))
    (hv : z ∈ closure (onSphere q.dom)) : p.dom = q.dom := by
  apply SetLike.coe_injective
  apply Set.image_injective.mpr (show Function.Injective pt from OnePoint.coe_injective)
  change onSphere p.dom = onSphere q.dom
  rcases closed_cases hp hu with h|h|⟨t,_,rfl⟩
  · exact region_eq (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq)
      (dom_closed hp) (dom_closed hq) ⟨z,h,dom_closed hq ⟨hv,dom_in hp h⟩⟩
  · obtain ⟨r,_,rfl⟩ := hp.2.2.2.2.2.1 h
    exact region_at (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq)
      (dom_closed hp) (dom_closed hq) hz hu hv
  · exact (hz (N9_8.run_mem_trace _ _)).elim

theorem membership_time (hc : Free c) (he : EqOn y c.run (contacts c))
    (hi : ∀ p : Pocket, p.ofChord c → p.side = .left → InjOn y (Icc p.first p.last))
    (hm : ∀ p : Pocket, p.ofChord c → p.side = .left →
      MapsTo y (Icc p.first p.last) (closure (onSphere p.dom)))
    (hq : q.ofChord c) (ht : q.side = .left) (hx : x ∈ unitInterval)
    (hz : y x ∈ closure (onSphere q.dom)) : x ∈ Icc q.first q.last := by
  by_cases hh : x ∈ contacts c
  · rw [he hh] at hz
    exact (run_mem hq hc.1 hx).mp hz
  obtain ⟨p,hp,hs,hxp⟩ := interval_exists hc hx hh
  have hx' := Ioo_subset_Icc_self hxp
  have hu := hm p hp hs hx'
  suffices h : p.dom = q.dom by
    obtain ⟨e,e'⟩ := times_of_dom hc hp hq h
    rwa [← e,← e']
  by_cases h : y x ∈ c.trace
  swap
  · exact disks_eq_off_trace hp hq h hu hz
  obtain ⟨u,hu',heu⟩ := h
  rw [← heu] at hu hz
  have hup := (run_mem hp hc.1 hu').mp hu
  have huq := (run_mem hq hc.1 hu').mp hz
  have hn : u ∉ contacts c := by
    intro huc
    have e := hi p hp hs hup hx' ((he huc).trans heu)
    exact hh (e ▸ huc)
  have hmem {r : Pocket} (hr : r.ofChord c) (hr' : r.side = .left)
      (hru : u ∈ Icc r.first r.last) : u ∈ Ioo r.first r.last := by
    obtain ⟨ha,hb⟩ := left_contacts hr hr'
    exact ⟨lt_of_le_of_ne hru.1 (fun e => hn (e ▸ ha)),
      lt_of_le_of_ne hru.2 (fun e => hn (e.symm ▸ hb))⟩
  exact dom_of_overlap hc hp hs hq ht (hmem hp hs hup) (hmem hq ht huq)

theorem pieces_inj (hc : Free c) (he : EqOn y c.run (contacts c))
    (hi : ∀ p : Pocket, p.ofChord c → p.side = .left → InjOn y (Icc p.first p.last))
    (hm : ∀ p : Pocket, p.ofChord c → p.side = .left →
      MapsTo y (Icc p.first p.last) (closure (onSphere p.dom))) :
    InjOn y unitInterval := by
  have h {t u : ℝ} (ht : t ∈ unitInterval) (hu : u ∈ unitInterval)
      (e : y t = y u) (hn : t ∉ contacts c) : t = u := by
    obtain ⟨p,hp,hs,h⟩ := interval_exists hc ht hn
    have ht' := Ioo_subset_Icc_self h
    exact hi p hp hs ht' (membership_time hc he hi hm hp hs hu (e ▸ hm p hp hs ht')) e
  intro t ht u hu e
  by_cases ht' : t ∈ contacts c
  · by_cases hu' : u ∈ contacts c
    · exact hc.1 ht hu ((he ht').symm.trans (e.trans (he hu')))
    · exact (h hu ht e.symm hu').symm
  · exact h ht hu e ht'

end IGBlueprint.Lib.N3_2

import IGBlueprint.Lib.N64_5FinImg

/-!
# Node 64.5: the image of a band in the half-plane (the walks)

`push_cut`: the image of the band of `N64_5FinHac` under a chart is a band with a connected complement.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff edge_times edge_free across_sub open_sub contact_of contact_on disk_closed across_open strip_after outside_near real_cl)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of of_rim band_closed)
open IGBlueprint.Lib.N38_1Fin (frontier_strip)

local notation "I" => unitInterval

/-- The band of the plane theorem: the last disk ends at the end of the walks. -/
structure Lid (σ : Side) (P : BankPair) (l' o : ℝ) (D : Chamber) : Prop where
  weak : Weak P
  closed : IsClosed P.closed
  conn : IsPreconnected P.closedᶜ
  hl : l' ∈ Ico (0 : ℝ) 1
  ho : o ∈ Ico (0 : ℝ) 1
  meet : (P σ).run l' = (P σ.opp).run o
  disk : D ∈ P.disks
  leave : D.leave = (P σ).run l'
  enter : D.enter = (P σ).run 1
  edgeS : (P.across D σ).openTrace = (P σ).run '' Ioo l' 1
  edgeO : (P.across D σ.opp).openTrace = (P σ.opp).run '' Ioo o 1

variable {F : SphereMap} {U : Region} {x y p : Sph} {σ : Side} {C P : BankPair} {l' o : ℝ} {D : Chamber}

/-- **The image of the band.** -/
theorem push_cut (hc : Cut σ C l' o D) (hF : StripChart F U x y) (hp : p ∉ closure U) (hpU : pole ∉ U) (hh : C.closed ⊆ closure half)
    (hconn : IsPreconnected C.closedᶜ) (h0 : ∀ s, (C s).start = pt 0) (h1 : ∀ s, (C s).finish = pole) {χ : Side → ℝ → ℝ}
    (T : ∀ s, Trk F (C s) 0 1 (P s) 0 1 (χ s)) :
    Lid σ P (χ σ l') (χ σ.opp o) (D.image F) ∧ P.closed = F '' C.closed ∧ P.contacts = F '' C.contacts := by
  have hC := hc.weak
  have hco : ContinuousOn F (closure half) := hF.1.1.2
  have hin : InjOn F (closure half) := hF.2
  have hcf : ∀ z, pt z ∈ half → F (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord F) z := fun z hz => by
    have h2 : F (pt z) ≠ pole := fun e => hpU (e ▸ hF.1.1.1.2.2.1.mapsTo hz)
    exact ⟨h2, hF.1.1.1.2.2.2.2 z hz h2⟩
  have hw : ∀ s, (C s).trace ⊆ closure half := fun s z hz => hh (Or.inr (rim_of hz))
  have hstrip : ∀ B ∈ C.disks, ∀ f, StripChart f B.U B.leave B.enter → StripChart (F ∘ f) (F '' B.U) (F B.leave) (F B.enter) := fun B hB f hf => by
    have hcl : closure B.U ⊆ closure half := closure_mono (hc.half B hB)
    exact strip_after hf (fun h2 => pole_not_half (hc.half B hB h2)) (hco.mono hcl) (hin.mono hcl) fun z hz => hcf z (hc.half B hB hz)
  have tr : ∀ s, (P s).trace = F '' (C s).trace := fun s => (T s).imageC
  have hs : ∀ s, (P s).Simple := fun s t ht t' ht' e => by
    obtain ⟨r, hr, rfl⟩ := (T s).surj ht
    obtain ⟨r', hr', rfl⟩ := (T s).surj ht'
    rw [(T s).run _ hr, (T s).run _ hr'] at e
    rw [hC.simple s hr hr' (hin (hw s (run_mem _ hr)) (hw s (run_mem _ hr')) e)]
  have hcon : P.contacts = F '' C.contacts := by
    show (P .left).trace ∩ (P .right).trace = _
    rw [tr, tr, ← hin.image_inter (hw _) (hw _)]; rfl
  have hci : ∀ {s : Side} {t : ℝ}, t ∈ I → ((P s).run (χ s t) ∈ P.contacts ↔ (C s).run t ∈ C.contacts) := fun {s t} ht => by
    rw [(T s).run t ht, hcon]
    constructor
    · rintro ⟨w, hw', e⟩
      exact hin (hw .left hw'.1) (hw s (run_mem _ ht)) e ▸ hw'
    · exact fun h2 => ⟨_, h2, rfl⟩
  have hst : ∀ s, (P s).start = F (pt 0) := fun s => (T s).runL.trans (congrArg F (h0 s))
  have hfi : ∀ s, (P s).finish = F pole := fun s => (T s).runR.trans (congrArg F (h1 s))
  have hord : ∀ x ∈ P.contacts, ∀ y ∈ P.contacts, (P .left).precedes x y ↔ (P .right).precedes x y := by
    refine order_of σ hs fun t ht t' ht' u hu u' hu' e e' htt => ?_
    have c1 : (P σ).run t ∈ P.contacts := (con_iff σ _).2 ⟨run_mem _ ht, e ▸ run_mem _ hu⟩
    have c2 : (P σ).run t' ∈ P.contacts := (con_iff σ _).2 ⟨run_mem _ ht', e' ▸ run_mem _ hu'⟩
    obtain ⟨a, ha, rfl⟩ := (T σ).surj ht
    obtain ⟨a', ha', rfl⟩ := (T σ).surj ht'
    obtain ⟨b, hb, rfl⟩ := (T σ.opp).surj hu
    obtain ⟨b', hb', rfl⟩ := (T σ.opp).surj hu'
    rw [hci ha] at c1
    rw [hci ha'] at c2
    rw [(T _).run _ ha, (T _).run _ hb] at e
    rw [(T _).run _ ha', (T _).run _ hb'] at e'
    have e2 := hin (hw _ (run_mem _ ha)) (hw _ (run_mem _ hb)) e
    have e2' := hin (hw _ (run_mem _ ha')) (hw _ (run_mem _ hb')) e'
    have haa := ((T σ).lt_iff ha ha').1 htt
    have p1 := hC.side c1 c2 (r := σ.opp) ((prec_iff (hC.simple σ) ha ha').2 haa.le)
    rw [e2, e2', prec_iff (hC.simple _) hb hb'] at p1
    refine ((T σ.opp).lt_iff hb hb').2 (p1.lt_of_ne fun e3 => haa.ne (hC.simple σ ha ha' ?_))
    rw [e2, e2', e3]
  have hmove : ∀ B ∈ C.disks, B.image F ∈ P.disks ∧ ∀ s, (P.across (B.image F) s).openTrace = F '' (C.across B s).openTrace := fun B hB =>
    disk_move' hC.simple hs hB (fun s => ⟨0, 1, 0, 1, _, T s, contact_on s hB.2.1, contact_on s hB.1⟩) (hstrip B hB)
  obtain ⟨hweak, hdd⟩ := weak_mk ((fun B => B.image F) '' C.disks) hs (fun s => (hst s).trans (hst _).symm) (fun s => (hfi s).trans (hfi _).symm) hord
    (fun s l hl e he hle => by
      obtain ⟨a, ha, rfl⟩ := (T s).surj hl
      obtain ⟨b, hb, rfl⟩ := (T s).surj he
      obtain ⟨t, ht, hn⟩ := hC.free s a ha b hb (((T s).lt_iff ha hb).1 hle)
      have htI : t ∈ I := ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩
      exact ⟨χ s t, ⟨((T s).lt_iff ha htI).2 ht.1, ((T s).lt_iff htI hb).2 ht.2⟩, fun h2 => hn ((hci htI).1 h2)⟩)
    (by rintro _ ⟨B, hB, rfl⟩; exact (hmove B hB).1)
    (fun s t ht hn => by
      obtain ⟨a, ha, rfl⟩ := (T s).surj ht
      obtain ⟨B, hB, hm⟩ := hC.edge s a ha fun h2 => hn ((hci ha).2 h2)
      exact ⟨_, ⟨B, hB, rfl⟩, by rw [(hmove B hB).2, (T s).run _ ha]; exact ⟨_, hm, rfl⟩⟩)
    (by
      rintro _ ⟨B, hB, rfl⟩
      have hf : ∀ w ∈ frontier half, F w ∉ (B.image F).U := by
        rintro w hw' ⟨v, hv, e⟩
        have h2 := hin (subset_closure (hc.half B hB hv)) (frontier_subset_closure hw') e
        rw [N1_1.isOpen_half.frontier_eq] at hw'
        exact hw'.2 (h2 ▸ hc.half B hB hv)
      rw [hst, hfi]
      exact ⟨hf _ (N7_3Fin.realPt_zero ▸ N47_2Fin.realPt_front 0),
        hf _ (by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N17_2Chart.pole_mem, pole_not_half⟩)⟩)
  have hclos : P.closed = F '' C.closed := by
    show (⋃ B ∈ P.disks, (B.U : Set Sph)) ∪ ((P .left).trace ∪ (P .right).trace) = F '' ((⋃ B ∈ C.disks, (B.U : Set Sph)) ∪ ((C .left).trace ∪ (C .right).trace))
    rw [image_union, image_union, ← tr, ← tr, hdd]
    congr 1
    ext w
    simp only [mem_iUnion, exists_prop, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨B, hB, v, hv, rfl⟩; exact ⟨v, ⟨B, hB, hv⟩, rfl⟩
    · rintro ⟨v, ⟨B, hB, hv⟩, rfl⟩; exact ⟨B, hB, v, hv, rfl⟩
  have hlI : l' ∈ I := ⟨hc.hl.1, hc.hl.2.le⟩
  have hoI : o ∈ I := ⟨hc.ho.1, hc.ho.2.le⟩
  have hedge : ∀ s, ∀ r ∈ I, r < 1 → (C.across D s).openTrace = (C s).run '' Ioo r 1 →
      (P.across (D.image F) s).openTrace = (P s).run '' Ioo (χ s r) 1 := fun s r hr hr1 e => by
    have h2 := ((T s).sub hr mem1 hr1).image
    rw [(T s).right] at h2
    rw [(hmove D hc.disk).2, e, h2]
  have h2 : ∀ s, ∀ r ∈ I, r < 1 → χ s r ∈ Ico (0 : ℝ) 1 := fun s r hr hr1 =>
    ⟨((T s).mem hr).1, by have := (T s).mono hr mem1 hr1; rwa [(T s).right] at this⟩
  refine ⟨⟨hweak, band_closed P, ?_, h2 _ _ hlI hc.hl.2, h2 _ _ hoI hc.ho.2, ?_, (hmove D hc.disk).1, ?_, ?_, hedge _ _ hlI hc.hl.2 hc.edgeS,
    hedge _ _ hoI hc.ho.2 hc.edgeO⟩, hclos, hcon⟩
  · rw [hclos]
    exact image_conn hF hp (band_closed C) hh (Or.inr (rim_of (s := .left) (h1 .left ▸ run_mem _ mem1))) hconn
  · rw [(T _).run _ hlI, (T _).run _ hoI, hc.meet]
  · rw [(T _).run _ hlI, ← hc.leave]; rfl
  · show F D.enter = _
    rw [hc.enter]; exact (hfi σ).symm

end IGBlueprint.Lib.N64_5Fin

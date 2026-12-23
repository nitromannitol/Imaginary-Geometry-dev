import IGBlueprint.Lib.N64_5FinRes
import IGBlueprint.Lib.N72_3FinDefs

/-!
# Node 72.3: the image of a band

`push_band`: a chart which is one-to-one on the closed half-plane takes a band in the closed half-plane to a band; the disks, the closed band and the contacts of
the image are the images. (The proof of `N64_5Fin.push_cut` without its assumptions on the ends.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff contact_of contact_on disk_closed)
open IGBlueprint.Lib.N57_2Fin (rim_of band_closed)
open IGBlueprint.Lib.N64_5Fin
open IGBlueprint.Lib.N47_2Fin (strip_after)

local notation "I" => unitInterval

variable {F : SphereMap} {U : Region} {x y : Sph} {C P : BankPair}

theorem push_band (hC : Weak C) (hd : ∀ B ∈ C.disks, B.U ⊆ half) (hF : StripChart F U x y) (hpU : pole ∉ U) (hh : C.closed ⊆ closure half)
    {χ : Side → ℝ → ℝ} (T : ∀ s, Trk F (C s) 0 1 (P s) 0 1 (χ s)) :
    Weak P ∧ P.disks = (fun B => B.image F) '' C.disks ∧ P.closed = F '' C.closed ∧ P.contacts = F '' C.contacts ∧
      ∀ B ∈ C.disks, ∀ s, (P.across (B.image F) s).openTrace = F '' (C.across B s).openTrace := by
  have hco : ContinuousOn F (closure half) := hF.1.1.2
  have hin : InjOn F (closure half) := hF.2
  have hcf : ∀ z, pt z ∈ half → F (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord F) z := fun z hz => by
    have h2 : F (pt z) ≠ pole := fun e => hpU (e ▸ hF.1.1.1.2.2.1.mapsTo hz)
    exact ⟨h2, hF.1.1.1.2.2.2.2 z hz h2⟩
  have hw : ∀ s, (C s).trace ⊆ closure half := fun s z hz => hh (Or.inr (rim_of hz))
  have hstrip : ∀ B ∈ C.disks, ∀ f, StripChart f B.U B.leave B.enter → StripChart (F ∘ f) (F '' B.U) (F B.leave) (F B.enter) := fun B hB f hf => by
    have hcl : closure B.U ⊆ closure half := closure_mono (hd B hB)
    exact strip_after hf (fun h2 => pole_not_half (hd B hB h2)) (hco.mono hcl) (hin.mono hcl) fun z hz => hcf z (hd B hB hz)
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
  have hst : ∀ s, (P s).start = F ((C .left).run 0) := fun s => (T s).runL.trans (congrArg F (hC.start s))
  have hfi : ∀ s, (P s).finish = F ((C .left).run 1) := fun s => (T s).runR.trans (congrArg F (hC.finish s))
  have hord : ∀ x ∈ P.contacts, ∀ y ∈ P.contacts, (P .left).precedes x y ↔ (P .right).precedes x y := by
    refine order_of .left hs fun t ht t' ht' u hu u' hu' e e' htt => ?_
    change (P .left).run t = (P .right).run u at e
    change (P .left).run t' = (P .right).run u' at e'
    have c1 : (P Side.left).run t ∈ P.contacts := (con_iff Side.left _).2 ⟨run_mem _ ht, e ▸ run_mem _ hu⟩
    have c2 : (P Side.left).run t' ∈ P.contacts := (con_iff Side.left _).2 ⟨run_mem _ ht', e' ▸ run_mem _ hu'⟩
    obtain ⟨a, ha, rfl⟩ := (T Side.left).surj ht
    obtain ⟨a', ha', rfl⟩ := (T Side.left).surj ht'
    obtain ⟨b, hb, rfl⟩ := (T Side.right).surj hu
    obtain ⟨b', hb', rfl⟩ := (T Side.right).surj hu'
    rw [hci ha] at c1
    rw [hci ha'] at c2
    rw [(T _).run _ ha, (T _).run _ hb] at e
    rw [(T _).run _ ha', (T _).run _ hb'] at e'
    have e2 := hin (hw _ (run_mem _ ha)) (hw _ (run_mem _ hb)) e
    have e2' := hin (hw _ (run_mem _ ha')) (hw _ (run_mem _ hb')) e'
    have haa := ((T Side.left).lt_iff ha ha').1 htt
    have p1 := hC.side c1 c2 (r := Side.right) ((prec_iff (hC.simple Side.left) ha ha').2 haa.le)
    rw [e2, e2', prec_iff (hC.simple _) hb hb'] at p1
    refine ((T Side.right).lt_iff hb hb').2 (p1.lt_of_ne fun e3 => haa.ne (hC.simple Side.left ha ha' ?_))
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
      have hf : ∀ s, ∀ t ∈ I, (C s).run t ∉ B.U → F ((C s).run t) ∉ (B.image F).U := by
        rintro s t ht hw' ⟨v, hv, e⟩
        exact hw' (hin (subset_closure (hd B hB hv)) (hw s (run_mem _ ht)) e ▸ hv)
      rw [hst, hfi]
      exact ⟨hf .left 0 mem0 (hC.off B hB).1, hf .left 1 mem1 (hC.off B hB).2⟩)
  have hclos : P.closed = F '' C.closed := by
    show (⋃ B ∈ P.disks, (B.U : Set Sph)) ∪ ((P .left).trace ∪ (P .right).trace) = F '' ((⋃ B ∈ C.disks, (B.U : Set Sph)) ∪ ((C .left).trace ∪ (C .right).trace))
    rw [image_union, image_union, ← tr, ← tr, hdd]
    congr 1
    ext w
    simp only [mem_iUnion, exists_prop, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨B, hB, v, hv, rfl⟩; exact ⟨v, ⟨B, hB, hv⟩, rfl⟩
    · rintro ⟨v, ⟨B, hB, hv⟩, rfl⟩; exact ⟨B, hB, v, hv, rfl⟩
  exact ⟨hweak, hdd, hclos, hcon, fun B hB => (hmove B hB).2⟩

end IGBlueprint.Lib.N72_3Fin

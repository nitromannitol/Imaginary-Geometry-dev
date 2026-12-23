import IGBlueprint.Lib.N64_5FinHal

/-!
# Node 64.5: a band in the half-plane with one walk replaced by a ray (the band)

`Dome.cut`: the pair `C` of `N64_5FinHal` has the properties of `Weak`, its disks are the disks of `A` before the last contact and the new region, its closed band
contains the one of `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff edge_times edge_free edge_unique across_sub open_sub contact_of contact_on disk_ne disk_closed front_rim across_open region_eq)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of band_closed south_out)

local notation "I" => unitInterval

variable {Z Z' : BankPair} {B D : Chamber} {F f g : SphereMap} {s s' σ : Side} {x : Sph} {c : Curve} {U W : Region}

/-- **The side of a common piece of two banks**, in the clock of one walk. -/
theorem side_part (hc : c.Simple) {l e l' e' u v : ℝ} (hl : l ∈ I) (he : e ∈ I) (hl' : l' ∈ I) (he' : e' ∈ I)
    (hf : StripChart f U (c.run l) (c.run e)) (hfb : bank f s = c.run '' Ioo l e) (hg : StripChart g W (c.run l') (c.run e'))
    (hgb : bank g s' = c.run '' Ioo l' e') (hUW : U ⊆ W) (hp : pole ∉ W) (huv : u < v) (h1 : l < u) (h2 : v < e) (h1' : l' < u) (h2' : v < e') : s = s' := by
  have hle : l < e := h1.trans (huv.trans h2)
  have hle' : l' < e' := h1'.trans (huv.trans h2')
  obtain ⟨ψ, P⟩ := Trk.of_part hc hl he hle
  obtain ⟨ψ', P'⟩ := Trk.of_part hc hl' he' hle'
  have o1 : (c.part l e).openTrace = c.run '' Ioo l e := by have := P.image; rwa [image_id] at this
  have o2 : (c.part l' e').openTrace = c.run '' Ioo l' e' := by have := P'.image; rwa [image_id] at this
  have Q := P.sub (x := u) (y := v) ⟨h1.le, (huv.trans h2).le⟩ ⟨(h1.trans huv).le, h2.le⟩ huv
  have Q' := P'.sub (x := u) (y := v) ⟨h1'.le, (huv.trans h2').le⟩ ⟨(h1'.trans huv).le, h2'.le⟩ huv
  obtain ⟨ρ, T⟩ := Q.inv
  exact side_agree (N4_5B.simple_part hc hl.1 hle he.2) (N4_5B.simple_part hc hl'.1 hle' he'.2)
    (by rw [N60_4Fin.part_start, N60_4Fin.part_finish]; exact hf) (hfb.trans o1.symm)
    (by rw [N60_4Fin.part_start, N60_4Fin.part_finish]; exact hg) (hgb.trans o2.symm) hUW hp (T.comp Q')
    (P.mapsO ⟨h1, huv.trans h2⟩).1 (P.mapsO ⟨h1.trans huv, h2⟩).2 (P'.mapsO ⟨h1', huv.trans h2'⟩).1 (P'.mapsO ⟨h1'.trans huv, h2'⟩).2

theorem disk_new' (hs : ∀ s, (Z s).Simple) (hf : StripChart f D.U D.leave D.enter)
    (h : ∀ s, ∃ l ∈ I, ∃ e ∈ I, l < e ∧ (Z s).run l = D.leave ∧ (Z s).run e = D.enter ∧ bank f s = (Z s).run '' Ioo l e) :
    D ∈ Z.disks ∧ ∀ s, (Z.across D s).openTrace = bank f s := by
  choose l hl e he hle h1 h2 hb using h
  obtain ⟨h3, h4⟩ := disk_new hs hl he hle h1 h2 hf hb
  exact ⟨h3, fun s => (h4 s).trans (hb s).symm⟩

theorem disk_move' (hs : ∀ s, (Z s).Simple) (hs' : ∀ s, (Z' s).Simple) (hB : B ∈ Z.disks)
    (T : ∀ s, ∃ u v u' v' χ, Trk F (Z s) u v (Z' s) u' v' χ ∧ (∃ t ∈ Icc u v, (Z s).run t = B.leave) ∧ ∃ t ∈ Icc u v, (Z s).run t = B.enter)
    (hF : ∀ f, StripChart f B.U B.leave B.enter → StripChart (F ∘ f) (F '' B.U) (F B.leave) (F B.enter)) :
    B.image F ∈ Z'.disks ∧ ∀ s, (Z'.across (B.image F) s).openTrace = F '' (Z.across B s).openTrace := by
  choose u v u' v' χ T h1 h2 using T
  exact disk_move hs hs' hB T (fun s => ⟨h1 s, h2 s⟩) hF

/-- The disk is before the contact `x`, or after it. -/
def Near (Z : BankPair) (B : Chamber) (x : Sph) : Prop := ∀ s, ∀ π ∈ I, (Z s).run π = x →
  (∃ t ∈ Icc 0 π, (Z s).run t = B.leave) ∧ ∃ t ∈ Icc 0 π, (Z s).run t = B.enter
def Far (Z : BankPair) (B : Chamber) (x : Sph) : Prop := ∀ s, ∀ π ∈ I, (Z s).run π = x →
  (∃ t ∈ Icc π 1, (Z s).run t = B.leave) ∧ ∃ t ∈ Icc π 1, (Z s).run t = B.enter

theorem near_or (h : Weak Z) (hB : B ∈ Z.disks) (hx : x ∈ Z.contacts) : Near Z B x ∨ Far Z B x := by
  have h1 : ∀ s, ∃ t ∈ I, (Z s).run t = x := fun s => contact_on s hx
  choose π hπ e using h1
  have h2 : ∀ s, ∀ p ∈ I, (Z s).run p = x → p = π s := fun s p hp hp' => h.simple s hp (hπ s) (hp'.trans (e s).symm)
  exact (disk_side h hB hπ e).imp (fun h3 s p hp hp' => h2 s p hp hp' ▸ h3 s) fun h3 s p hp hp' => h2 s p hp hp' ▸ h3 s

/-- The edge of a disk which contains the point at the time `t`. -/
theorem edge_time (h : Weak Z) (hB : B ∈ Z.disks) {t : ℝ} (ht : t ∈ I) (hm : (Z s).run t ∈ (Z.across B s).openTrace) :
    ∃ l ∈ I, ∃ e ∈ I, l < t ∧ t < e ∧ (Z s).run l = B.leave ∧ (Z s).run e = B.enter ∧ (Z.across B s).openTrace = (Z s).run '' Ioo l e := by
  obtain ⟨l, hl, e, he, -, e1, e2, e3⟩ := edge_times (h.simple s) hB
  rw [e3] at hm
  have := (mem_run_Ioo (h.simple s) hl he ht).1 hm
  exact ⟨l, hl, e, he, this.1, this.2, e1, e2, e3⟩

/-- A disk whose edge has a point before `x` is before `x`. -/
theorem near_of (h : Weak Z) (hB : B ∈ Z.disks) (hx : x ∈ Z.contacts) {t π : ℝ} (ht : t ∈ I) (hπ : π ∈ I) (e : (Z s).run π = x)
    (hm : (Z s).run t ∈ (Z.across B s).openTrace) (htp : t < π) : Near Z B x := by
  refine (near_or h hB hx).resolve_right fun h1 => ?_
  obtain ⟨⟨r, hr, e1⟩, -⟩ := h1 s π hπ e
  obtain ⟨l, hl, -, -, h2, -, e2, -⟩ := edge_time h hB ht hm
  have := h.simple s hl ⟨hπ.1.trans hr.1, hr.2⟩ (e2.trans e1.symm)
  linarith [hr.1]

theorem far_of (h : Weak Z) (hB : B ∈ Z.disks) (hx : x ∈ Z.contacts) {t π : ℝ} (ht : t ∈ I) (hπ : π ∈ I) (e : (Z s).run π = x)
    (hm : (Z s).run t ∈ (Z.across B s).openTrace) (htp : π < t) : Far Z B x := by
  refine (near_or h hB hx).resolve_left fun h1 => ?_
  obtain ⟨-, r, hr, e1⟩ := h1 s π hπ e
  obtain ⟨-, -, e', he', -, h2, -, e2, -⟩ := edge_time h hB ht hm
  have := h.simple s he' ⟨hr.1, hr.2.trans hπ.2⟩ (e2.trans e1.symm)
  linarith [hr.2]

/-- The identity takes charts to charts. -/
theorem id_strip : ∀ f, StripChart f B.U B.leave B.enter → StripChart (id ∘ f) (id '' B.U) (id B.leave) (id B.enter) := fun f hf => by
  rw [image_id]; exact hf

/-- A band whose last disk ends at infinity. -/
structure Cut (σ : Side) (C : BankPair) (l' o : ℝ) (D : Chamber) : Prop where
  weak : Weak C
  hl : l' ∈ Ico (0 : ℝ) 1
  ho : o ∈ Ico (0 : ℝ) 1
  meet : (C σ).run l' = (C σ.opp).run o
  disk : D ∈ C.disks
  leave : D.leave = (C σ).run l'
  enter : D.enter = pole
  edgeS : (C.across D σ).openTrace = (C σ).run '' Ioo l' 1
  edgeO : (C.across D σ.opp).openTrace = (C σ.opp).run '' Ioo o 1
  half : ∀ B ∈ C.disks, B.U ⊆ half

namespace Dome

variable {A C : BankPair} {R : Curve} {r₀ τ m : ℝ} {χ₁ χ₂ : ℝ → ℝ} (h : Dome σ A C R r₀ τ m χ₁ χ₂)
include h

theorem trackS : Trk id (A σ) 0 τ (C σ) 0 m χ₁ := h.t1
theorem trackO : Trk id (A σ.opp) 0 1 (C σ.opp) 0 1 id := by
  rw [h.eqO]
  exact ⟨zero_lt_one, mem0, mem1, mem0, mem1, continuousOn_id, strictMonoOn_id, rfl, rfl, fun _ _ => rfl⟩

theorem con_sub : C.contacts ⊆ A.contacts := by
  intro x hx
  obtain ⟨⟨t, ht, rfl⟩, hO⟩ := (con_iff σ x).1 hx
  rcases h.times ht with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [h.runA hr]; exact (h.con_old hr).1 hx
  · have := (h.con_ray hr).1 hx
    subst this
    rw [h.runR hr]
    have := h.weak.finish_con (s := σ)
    rw [h.fi] at this
    exact (show R.run 1 = pole from h.r1).symm ▸ this

theorem cut {l o : ℝ} {U V : Region} {f : SphereMap} (r : Region' σ A C l o (χ₁ l) U V f) (hl : l ∈ Ico 0 τ) (hlc : (A σ).run l ∈ A.contacts)
    (freeS : ∀ t ∈ Ioo (χ₁ l) 1, (C σ).run t ∉ C.contacts) :
    Cut σ C (χ₁ l) o ⟨U, pole, (C σ).run (χ₁ l)⟩ ∧ ∀ B ∈ A.disks, Near A B ((A σ).run l) → B ∈ C.disks := by
  have hlI : l ∈ Icc 0 τ := ⟨hl.1, hl.2.le⟩
  have hs := h.simpleC
  have sA := h.weak.simple
  have hoI : o ∈ I := ⟨r.ho.1, r.ho.2.le⟩
  have hl'I : χ₁ l ∈ I := h.t1.mem hlI
  have endC : ∀ s, (C s).run 1 = pole := both σ (by
    have := h.runR h.t2.mR
    rw [h.t2.right] at this; exact this.trans h.r1) (by rw [h.runO]; exact h.fi _)
  have startC : ∀ s, (C s).run 0 = pt 0 := both σ (by
    have := h.runA h.t1.mL
    rw [h.t1.left] at this; exact this.trans (h.st _)) (by rw [h.runO]; exact h.st _)
  have eo : (A σ.opp).run o = (A σ).run l := by rw [← h.runO, ← r.meet, h.runA hlI]
  set D : Chamber := ⟨U, pole, (C σ).run (χ₁ l)⟩ with hD
  obtain ⟨hDd, hDe⟩ := disk_new' (D := D) (f := f) hs r.chart (both σ ⟨_, hl'I, 1, mem1, r.hl.2, rfl, endC _, r.bankS⟩
    ⟨o, hoI, 1, mem1, r.ho.2, r.meet.symm, endC _, r.bankO⟩)
  have move : ∀ B ∈ A.disks, Near A B ((A σ).run l) → B ∈ C.disks ∧ ∀ s, (C.across B s).openTrace = (A.across B s).openTrace := fun B hB hn => by
    have := disk_move' (F := id) sA hs hB (both σ ?_ ?_) id_strip
    · simpa only [image_id', image_id] using this
    · obtain ⟨⟨t, ht, e⟩, t', ht', e'⟩ := hn σ l (h.tau_mem hlI) rfl
      exact ⟨0, τ, _, _, _, h.trackS, ⟨t, ⟨ht.1, ht.2.trans hl.2.le⟩, e⟩, t', ⟨ht'.1, ht'.2.trans hl.2.le⟩, e'⟩
    · obtain ⟨⟨t, ht, e⟩, t', ht', e'⟩ := hn σ.opp o hoI eo
      exact ⟨0, 1, _, _, _, h.trackO, ⟨t, ⟨ht.1, ht.2.trans r.ho.2.le⟩, e⟩, t', ⟨ht'.1, ht'.2.trans r.ho.2.le⟩, e'⟩
  have hord : ∀ x ∈ C.contacts, ∀ y ∈ C.contacts, (C .left).precedes x y ↔ (C .right).precedes x y := by
    refine order_of σ hs fun t ht t' ht' u hu u' hu' e e' htt => ?_
    have c1 : (C σ).run t ∈ C.contacts := (con_iff σ _).2 ⟨run_mem _ ht, e ▸ run_mem _ hu⟩
    have c2 : (C σ).run t' ∈ C.contacts := (con_iff σ _).2 ⟨run_mem _ ht', e' ▸ run_mem _ hu'⟩
    rcases h.times ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rcases h.times ht' with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · have c1' := (h.con_old ha).1 c1
        have c2' := (h.con_old hb).1 c2
        have hab : a < b := (h.t1.lt_iff ha hb).1 htt
        have p1 := h.weak.side c1' c2' (r := σ.opp) ((prec_iff (sA σ) (h.tau_mem ha) (h.tau_mem hb)).2 hab.le)
        rw [h.runA ha, h.runO] at e
        rw [h.runA hb, h.runO] at e'
        rw [e, e', prec_iff (sA _) hu hu'] at p1
        refine p1.lt_of_ne fun e1 => hab.ne (sA σ (h.tau_mem ha) (h.tau_mem hb) ?_)
        rw [e, e', e1]
      · have hb1 := (h.con_ray hb).1 c2
        subst hb1
        rw [h.t2.right, endC] at e'
        have h1 : u' = 1 := hs _ hu' mem1 (e'.symm.trans (endC _).symm)
        rw [h1]
        refine hu.2.lt_of_ne fun e1 => ?_
        rw [e1, endC, ← endC σ] at e
        exact htt.ne ((hs σ ht mem1 e).trans h.t2.right.symm)
    · have ha1 := (h.con_ray ha).1 c1
      subst ha1
      rw [h.t2.right] at htt
      exact absurd ht'.2 (not_le.2 htt)
  have hfree : ∀ s, ∀ a ∈ I, ∀ e ∈ I, a < e → ∃ t ∈ Ioo a e, (C s).run t ∉ C.contacts := by
    refine both σ (fun a ha e he hae => ?_) fun a ha e he hae => ?_
    · rcases lt_or_ge a (χ₁ l) with h1 | h1
      · obtain ⟨a', ha', rfl⟩ := h.t1.surj ⟨ha.1, h1.le.trans (h.t1.maps hlI).2⟩
        have hal : a' < l := (h.t1.lt_iff ha' hlI).1 h1
        have h2 : ∃ e' ∈ Icc 0 τ, a' < e' ∧ χ₁ e' ≤ e := by
          rcases le_total e (χ₁ l) with h3 | h3
          · obtain ⟨e', he', rfl⟩ := h.t1.surj ⟨he.1, h3.trans (h.t1.maps hlI).2⟩
            exact ⟨e', he', (h.t1.lt_iff ha' he').1 hae, le_rfl⟩
          · exact ⟨l, hlI, hal, h3⟩
        obtain ⟨e', he', h3, h4⟩ := h2
        obtain ⟨t, ht, hn⟩ := h.weak.free σ a' (h.tau_mem ha') e' (h.tau_mem he') h3
        have htI : t ∈ Icc 0 τ := ⟨ha'.1.trans ht.1.le, ht.2.le.trans he'.2⟩
        exact ⟨χ₁ t, ⟨h.t1.mono ha' htI ht.1, (h.t1.mono htI he' ht.2).trans_le h4⟩, fun h5 => hn ((h.con_old htI).1 h5)⟩
      · exact ⟨(a + e) / 2, ⟨by linarith, by linarith⟩, freeS _ ⟨by linarith, by linarith [he.2]⟩⟩
    · obtain ⟨t, ht, hn⟩ := h.weak.free σ.opp a ha e he hae
      exact ⟨t, ht, fun h5 => hn (by rw [← h.runO]; exact h.con_sub h5)⟩
  have hDh : D.U ⊆ half := r.half
  have hedge : ∀ s, ∀ t ∈ I, (C s).run t ∉ C.contacts →
      ∃ B ∈ insert D {B | B ∈ A.disks ∧ Near A B ((A σ).run l)}, (C s).run t ∈ (C.across B s).openTrace := by
    refine both σ (fun t ht hn => ?_) fun t ht hn => ?_
    · rcases lt_trichotomy t (χ₁ l) with h1 | h1 | h1
      · obtain ⟨a, ha, rfl⟩ := h.t1.surj ⟨ht.1, h1.le.trans (h.t1.maps hlI).2⟩
        have hal : a < l := (h.t1.lt_iff ha hlI).1 h1
        have hna : (A σ).run a ∉ A.contacts := fun h5 => hn ((h.con_old ha).2 h5)
        obtain ⟨B, hB, hm⟩ := h.weak.edge σ a (h.tau_mem ha) hna
        have hnear := near_of h.weak hB hlc (h.tau_mem ha) (h.tau_mem hlI) rfl hm hal
        exact ⟨B, Or.inr ⟨hB, hnear⟩, by rw [(move B hB hnear).2, h.runA ha]; exact hm⟩
      · exact absurd (h1 ▸ (h.con_old hlI).2 hlc) hn
      · refine ⟨D, Or.inl rfl, ?_⟩
        rw [hDe, r.bankS]
        refine ⟨t, ⟨h1, ht.2.lt_of_ne fun e => hn ?_⟩, rfl⟩
        rw [e, con_iff σ]
        exact ⟨run_mem _ mem1, by rw [endC, ← endC σ.opp]; exact run_mem _ mem1⟩
    · rcases lt_trichotomy t o with h1 | h1 | h1
      · have hna : (A σ.opp).run t ∉ A.contacts := fun h5 => by
          -- a contact of `A` before `o` is a contact of `C`
          obtain ⟨a, haI, ea⟩ := ((con_iff σ _).1 h5).1
          have p1 := h.weak.side h5 hlc (r := σ) (by rw [← eo]; exact (prec_iff (sA _) ht hoI).2 h1.le)
          rw [← ea, prec_iff (sA σ) haI (h.tau_mem hlI)] at p1
          have ha : a ∈ Icc 0 τ := ⟨haI.1, p1.trans hl.2.le⟩
          have := (h.con_old ha).2 (ea ▸ h5)
          rw [h.runA ha, ea, ← h.runO] at this
          exact hn this
        obtain ⟨B, hB, hm⟩ := h.weak.edge σ.opp t ht hna
        have hnear := near_of h.weak hB hlc ht hoI eo hm h1
        exact ⟨B, Or.inr ⟨hB, hnear⟩, by rw [(move B hB hnear).2, h.runO]; exact hm⟩
      · exact absurd (h1 ▸ r.meet ▸ (h.con_old hlI).2 hlc) hn
      · refine ⟨D, Or.inl rfl, ?_⟩
        rw [hDe, r.bankO]
        refine ⟨t, ⟨h1, ht.2.lt_of_ne fun e => hn ?_⟩, rfl⟩
        rw [e, con_iff σ]
        exact ⟨by rw [endC, ← endC σ]; exact run_mem _ mem1, run_mem _ mem1⟩
  have hhalf : ∀ B ∈ insert D {B | B ∈ A.disks ∧ Near A B ((A σ).run l)}, B.U ⊆ half := by
    rintro B (rfl | hB)
    · exact hDh
    · exact h.disks B hB.1
  obtain ⟨hw, hdd⟩ := weak_mk (insert D {B | B ∈ A.disks ∧ Near A B ((A σ).run l)}) hs (fun s => (startC s).trans (startC _).symm)
    (fun s => (endC s).trans (endC _).symm) hord hfree (by
      rintro B (rfl | hB)
      · exact hDd
      · exact (move B hB.1 hB.2).1) hedge fun B hB => by
      rw [show (C .left).start = pt 0 from startC _, show (C .left).finish = pole from endC _]
      exact ⟨fun h1 => zero_not_half (hhalf B hB h1), fun h1 => pole_not_half (hhalf B hB h1)⟩
  exact ⟨⟨hw, r.hl, r.ho, r.meet, hDd, rfl, rfl, (hDe _).trans r.bankS, (hDe _).trans r.bankO, fun B hB => hhalf B (hdd ▸ hB)⟩,
    fun B hB hn => (move B hB hn).1⟩

end Dome

end IGBlueprint.Lib.N64_5Fin

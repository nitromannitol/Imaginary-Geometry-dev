import IGBlueprint.Lib.N64_5FinPsh

/-!
# Node 64.5: two bands one after the other

`Seam`: the walks of `J` run first along the walks of `P` and then along the walks of `W`. The contacts of `J` are the contacts of `P` up to `p` and the contacts of
`W` from `y` on; between `p` and `y` the walks bound a region. Then `J` is a band; its disks are the disks of `P` before `p`, the region, and the disks of `W` after
`y` (`Seam.band`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff contact_of contact_on disk_closed across_open)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of of_rim band_closed)

local notation "I" => unitInterval

structure Seam (P W J : BankPair) (M N a π ρ : Side → ℝ) (χ ψ : Side → ℝ → ℝ) (p y : Sph) (U : Region) (f : SphereMap) : Prop where
  wP : Weak P
  wW : Weak W
  sJ : ∀ s, (J s).Simple
  T₁ : ∀ s, Trk id (P s) 0 (M s) (J s) 0 (a s) (χ s)
  T₂ : ∀ s, Trk id (W s) (N s) 1 (J s) (a s) 1 (ψ s)
  hπ : ∀ s, π s ∈ Ico 0 (M s)
  hρ : ∀ s, ρ s ∈ Icc (N s) 1
  hp : ∀ s, (P s).run (π s) = p
  hy : ∀ s, (W s).run (ρ s) = y
  con : ∀ s, ∀ t ∈ I, (J s).run t ∈ J.contacts → (∃ r ∈ Icc 0 (π s), χ s r = t ∧ (P s).run r ∈ P.contacts) ∨
    ∃ r ∈ Icc (ρ s) 1, ψ s r = t ∧ (W s).run r ∈ W.contacts
  con₁ : ∀ s, ∀ r ∈ Icc 0 (π s), (P s).run r ∈ P.contacts → (J s).run (χ s r) ∈ J.contacts
  con₂ : ∀ s, ∀ r ∈ Icc (ρ s) 1, (W s).run r ∈ W.contacts → (J s).run (ψ s r) ∈ J.contacts
  order : ∀ x ∈ J.contacts, ∀ y ∈ J.contacts, (J .left).precedes x y ↔ (J .right).precedes x y
  chart : StripChart f U p y
  bank : ∀ s, bank f s = (J s).run '' Ioo (χ s (π s)) (ψ s (ρ s))
  offU : (P .left).start ∉ U ∧ (W .left).finish ∉ U
  offP : ∀ B ∈ P.disks, (W .left).finish ∉ B.U
  offW : ∀ B ∈ W.disks, (P .left).start ∉ B.U

namespace Seam

variable {P W J : BankPair} {M N a π ρ : Side → ℝ} {χ ψ : Side → ℝ → ℝ} {p y : Sph} {U : Region} {f : SphereMap}
  (h : Seam P W J M N a π ρ χ ψ p y U f)
include h

theorem mπ (s : Side) : π s ∈ Icc 0 (M s) := ⟨(h.hπ s).1, (h.hπ s).2.le⟩
theorem mρ (s : Side) : ρ s ∈ Icc (N s) 1 := h.hρ s

theorem lt_a (s : Side) : χ s (π s) < a s := by
  have := (h.T₁ s).mono (h.mπ s) (h.T₁ s).mR (h.hπ s).2
  rwa [(h.T₁ s).right] at this

theorem a_le (s : Side) : a s ≤ ψ s (ρ s) := ((h.T₂ s).maps (h.mρ s)).1

theorem times (s : Side) {t : ℝ} (ht : t ∈ I) : (∃ r ∈ Icc 0 (M s), χ s r = t) ∨ ∃ r ∈ Icc (N s) 1, ψ s r = t :=
  (le_total t (a s)).imp (fun h1 => (h.T₁ s).surj ⟨ht.1, h1⟩) fun h1 => (h.T₂ s).surj ⟨h1, ht.2⟩

theorem mid (s : Side) {t : ℝ} (ht : t ∈ Ioo (χ s (π s)) (ψ s (ρ s))) : (J s).run t ∉ J.contacts := fun h1 => by
  have h0 := (h.T₁ s).mem (h.mπ s)
  have h0' := (h.T₂ s).mem (h.mρ s)
  rcases h.con s t ⟨h0.1.trans ht.1.le, ht.2.le.trans h0'.2⟩ h1 with ⟨r, hr, rfl, -⟩ | ⟨r, hr, rfl, -⟩
  · exact hr.2.not_gt (((h.T₁ s).lt_iff (h.mπ s) ⟨hr.1, hr.2.trans (h.mπ s).2⟩).1 ht.1)
  · exact hr.1.not_gt (((h.T₂ s).lt_iff ⟨(h.mρ s).1.trans hr.1, hr.2⟩ (h.mρ s)).1 ht.2)

theorem con_iff₁ (s : Side) {r : ℝ} (hr : r ∈ Icc 0 (π s)) : (J s).run (χ s r) ∈ J.contacts ↔ (P s).run r ∈ P.contacts := by
  refine ⟨fun h1 => ?_, h.con₁ s r hr⟩
  have hrM : r ∈ Icc 0 (M s) := ⟨hr.1, hr.2.trans (h.mπ s).2⟩
  rcases h.con s _ ((h.T₁ s).mem hrM) h1 with ⟨r', hr', e, h2⟩ | ⟨r', hr', e, h2⟩
  · rwa [(h.T₁ s).mono.injOn ⟨hr'.1, hr'.2.trans (h.mπ s).2⟩ hrM e] at h2
  · have h3 := ((h.T₁ s).le_iff hrM (h.mπ s)).2 hr.2
    have h4 := ((h.T₂ s).le_iff (h.mρ s) ⟨(h.mρ s).1.trans hr'.1, hr'.2⟩).2 hr'.1
    linarith [h.lt_a s, h.a_le s]

theorem con_iff₂ (s : Side) {r : ℝ} (hr : r ∈ Icc (ρ s) 1) : (J s).run (ψ s r) ∈ J.contacts ↔ (W s).run r ∈ W.contacts := by
  refine ⟨fun h1 => ?_, h.con₂ s r hr⟩
  have hrN : r ∈ Icc (N s) 1 := ⟨(h.mρ s).1.trans hr.1, hr.2⟩
  rcases h.con s _ ((h.T₂ s).mem hrN) h1 with ⟨r', hr', e, h2⟩ | ⟨r', hr', e, h2⟩
  · have h3 := ((h.T₁ s).le_iff ⟨hr'.1, hr'.2.trans (h.mπ s).2⟩ (h.mπ s)).2 hr'.2
    have h4 := ((h.T₂ s).le_iff (h.mρ s) hrN).2 hr.1
    linarith [h.lt_a s, h.a_le s]
  · rwa [(h.T₂ s).mono.injOn ⟨(h.mρ s).1.trans hr'.1, hr'.2⟩ hrN e] at h2

theorem free (s : Side) : ∀ l ∈ I, ∀ e ∈ I, l < e → ∃ t ∈ Ioo l e, (J s).run t ∉ J.contacts := by
  intro l hl e he hle
  rcases le_or_gt e (χ s (π s)) with h1 | h1
  · have h2 := ((h.T₁ s).maps (h.mπ s)).2
    obtain ⟨x, hx, rfl⟩ := (h.T₁ s).surj ⟨hl.1, hle.le.trans (h1.trans h2)⟩
    obtain ⟨x', hx', rfl⟩ := (h.T₁ s).surj ⟨he.1, h1.trans h2⟩
    have h3 := ((h.T₁ s).le_iff hx' (h.mπ s)).1 h1
    obtain ⟨t, ht, hn⟩ := h.wP.free s x ((h.T₁ s).inI hx) x' ((h.T₁ s).inI hx') (((h.T₁ s).lt_iff hx hx').1 hle)
    have htM : t ∈ Icc 0 (M s) := ⟨hx.1.trans ht.1.le, ht.2.le.trans hx'.2⟩
    exact ⟨_, ⟨(h.T₁ s).mono hx htM ht.1, (h.T₁ s).mono htM hx' ht.2⟩, fun h4 => hn ((h.con_iff₁ s ⟨htM.1, ht.2.le.trans h3⟩).1 h4)⟩
  rcases le_or_gt (ψ s (ρ s)) l with h1' | h1'
  · have h2 := ((h.T₂ s).maps (h.mρ s)).1
    obtain ⟨x, hx, rfl⟩ := (h.T₂ s).surj ⟨h2.trans h1', hl.2⟩
    obtain ⟨x', hx', rfl⟩ := (h.T₂ s).surj ⟨(h2.trans h1').trans hle.le, he.2⟩
    have h3 := ((h.T₂ s).le_iff (h.mρ s) hx).1 h1'
    obtain ⟨t, ht, hn⟩ := h.wW.free s x ((h.T₂ s).inI hx) x' ((h.T₂ s).inI hx') (((h.T₂ s).lt_iff hx hx').1 hle)
    have htM : t ∈ Icc (N s) 1 := ⟨hx.1.trans ht.1.le, ht.2.le.trans hx'.2⟩
    exact ⟨_, ⟨(h.T₂ s).mono hx htM ht.1, (h.T₂ s).mono htM hx' ht.2⟩, fun h4 => hn ((h.con_iff₂ s ⟨h3.trans ht.1.le, htM.2⟩).1 h4)⟩
  · obtain ⟨t, h2, h3⟩ := exists_between (max_lt (lt_min hle h1') (lt_min h1 ((h.lt_a s).trans_le (h.a_le s))))
    exact ⟨t, ⟨(le_max_left _ _).trans_lt h2, h3.trans_le (min_le_left _ _)⟩,
      h.mid s ⟨(le_max_right _ _).trans_lt h2, h3.trans_le (min_le_right _ _)⟩⟩

theorem starts (s : Side) : (J s).start = (P .left).start := by
  have := (h.T₁ s).runL; exact this.trans (h.wP.start s)
theorem finishes (s : Side) : (J s).finish = (W .left).finish := by
  have := (h.T₂ s).runR; exact this.trans (h.wW.finish s)

theorem p_con : p ∈ P.contacts := ⟨h.hp .left ▸ run_mem _ ((h.T₁ _).inI (h.mπ _)), h.hp .right ▸ run_mem _ ((h.T₁ _).inI (h.mπ _))⟩
theorem y_con : y ∈ W.contacts := ⟨h.hy .left ▸ run_mem _ ((h.T₂ _).inI (h.mρ _)), h.hy .right ▸ run_mem _ ((h.T₂ _).inI (h.mρ _))⟩

theorem move₁ {B : Chamber} (hB : B ∈ P.disks) (hn : Near P B p) : B ∈ J.disks ∧ ∀ s, (J.across B s).openTrace = (P.across B s).openTrace := by
  have := disk_move' (F := id) h.wP.simple h.sJ hB (fun s => by
    obtain ⟨⟨t, ht, e⟩, t', ht', e'⟩ := hn s _ ((h.T₁ s).inI (h.mπ s)) (h.hp s)
    exact ⟨0, M s, _, _, _, h.T₁ s, ⟨t, ⟨ht.1, ht.2.trans (h.mπ s).2⟩, e⟩, t', ⟨ht'.1, ht'.2.trans (h.mπ s).2⟩, e'⟩) id_strip
  simpa only [image_id', image_id] using this

theorem move₂ {B : Chamber} (hB : B ∈ W.disks) (hn : Far W B y) : B ∈ J.disks ∧ ∀ s, (J.across B s).openTrace = (W.across B s).openTrace := by
  have := disk_move' (F := id) h.wW.simple h.sJ hB (fun s => by
    obtain ⟨⟨t, ht, e⟩, t', ht', e'⟩ := hn s _ ((h.T₂ s).inI (h.mρ s)) (h.hy s)
    exact ⟨N s, 1, _, _, _, h.T₂ s, ⟨t, ⟨(h.mρ s).1.trans ht.1, ht.2⟩, e⟩, t', ⟨(h.mρ s).1.trans ht'.1, ht'.2⟩, e'⟩) id_strip
  simpa only [image_id', image_id] using this

theorem mid_disk : (⟨U, y, p⟩ : Chamber) ∈ J.disks ∧ ∀ s, (J.across ⟨U, y, p⟩ s).openTrace = IGBlueprint.bank f s :=
  disk_new' (D := ⟨U, y, p⟩) (f := f) h.sJ h.chart fun s => ⟨_, (h.T₁ s).mem (h.mπ s), _, (h.T₂ s).mem (h.mρ s), (h.lt_a s).trans_le (h.a_le s),
    ((h.T₁ s).run _ (h.mπ s)).trans (h.hp s), ((h.T₂ s).run _ (h.mρ s)).trans (h.hy s), h.bank s⟩

/-- **The two bands and the region between them are a band.** -/
theorem band : Weak J ∧ J.disks = {B | B ∈ P.disks ∧ Near P B p} ∪ {⟨U, y, p⟩} ∪ {B | B ∈ W.disks ∧ Far W B y} := by
  have hstart := h.starts
  have hfin := h.finishes
  refine weak_mk _ h.sJ (fun s => (hstart s).trans (hstart _).symm) (fun s => (hfin s).trans (hfin _).symm) h.order h.free ?_ ?_ ?_
  · rintro B ((hB | hB) | hB)
    · exact (h.move₁ hB.1 hB.2).1
    · rw [mem_singleton_iff.1 hB]; exact h.mid_disk.1
    · exact (h.move₂ hB.1 hB.2).1
  · intro s t ht hn
    rcases lt_trichotomy t (χ s (π s)) with h1 | h1 | h1
    · obtain ⟨r, hr, rfl⟩ := (h.T₁ s).surj ⟨ht.1, h1.le.trans ((h.T₁ s).maps (h.mπ s)).2⟩
      have hrp : r < π s := ((h.T₁ s).lt_iff hr (h.mπ s)).1 h1
      obtain ⟨B, hB, hm⟩ := h.wP.edge s r ((h.T₁ s).inI hr) fun h2 => hn ((h.con_iff₁ s ⟨hr.1, hrp.le⟩).2 h2)
      have hnear := near_of h.wP hB h.p_con ((h.T₁ s).inI hr) ((h.T₁ s).inI (h.mπ s)) (h.hp s) hm hrp
      exact ⟨B, Or.inl (Or.inl ⟨hB, hnear⟩), by rw [(h.move₁ hB hnear).2, (h.T₁ s).run _ hr]; exact hm⟩
    · refine absurd ?_ hn
      rw [h1, h.con_iff₁ s ⟨(h.mπ s).1, le_rfl⟩, h.hp]; exact h.p_con
    rcases lt_trichotomy t (ψ s (ρ s)) with h2 | h2 | h2
    · refine ⟨_, Or.inl (Or.inr rfl), ?_⟩
      rw [h.mid_disk.2, h.bank]; exact ⟨t, ⟨h1, h2⟩, rfl⟩
    · refine absurd ?_ hn
      rw [h2, h.con_iff₂ s ⟨le_rfl, (h.mρ s).2⟩, h.hy]; exact h.y_con
    · obtain ⟨r, hr, rfl⟩ := (h.T₂ s).surj ⟨((h.T₂ s).maps (h.mρ s)).1.trans h2.le, ht.2⟩
      have hrp : ρ s < r := ((h.T₂ s).lt_iff (h.mρ s) hr).1 h2
      obtain ⟨B, hB, hm⟩ := h.wW.edge s r ((h.T₂ s).inI hr) fun h2 => hn ((h.con_iff₂ s ⟨hrp.le, hr.2⟩).2 h2)
      have hfar := far_of h.wW hB h.y_con ((h.T₂ s).inI hr) ((h.T₂ s).inI (h.mρ s)) (h.hy s) hm hrp
      exact ⟨B, Or.inr ⟨hB, hfar⟩, by rw [(h.move₂ hB hfar).2, (h.T₂ s).run _ hr]; exact hm⟩
  · rw [hstart, hfin]
    rintro B ((hB | hB) | hB)
    · exact ⟨(h.wP.off B hB.1).1, h.offP B hB.1⟩
    · rw [mem_singleton_iff.1 hB]; exact h.offU
    · exact ⟨h.offW B hB.1, (h.wW.off B hB.1).2⟩

end Seam

end IGBlueprint.Lib.N64_5Fin

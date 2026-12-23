import IGBlueprint.Lib.N69_1FinArc
import IGBlueprint.Lib.N60_4FinLim

/-!
# Node 69.1: the lift from the target with its gaps before the interior contacts

`Site`: the banks have their proper shape, and each gap before a common interior contact has a good cell. `Site.spl`: the reversed lift and these gaps are
data for `Spl`; `Site.inj`: the new path is simple up to each common interior contact; `Site.cov_cont`: it can be read in the disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem ft_inj)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run disk_ne contact_on)

local notation "I" => unitInterval

theorem tr_map {X : Curve} {f : SphereMap} (hf : ContinuousOn f X.trace) : (X.map f).trace = f '' X.trace :=
  N4_1.trace_map_compact (N4_1.isCompact_trace X) subset_rfl hf

/-- The gaps before some common interior contact. -/
def Gaps (Z : BankPair) : Set Chamber := {C | ∃ x ∈ commonInterior Z, Before Z C x}

section Pair

variable {Z : BankPair} {X : Curve} {C D : Chamber} {x z : Sph} {t r : ℝ}

theorem gaps_disk (h : C ∈ Gaps Z) : C ∈ Z.disks := by obtain ⟨x, -, h⟩ := h; exact h.1

theorem ord_bk (h : Z.ordered X) : Bk X Z := ⟨fun s => (h.1 s).1, h.2.2.2.2.2.2.1⟩

theorem ord_once (h : Z.ordered X) (hz : z ∈ Z.contacts) (ht : t ∈ I) (e : X.run t = z) : t = ft X z := by
  obtain ⟨x, hx⟩ := encard_eq_one.1 (h.2.2.2.2.2.2.2.2.1 z hz)
  have hz' : z ∈ X.trace := (ord_bk h).sub hz.1
  have h1 : t ∈ X.times z := ⟨ht, e⟩
  have h2 : ft X z ∈ X.times z := ⟨ft_mem X z, first_run hz'⟩
  rw [hx] at h1 h2
  exact h1.trans h2.symm

/-- A time at which the lift is at no contact is inside one gap. -/
theorem ord_gap (h : Z.ordered X) (ht : t ∈ I) (hn : X.run t ∉ Z.contacts) :
    ∃ C ∈ Z.disks, ∀ r ∈ I, X.run r = X.run t → r ∈ Ioo (ft X C.enter) (ft X C.leave) := by
  obtain ⟨C, ⟨hC, -, h2⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.1 _ ⟨run_mem X ht, hn⟩
  refine ⟨C, hC, fun r hr e => ?_⟩
  have h3 : r ∈ Icc (ft X C.enter) (ft X C.leave) := h2 ⟨hr, e⟩
  refine ⟨h3.1.lt_of_ne fun h4 => hn ?_, h3.2.lt_of_ne fun h4 => hn ?_⟩
  · rw [← e, ← h4, first_run ((ord_bk h).sub hC.1.1)]; exact hC.1
  · rw [← e, h4, first_run ((ord_bk h).sub hC.2.1.1)]; exact hC.2.1

theorem before_iff (h : Z.ordered X) (hx : x ∈ Z.contacts) : Before Z C x ↔ C ∈ Z.disks ∧ ft X x ≤ ft X C.enter :=
  and_congr_right fun hC => (ord_bk h).prec hC.1.1 hx.1

theorem ord_disj (h : Z.ordered X) (hC : C ∈ Z.disks) (hD : D ∈ Z.disks) (hne : C ≠ D) : ft X C.leave ≤ ft X D.enter ∨ ft X D.leave ≤ ft X C.enter :=
  h.2.2.2.2.2.1.2.1 C hC D hD hne

/-- The reversed lift. -/
def back (X : Curve) (t : ℝ) : Sph := X.run (1 - t)

theorem back_ft (hz : z ∈ X.trace) : back X (1 - ft X z) = z := by unfold back; rw [sub_sub_cancel]; exact first_run hz

theorem flip_mem (ht : t ∈ I) : 1 - t ∈ I := ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The start and the end of a gap for the reversed lift. -/
def gLo (X : Curve) (C : Chamber) : ℝ := 1 - ft X C.leave
def gHi (X : Curve) (C : Chamber) : ℝ := 1 - ft X C.enter

theorem ioo_iff : t ∈ Ioo (gLo X C) (gHi X C) ↔ 1 - t ∈ Ioo (ft X C.enter) (ft X C.leave) := by
  unfold gLo gHi; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem back_image {a b : ℝ} : back X '' Icc (1 - b) (1 - a) = X.run '' Icc a b := by
  unfold back
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp only [sub_sub_cancel]⟩

/-- Contacts are at free times. -/
theorem free_contact (h : Z.ordered X) (hz : z ∈ Z.contacts) : 1 - ft X z ∈ Fr (Gaps Z) (gLo X) (gHi X) := fun C hC h1 => by
  rw [ioo_iff, sub_sub_cancel] at h1
  exact absurd h1.2 (not_lt.2 ((ord_bk h).free (gaps_disk hC) hz h1.1))

/-- Free times before a common interior contact are contacts. -/
theorem contact_free (h : Z.ordered X) (hx : x ∈ commonInterior Z) (ht : t ∈ Icc 0 (1 - ft X x)) (hf : t ∈ Fr (Gaps Z) (gLo X) (gHi X)) :
    back X t ∈ Z.contacts := by
  have ht' : 1 - t ∈ I := ⟨by linarith [ht.2, (ft_mem X x).1], by linarith [ht.1]⟩
  by_contra hn
  obtain ⟨C, hC, h1⟩ := ord_gap h ht' hn
  have h2 := h1 _ ht' rfl
  refine hf C ⟨x, hx, (before_iff h hx.1.1).2 ⟨hC, not_lt.1 fun h3 => ?_⟩⟩ (ioo_iff.2 h2)
  have h4 := (ord_bk h).free hC hx.1.1 h3
  linarith [h2.2, ht.2]

/-- Two gaps have only contacts in common. -/
theorem sep_gap (h : Z.ordered X) (hC : C ∈ Z.disks) (hD : D ∈ Z.disks) (hne : C ≠ D) (ht : t ∈ Icc (ft X C.enter) (ft X C.leave))
    (he : X.run t ∈ X.run '' Icc (ft X D.enter) (ft X D.leave)) : t = ft X C.enter ∨ t = ft X C.leave := by
  have hI : ∀ {C : Chamber} {t : ℝ}, t ∈ Icc (ft X C.enter) (ft X C.leave) → t ∈ I := fun ht => ⟨(ft_mem _ _).1.trans ht.1, ht.2.trans (ft_mem _ _).2⟩
  by_cases hn : X.run t ∈ Z.contacts
  · have h1 := ord_once h hn (hI ht) rfl
    rcases ht.1.eq_or_lt with h2 | h2
    · exact Or.inl h2.symm
    · rw [h1] at h2
      have := (ord_bk h).free hC hn h2
      exact Or.inr (le_antisymm ht.2 (by rw [h1]; exact this))
  · exfalso
    obtain ⟨B, hB, h1⟩ := ord_gap h (hI ht) hn
    obtain ⟨r, hr, e⟩ := he
    have key : ∀ {C : Chamber} {t : ℝ}, C ∈ Z.disks → t ∈ Icc (ft X C.enter) (ft X C.leave) → t ∈ Ioo (ft X B.enter) (ft X B.leave) → C = B := fun {C t} hC ht h2 => by
      by_contra h3
      rcases ord_disj h hC hB h3 with h4 | h4
      · linarith [ht.2, h2.1]
      · linarith [ht.1, h2.2]
    exact hne ((key hC ht (h1 t (hI ht) rfl)).trans (key hD hr (h1 r (hI hr) e)).symm)

end Pair

/-! ### The data at one field -/

/-- The path of the program `p` in the gap `C` with the cell `d C`. -/
def gam (D : HitBook) (K : ℝ) (u : ℂ) (g : HField) (d : Chamber → RoundCell) (C : Chamber) (p : HitProgram) : ℝ → Sph :=
  ((wayG D K (coverDisk u ∘ (d C).f) p ((d C).coverField K u g)).map (d C).f).run

/-- What is used at one field. -/
structure Site (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (Q : HField → Prop) (g : HField) (d : Chamber → RoundCell) : Prop where
  shape : properShape K w u g (geometricBanks K w u g)
  cell : ∀ C ∈ Gaps (geometricBanks K w u g), Cell D K w u Q g C (d C)

namespace Site

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {Q : HField → Prop} {g : HField} {d : Chamber → RoundCell} (H : Site D K w u Q g d)
  {C : Chamber} {p : HitProgram} {x : Sph}
include H

theorem encl : (geometricBanks K w u g).encloses (fullLift K w u g) := H.shape.2.2.2.2.1

theorem ord : (geometricBanks K w u g).ordered (fullLift K w u g) := H.encl.1

theorem strip (hC : C ∈ Gaps (geometricBanks K w u g)) : StripChart (d C).f C.U C.leave C.enter := (H.cell C hC).valid.1.1

theorem way_half (hC : C ∈ Gaps (geometricBanks K w u g)) (hp : p ∈ Pool) :
    (wayG D K (coverDisk u ∘ (d C).f) p ((d C).coverField K u g)).trace ⊆ closure half :=
  ((H.cell C hC).good.chord p hp).trans (H.cell C hC).good.half

/-- The chord of the gap is the piece of the lift. -/
theorem chord_piece (hC : C ∈ Gaps (geometricBanks K w u g)) : (d C).f '' (chordG K ((d C).coverField K u g)).trace =
    (fullLift K w u g).run '' Icc (ft (fullLift K w u g) C.enter) (ft (fullLift K w u g) C.leave) := by
  have hD := gaps_disk hC
  have hb := ord_bk H.ord
  have h1 := (H.cell C hC).draws
  have h2 := (H.cell C hC).good.half
  have hdb := (H.cell C hC).data
  have hlt := (hb.lt hD).le
  rw [← N47_2Fin.trace_between ⟨hb.sub hD.1.1, hb.sub hD.2.1.1, hlt⟩]
  have h3 : (fullLift K w u g).between C.enter C.leave = (jointGraph ((K,(d C).b.innerWord K),(d C).coverField K u g)).map ((d C).f ∘ exchange) := h1
  rw [h3, hdb]
  have hx : ∀ Y : Curve, (Y.map exchange).trace = exchange '' Y.trace := fun Y => tr_map N17_2Rev.continuous_exchange.continuousOn
  unfold chordG at h2 ⊢
  rw [hx] at h2 ⊢
  rw [tr_map ((H.strip hC).1.1.2.comp N17_2Rev.continuous_exchange.continuousOn fun y hy => h2 (mem_image_of_mem _ hy)), image_comp]

theorem spl : Spl (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) Pool (gam D K u g d) := by
  have hb := ord_bk H.ord
  refine ⟨(N60_4Fin.run_cont _).comp (by fun_prop), fun C _ => sub_nonneg.2 (ft_mem _ _).2, fun C hC => ?_, fun C _ => sub_le_self _ (ft_mem _ _).1,
    fun C hC D hD hne => ?_, fun C _ p _ => (N60_4Fin.run_cont _).continuousOn, fun C hC p hp => ?_, fun C hC p hp => ?_, fun C hC p hp => ?_⟩
  · exact sub_lt_sub_left (hb.lt (gaps_disk hC)) _
  · rcases ord_disj H.ord (gaps_disk hC) (gaps_disk hD) hne with h | h
    · exact Or.inr (sub_le_sub_left h _)
    · exact Or.inl (sub_le_sub_left h _)
  · have h1 := (N7_3Fin.map_facts (H.way_half hC hp) (H.strip hC).1.1.2).1
    unfold gLo; rw [back_ft (hb.sub (gaps_disk hC).2.1.1)]
    refine h1.trans ?_
    rw [(H.cell C hC).good.start p hp]; exact (H.strip hC).1.2.1
  · have h1 := (N7_3Fin.map_facts (H.way_half hC hp) (H.strip hC).1.1.2).2.1
    unfold gHi; rw [back_ft (hb.sub (gaps_disk hC).1.1)]
    refine h1.trans ?_
    rw [(H.cell C hC).good.finish p hp]; exact (H.strip hC).1.2.2
  · have h1 := (N7_3Fin.map_facts (H.way_half hC hp) (H.strip hC).1.1.2).2.2
    unfold gLo gHi; rw [back_image, ← H.chord_piece hC]
    show ((wayG D K (coverDisk u ∘ (d C).f) p ((d C).coverField K u g)).map (d C).f).trace ⊆ _
    rw [h1]; exact image_mono ((H.cell C hC).good.chord p hp)

/-- **The new path is simple up to a common interior contact.** -/
theorem inj {a : Chamber → HitProgram} (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ Pool) (hx : x ∈ commonInterior (geometricBanks K w u g)) :
    InjOn (om (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gam D K u g d) a)
      (Icc 0 (1 - ft (fullLift K w u g) x)) := by
  refine H.spl.om_inj ha (sub_le_self _ (ft_mem _ _).1) (free_contact H.ord hx.1.1) (fun s hs hf r hr e => ?_) (fun C hC p hp => ?_)
    fun C hC B hB hne _ _ r hr he => ?_
  · have h1 := contact_free H.ord hx hs hf
    have hs' : 1 - s ∈ I := ⟨by linarith [hs.2, (ft_mem (fullLift K w u g) x).1], by linarith [hs.1]⟩
    have h2 := ord_once H.ord h1 hs' rfl
    have h3 := ord_once H.ord h1 (flip_mem hr) e
    linarith
  · exact N59_2Fin.simple_map' isClosed_closure.isCompact ((H.cell C hC).good.simple p hp) (H.way_half hC hp) (H.strip hC).1.1.2 (H.strip hC).2
  · unfold gLo gHi at hr he ⊢
    rw [back_image] at he
    rcases sep_gap H.ord (gaps_disk hC) (gaps_disk hB) hne (t := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ he with h | h
    · right; congr 1; linarith
    · left; congr 1; linarith

/-- The new path stays on the lift. -/
theorem on_lift {a : Chamber → HitProgram} (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ Pool) {s r t : ℝ}
    (hs' : s ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)))
    (hr' : r ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g))) (ht : t ∈ Icc s r) :
    om (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gam D K u g d) a t ∈
      (fullLift K w u g).run '' Icc (1 - r) (1 - s) := by
  have h := H.spl.om_between ha hs' hr' ht
  rwa [← back_image, sub_sub_cancel, sub_sub_cancel]

theorem free0 : (0 : ℝ) ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) :=
  fun C hC h => absurd h.1 (not_lt.2 (H.spl.lo C hC))

theorem free1 : (1 : ℝ) ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) :=
  fun C hC h => absurd h.2 (not_lt.2 (H.spl.hi C hC))

theorem lift_closed : (fullLift K w u g).trace ⊆ (geometricBanks K w u g).closed := by
  rw [H.encl.2.1]; exact fun _ hz h => connectedComponentIn_subset _ _ h hz

theorem in_closed {a : Chamber → HitProgram} (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ Pool) {t : ℝ} (ht : t ∈ I) :
    om (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gam D K u g d) a t ∈
      (fullLift K w u g).trace := by
  have h := H.on_lift ha H.free0 H.free1 ht
  rwa [sub_self, sub_zero] at h

theorem cov_cont {a : Chamber → HitProgram} (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ Pool) : ContinuousOn
    (coverDisk u ∘ om (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gam D K u g d) a)
      (Icc 0 1) :=
  H.shape.2.2.2.2.2.1.comp (H.spl.om_cont ha).continuousOn fun _ ht => H.lift_closed (H.in_closed ha ht)

end Site

end IGBlueprint.Lib.N69_1Fin

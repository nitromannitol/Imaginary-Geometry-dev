import IGBlueprint.Lib.N50_2FinPmt

/-!
# Node 50.2: the late part of a strip path, on its two walls

`Wls`: a strip path `S` with the positions of its lenses on the two walls `f s`. After the time of the lens `V`, the path stays in the closed set
`lateK`: the two walls up to the entry of `V` and the lenses which are visited after `V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N48_4Fin (Run Wal Pst Str Cof Con stp strip lt_sig sig_mem stp_sig stp_mid stp_zero stp_one i0 i1)

open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

local notation "I" => unitInterval

/-- The two walls: the left wall is the second line. -/
def wl (a c : Passage) (s : Side) : Passage := s.select c a

theorem wl_right (a c : Passage) : wl a c .right = a := rfl
theorem wl_left (a c : Passage) : wl a c .left = c := rfl

/-- **A strip path with its positions on both walls.** -/
structure Wls (a c : Passage) (T : Set Lens) (B : Lens → Curve) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) (Z : Side → Set ℝ) (u w : Side → Lens → ℝ)
    (P : Side → ℝ → ℝ) : Prop where
  run : Run a c T B φ S
  wal : ∀ s, Wal a c T (wl a c s).pos (Z s) (u s) (w s)
  pst : ∀ s, Pst T φ S (wl a c s).pos (Z s) (u s) (w s) (P s)
  bnk : ∀ s, ∀ l ∈ T, bank l.chart s = pt '' (lineArc (wl a c s).pos '' Ioo (u s l) (w s l))
  ord : ∀ y ∈ I, ∀ y' ∈ I, ∀ x ∈ I, ∀ x' ∈ I, lineArc (wl a c .left).pos y = lineArc (wl a c .right).pos y' →
    lineArc (wl a c .left).pos x = lineArc (wl a c .right).pos x' → (y ≤ x ↔ y' ≤ x')

theorem exists_wls {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} (H : Run a c T B φ S) :
    ∃ Z u w P, Wls a c T B φ S Z u w P := by
  obtain ⟨s₀, s₁, t₀, t₁, hC, Wa, Wc⟩ := N48_4Fin.exists_wal H.str H.inc H.all H.one
  obtain ⟨Pa, hPa⟩ := H.exists_pos Wa
  obtain ⟨Pc, hPc⟩ := H.exists_pos Wc
  refine ⟨fun s => s.select (Con c a) (Con a c), fun s => s.select t₀ s₀, fun s => s.select t₁ s₁, fun s => s.select Pc Pa, H, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _); exacts [Wc, Wa]
  · rintro (_ | _); exacts [hPc, hPa]
  · intro s l hl
    have h := hC l hl
    obtain ⟨-, -, hw⟩ := H.inc l hl
    rcases s with _ | _
    · have e1 := (N29_5Fin.between_eq H.str.lc h.cell.t0I h.cell.t1I h.cell.tlt).2
      show _ = pt '' (lineArc c.pos '' Ioo (t₀ l) (t₁ l))
      rw [← e1, ← hw.2.2.2, Wc.en l hl, Wc.ex l hl]
    · have e1 := (N29_5Fin.between_eq H.str.la h.cell.s0I h.cell.s1I h.cell.slt).2
      show _ = pt '' (lineArc a.pos '' Ioo (s₀ l) (s₁ l))
      rw [← e1, ← hw.2.2.1, Wa.en l hl, Wa.ex l hl]
  · intro y hy y' hy' x hx x' hx' e e'
    exact not_lt.symm.trans ((not_congr (H.str.lt_iff hx' hy' hx hy e'.symm e.symm)).symm.trans not_lt)

namespace Wls
variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {Z : Side → Set ℝ} {u w : Side → Lens → ℝ}
    {P : Side → ℝ → ℝ} (H : Wls a c T B φ S Z u w P) {V l : Lens} {s : Side} {r y : ℝ}
include H

theorem sI (x : ℝ) : Real.sigmoid x ∈ I := Ioo_subset_Icc_self (sig_mem x)
theorem uI (hl : l ∈ T) (s : Side) : u s l ∈ I := (H.wal s).Zs ((H.wal s).uZ l hl)
theorem wI (hl : l ∈ T) (s : Side) : w s l ∈ I := (H.wal s).Zs ((H.wal s).wZ l hl)
theorem linj (s : Side) : InjOn (fun y => pt (lineArc (wl a c s).pos y)) I := fun _ hx _ hy e =>
  lineArc_injOn (H.wal s).line hx hy (OnePoint.coe_injective e)

/-- A lens is not at the end of the walls. -/
theorem u_pos (hl : l ∈ T) (s : Side) : 0 < u s l := by
  refine (H.uI hl s).1.lt_of_ne fun e => ?_
  have h1 := N48_4Fin.lens_point (H.run.inc l hl).1 (H.run.cpt l hl) (x := pt 0) (StrongMarkov.pt_mem_closure_half' le_rfl)
  have h2 : l.chart (pt 0) = pt (-1) := by
    have := (H.wal s).en l hl
    rw [← e, lineArc_zero] at this; exact this
  rw [h2] at h1
  have h3 : pk (unpack (pt (-1))) = -1 := OnePoint.coe_injective h1.1
  exact neg_one_notMem_Diam (h3 ▸ pk_mem _)

/-- Contacts on both walls. -/
theorem con_iff {s s' : Side} (hs : s ≠ s') (hy : y ∈ I) : y ∈ Z s ↔ ∃ x ∈ I, lineArc (wl a c s).pos y = lineArc (wl a c s').pos x := by
  rw [← (H.wal s).kon y hy]
  have la := H.run.str.la
  have lc := H.run.str.lc
  have h0 : ∀ {f : Passage}, ProperLine f.pos → ∀ {y : ℝ}, (y ∈ I → pt (lineArc f.pos y) ∈ f.packedLine.trace) := fun {f} hf {y} hy => by
    rw [N29_5Fin.packed_trace hf]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have h1 : ∀ {f : Passage}, ProperLine f.pos → ∀ {v : ℂ}, pt v ∈ f.packedLine.trace → ∃ x ∈ I, v = lineArc f.pos x := fun {f} hf {v} hv => by
    obtain ⟨x, hx, e⟩ := N29_5Fin.packed_point hf hv; exact ⟨x, hx, OnePoint.coe_injective e⟩
  cases s <;> cases s' <;> first | exact absurd rfl hs | skip
  · exact ⟨fun h => h1 la h.1, fun ⟨x, hx, e⟩ => ⟨by rw [wl_left] at e ⊢; rw [e]; exact h0 la hx, h0 lc hy⟩⟩
  · exact ⟨fun h => h1 lc h.2, fun ⟨x, hx, e⟩ => ⟨h0 la hy, by rw [wl_right] at e ⊢; rw [e]; exact h0 lc hx⟩⟩

/-- The order of contacts, for any two walls. -/
theorem ord' {s s' : Side} {y y' x x' : ℝ} (hy : y ∈ I) (hy' : y' ∈ I) (hx : x ∈ I) (hx' : x' ∈ I)
    (e : lineArc (wl a c s).pos y = lineArc (wl a c s').pos y') (e' : lineArc (wl a c s).pos x = lineArc (wl a c s').pos x') : y ≤ x ↔ y' ≤ x' := by
  have key : ∀ s : Side, lineArc (wl a c s).pos y = lineArc (wl a c s).pos y' → lineArc (wl a c s).pos x = lineArc (wl a c s).pos x' → (y ≤ x ↔ y' ≤ x') :=
    fun s e e' => by rw [lineArc_injOn (H.wal s).line hy hy' e, lineArc_injOn (H.wal s).line hx hx' e']
  cases s <;> cases s'
  · exact key _ e e'
  · exact H.ord y hy y' hy' x hx x' hx' e e'
  · exact (H.ord y' hy' y hy x' hx' x hx e.symm e'.symm).symm
  · exact key _ e e'

theorem en_eq (hl : l ∈ T) (s s' : Side) : lineArc (wl a c s).pos (u s l) = lineArc (wl a c s').pos (u s' l) :=
  OnePoint.coe_injective (((H.wal s).en l hl).symm.trans ((H.wal s').en l hl))

theorem ex_eq (hl : l ∈ T) (s s' : Side) : lineArc (wl a c s).pos (w s l) = lineArc (wl a c s').pos (w s' l) :=
  OnePoint.coe_injective (((H.wal s).ex l hl).symm.trans ((H.wal s').ex l hl))

/-- The order of the times of the lenses is the order on the walls. -/
theorem late_iff (hV : V ∈ T) (hl : l ∈ T) (s : Side) : φ V 1 ≤ φ l 0 ↔ w s l ≤ u s V := by
  rw [← (H.pst s).at0 l hl, ← (H.pst s).at1 V hV, (H.pst s).anti.le_iff_ge (sI H _) (sI H _), Real.sigmoid_le_iff]

/-- Off the contacts the path is in a lens. -/
theorem off (hr : r ∈ I) (hn : ∀ y ∈ Z s, stp S r ≠ lineArc (wl a c s).pos y) : ∃ l ∈ T, ∃ v ∈ Ioo (0:ℝ) 1, Real.sigmoid (φ l v) = r := by
  have W := H.wal s
  rcases Icc_cases hr with rfl | rfl | h
  · exact absurd (by rw [stp_zero, lineArc_one]) (hn 1 W.one)
  · exact absurd (by rw [stp_one, lineArc_zero]) (hn 0 W.zero)
  · rcases H.run.cov (lt r) with ⟨l', hl', v, hv, e'⟩ | hz
    · exact ⟨l', hl', v, hv, by rw [e', N48_4Fin.sig_lt h]⟩
    · obtain ⟨y', hy', e'⟩ := W.hit _ hz
      exact absurd (by rw [stp_mid S h, e']) (hn y' hy')

/-- The closed lens and the walls. -/
theorem front (hl : l ∈ T) {p : Sph} (hp : p ∈ closure l.room) : p ∈ l.room ∨ ∃ s, ∃ y ∈ Icc (u s l) (w s l), p = pt (lineArc (wl a c s).pos y) := by
  have hv := (H.run.inc l hl).1
  obtain ⟨x, hx, rfl⟩ := hv.2.2.2.1.surjOn hp
  by_cases hx1 : x ∈ half
  · exact .inl (hv.2.1 hx1)
  have hu := fun s => ((H.wal s).uw l hl).le
  rcases N17_2Far.frontier_half_cases (by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨hx, hx1⟩) with rfl | ⟨t, rfl⟩
  · exact .inr ⟨.left, _, ⟨hu _, le_rfl⟩, (H.wal .left).ex l hl⟩
  · by_cases ht : t = 0
    · subst ht; exact .inr ⟨.left, _, ⟨le_rfl, hu _⟩, (by simp only [Complex.ofReal_zero]; exact (H.wal .left).en l hl)⟩
    · obtain ⟨s, h⟩ := N9_3Fin.sign_pos_or ht
      obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ : l.chart (realPt t) ∈ pt '' (lineArc (wl a c s).pos '' Ioo (u s l) (w s l)) :=
        H.bnk s l hl ▸ ⟨_, ⟨t, h, rfl⟩, rfl⟩
      exact .inr ⟨s, y, Ioo_subset_Icc_self hy, e.symm⟩

/-- The walls of a closed lens. -/
theorem wall_cl (hl : l ∈ T) (hy : y ∈ Icc (u s l) (w s l)) : pt (lineArc (wl a c s).pos y) ∈ closure l.room := by
  have hv := (H.run.inc l hl).1
  have m : MapsTo l.chart (closure half) (closure l.room) := hv.2.2.2.1.mapsTo
  rcases hy.1.eq_or_lt with h1 | h1
  · rw [← h1, ← (H.wal s).en l hl]; exact m (StrongMarkov.pt_mem_closure_half' le_rfl)
  rcases hy.2.eq_or_lt with h2 | h2
  · rw [h2, ← (H.wal s).ex l hl]; exact m N48_4Fin.pole_mem
  · obtain ⟨_, ⟨t, -, rfl⟩, e⟩ : pt (lineArc (wl a c s).pos y) ∈ bank l.chart s := H.bnk s l hl ▸ ⟨_, ⟨y, ⟨h1, h2⟩, rfl⟩, rfl⟩
    rw [← e]; exact m (N9_8.realPt_mem_closure_half _)

/-- **The late part of the band.** -/
def lateK (_ : Wls a c T B φ S Z u w P) (V : Lens) : Set Sph :=
  (⋃ s, (fun y => pt (lineArc (wl a c s).pos y)) '' Icc 0 (u s V)) ∪ ⋃ l ∈ {l ∈ T | φ V 1 ≤ φ l 0}, l.room

theorem late_wall (hy : y ∈ Icc 0 (u s V)) : pt (lineArc (wl a c s).pos y) ∈ H.lateK V := .inl (mem_iUnion.2 ⟨s, y, hy, rfl⟩)

theorem late_cl (hV : V ∈ T) (hl : l ∈ T) (h : φ V 1 ≤ φ l 0) : closure l.room ⊆ H.lateK V := fun p hp => by
  rcases H.front hl hp with h1 | ⟨s, y, hy, rfl⟩
  · exact .inr (mem_iUnion₂.2 ⟨l, ⟨hl, h⟩, h1⟩)
  · exact H.late_wall ⟨(H.uI hl s).1.trans hy.1, hy.2.trans ((H.late_iff hV hl s).1 h)⟩

/-- **The late path stays in the late part.** -/
theorem late_path (hV : V ∈ T) (hr : r ∈ Icc (Real.sigmoid (φ V 1)) 1) : pt (stp S r) ∈ H.lateK V := by
  have hrI : r ∈ I := ⟨(Real.sigmoid_nonneg _).trans hr.1, hr.2⟩
  by_cases hn : ∀ y ∈ Z .left, stp S r ≠ lineArc (wl a c .left).pos y
  · obtain ⟨l, hl, v, hv, rfl⟩ := H.off hrI hn
    have h1 : φ V 1 ≤ φ l v := Real.sigmoid_le_iff.1 hr.1
    refine H.late_cl hV hl ?_ (H.run.stp_room hl (Ioo_subset_Icc_self hv))
    by_contra h2
    push Not at h2
    have hB := H.run.toBase
    obtain ⟨v', hv', e⟩ := intermediate_value_Icc hv.1.le ((hB.cont l hl).mono (Icc_subset_Icc_right hv.2.le)) ⟨h2.le, h1⟩
    -- just before the end of `V` both lenses are visited
    have h3 : v' ≠ 0 := fun h => by rw [h] at e; exact h2.ne e
    have hv1 : v' ∈ Ioo (0:ℝ) 1 := ⟨hv'.1.lt_of_ne' h3, hv'.2.trans_lt hv.2⟩
    have hm : max (φ l 0) (φ V 0) < φ V 1 := max_lt h2 (hB.mono V hV i0 i1 one_pos)
    obtain ⟨x, hx1, hx2⟩ := exists_between hm
    obtain ⟨p, hp, ep⟩ := intermediate_value_Ioo zero_le_one (hB.cont V hV) ⟨(le_max_right _ _).trans_lt hx1, hx2⟩
    obtain ⟨q, hq, eq⟩ := intermediate_value_Ioo hv1.1.le ((hB.cont l hl).mono (Icc_subset_Icc_right hv1.2.le)) ⟨(le_max_left _ _).trans_lt hx1, e ▸ hx2⟩
    have e2 := hB.disj l hl V hV ⟨x, ⟨q, ⟨hq.1, hq.2.trans hv1.2⟩, eq⟩, p, hp, ep⟩
    subst e2
    exact absurd h1 (not_le.2 (hB.mono l hl (Ioo_subset_Icc_self hv) i1 hv.2))
  · push Not at hn
    obtain ⟨y, hy, e⟩ := hn
    rw [e]
    have hP := H.pst .left
    refine H.late_wall ⟨((H.wal .left).Zs hy).1, ?_⟩
    rw [← (hP.con r hrI y hy).1 e, ← hP.at1 V hV]
    exact hP.anti.antitoneOn (sI H _) hrI hr.1

end Wls

end IGBlueprint.Lib.N50_2Fin

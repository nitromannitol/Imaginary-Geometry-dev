import IGBlueprint.Lib.N57_2FinTai

/-!
# Node 57.2: a band cut at a separating point

`Trunc Z T X X' a`: the time `a` separates the past and the future of `X`, the curve `X'` is the future, and `T s` is the bank `Z s` up to the point
`X a`. `pre_trunc`: the cut banks are the banks of the future, and their disks are those which the future enters.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)

local notation "I" => unitInterval

variable {Z T : BankPair} {G : Set Chamber} {X X' : Curve} {a : ℝ} {w z : Sph} {C : Chamber}

/-- The banks and the curve after the time `a`. -/
structure Trunc (Z T : BankPair) (X X' : Curve) (a : ℝ) : Prop where
  cut : Cut X.run a
  tail : ∃ τ, Rest X X' a 1 τ
  bank : ∀ s, ∃ b, (Z s).run b = X.run a ∧ ∃ τ, Rest (Z s) (T s) 0 b τ

/-- The chambers which are entered after the time `a`. -/
def late (G : Set Chamber) (X : Curve) (a : ℝ) : Set Chamber := {C ∈ G | a ≤ C.first X}

theorem fmem (c : Curve) (w : Sph) : c.firstTime {w} ∈ I := N4_1.firstTime_mem c _

section Cut

variable (hc : Cut X.run a)
include hc

theorem cutI : a ∈ I := ⟨hc.1.1.le, hc.1.2.le⟩

theorem cut_first : X.firstTime {X.run a} = a := by
  have h1 := N4_1.firstTime_le (c := X) (A := {X.run a}) (cutI hc) rfl
  have h2 := first_run (c := X) (z := X.run a) ⟨a, cutI hc, rfl⟩
  exact (hc.2 _ ⟨(fmem X _).1, h1⟩ a ⟨le_rfl, hc.1.2.le⟩ h2).1

theorem cut_times {t : ℝ} (ht : t ∈ I) (h : a ≤ X.firstTime {X.run t}) : a ≤ t := h.trans (N4_1.firstTime_le ht rfl)

/-- A point of the future was not visited before. -/
theorem cut_later {t : ℝ} (ht : t ∈ Icc a 1) : a ≤ X.firstTime {X.run t} := by
  have ht' : t ∈ I := ⟨hc.1.1.le.trans ht.1, ht.2⟩
  rcases le_total a (X.firstTime {X.run t}) with h | h
  · exact h
  · exact (hc.2 _ ⟨(fmem X _).1, h⟩ t ht (first_run ⟨t, ht', rfl⟩)).1.ge

end Cut

theorem first_inj {c : Curve} {x y : Sph} (hx : x ∈ c.trace) (hy : y ∈ c.trace) (h : c.firstTime {x} = c.firstTime {y}) : x = y := by
  rw [← first_run hx, h, first_run hy]

section Main

variable (h : Pre Z G X) (t : Trunc Z T X X' a)
include h t

theorem bz (s : Side) : X.run a ∈ (Z s).trace := by
  obtain ⟨b, hb, τ, hτ⟩ := t.bank s
  exact ⟨b, hτ.hb, hb⟩

theorem zcon : X.run a ∈ Z.contacts := ⟨bz h t _, bz h t _⟩

theorem xz : X.run a ∈ X.trace := ⟨a, cutI t.cut, rfl⟩

theorem bfirst {s : Side} {b : ℝ} (hb : (Z s).run b = X.run a) (hb' : b ∈ I) : (Z s).firstTime {X.run a} = b := by
  rw [← hb, N15_1.firstTime_run (h.walk s).1 hb']

/-- The banks and the curve run in opposite directions. -/
theorem back_iff {s : Side} (hx : w ∈ (Z s).trace) (hy : z ∈ (Z s).trace) :
    (Z s).firstTime {w} ≤ (Z s).firstTime {z} ↔ X.firstTime {z} ≤ X.firstTime {w} := by
  have h1 := (h.back s).2 w hx z hy
  unfold Curve.precedes at h1
  simpa only [hx, hy, (h.back s).1 hx, (h.back s).1 hy, true_and] using h1

theorem bank_iff {s : Side} {b : ℝ} (hb : (Z s).run b = X.run a) (hb' : b ∈ I) (hw : w ∈ (Z s).trace) :
    (Z s).firstTime {w} ∈ Icc 0 b ↔ a ≤ X.firstTime {w} := by
  have h1 := back_iff h t hw (bz h t s)
  rw [bfirst h t hb hb', cut_first t.cut] at h1
  exact ⟨fun h => h1.1 h.2, fun h => ⟨(fmem _ _).1, h1.2 h⟩⟩

theorem tail_iff (hw : w ∈ X.trace) : w ∈ X'.trace ↔ a ≤ X.firstTime {w} := by
  obtain ⟨τ, hτ⟩ := t.tail
  rw [hτ.trace]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact cut_later t.cut hu
  · intro h1; exact ⟨_, ⟨h1, (fmem X w).2⟩, first_run hw⟩

theorem trunc_iff {s : Side} (hw : w ∈ (Z s).trace) : w ∈ (T s).trace ↔ a ≤ X.firstTime {w} := by
  obtain ⟨b, hb, τ, hτ⟩ := t.bank s
  rw [← bank_iff h t hb hτ.hb hw]
  exact ⟨hτ.first_mem (h.walk s).1, hτ.mem_trace hw⟩

theorem trunc_sub (s : Side) : (T s).trace ⊆ (Z s).trace := by
  obtain ⟨b, hb, τ, hτ⟩ := t.bank s
  exact hτ.trace_sub

theorem contacts_iff : w ∈ T.contacts ↔ w ∈ Z.contacts ∧ a ≤ X.firstTime {w} := by
  constructor
  · intro hw
    have h1 : w ∈ (Z .left).trace := trunc_sub h t _ hw.1
    exact ⟨⟨h1, trunc_sub h t _ hw.2⟩, (trunc_iff h t h1).1 hw.1⟩
  · rintro ⟨hw, h1⟩
    exact ⟨(trunc_iff h t hw.1).2 h1, (trunc_iff h t hw.2).2 h1⟩

theorem trunc_prec {s : Side} {x y : Sph} (hx : x ∈ (Z s).trace) (hx' : a ≤ X.firstTime {x}) (hy : y ∈ (Z s).trace)
    (hy' : a ≤ X.firstTime {y}) : (T s).precedes x y ↔ (Z s).precedes x y := by
  obtain ⟨b, hb, τ, hτ⟩ := t.bank s
  exact hτ.prec hx ((bank_iff h t hb hτ.hb hx).2 hx') hy ((bank_iff h t hb hτ.hb hy).2 hy')

/-- **A chamber is on one side of the cut.** -/
theorem chamber_side (hC : C ∈ G) : C.last X ≤ a ∨ a ≤ C.first X := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  obtain ⟨he, hl, -⟩ := (h.tiled.1 C hC).2
  have hD := h.fit hC
  have hf : ∀ s, (Z s).firstTime {C.leave} ≤ (Z s).firstTime {X.run a} := fun s =>
    (back_iff h t (contact_on s hD.2.1) (bz h t s)).2 (by rw [cut_first t.cut]; exact h1.le)
  have hg : ∀ s, (Z s).firstTime {X.run a} ≤ (Z s).firstTime {C.enter} := fun s =>
    (back_iff h t (bz h t s) (contact_on s hD.1)).2 (by rw [cut_first t.cut]; exact h2.le)
  have e := cut_first t.cut
  rcases between_ends (fun s => (h.walk s).1) hD.2.2.2 (fun s => ⟨contact_on s hD.2.1, bz h t s, hf s⟩)
    (fun s => ⟨bz h t s, contact_on s hD.1, hg s⟩) with h3 | h3
  · rw [h3] at e; exact h1.ne' e
  · rw [h3] at e; exact h2.ne e

theorem late_pts (hC : C ∈ late G X a) : C.enter ∈ Z.contacts ∧ C.leave ∈ Z.contacts ∧ a ≤ C.first X ∧ a ≤ C.last X := by
  have hD := h.fit hC.1
  exact ⟨hD.1, hD.2.1, hC.2, hC.2.trans (h.tiled.1 C hC.1).2.2.2.1.le⟩

theorem trunc_across (hC : C ∈ late G X a) (s : Side) : T.across C s = Z.across C s := by
  obtain ⟨b, hb, τ, hτ⟩ := t.bank s
  obtain ⟨h1, h2, h3, h4⟩ := late_pts h t hC
  exact hτ.between (contact_on s h2) ((bank_iff h t hb hτ.hb (contact_on s h2)).2 h4) (contact_on s h1)
    ((bank_iff h t hb hτ.hb (contact_on s h1)).2 h3) ((h.fit hC.1).2.2.1 s).2.2

theorem trunc_piece {τ : ℝ → ℝ} (hτ : Rest X X' a 1 τ) (hC : C ∈ late G X a) : C.piece X' = C.piece X ∧ C.first X' = τ (C.first X) ∧
    C.last X' = τ (C.last X) ∧ C.enter ∈ X'.trace ∧ C.leave ∈ X'.trace := by
  obtain ⟨-, -, h3, h4⟩ := late_pts h t hC
  obtain ⟨he, hl, h5, -⟩ := (h.tiled.1 C hC.1).2
  have m1 : C.first X ∈ Icc a 1 := ⟨h3, (fmem X _).2⟩
  have m2 : C.last X ∈ Icc a 1 := ⟨h4, (fmem X _).2⟩
  exact ⟨hτ.between he m1 hl m2 h5.le, hτ.first he m1, hτ.first hl m2, hτ.mem_trace he m1, hτ.mem_trace hl m2⟩

/-- **The cut banks are the banks of the future.** -/
theorem pre_trunc : Pre T (late G X a) X' := by
  obtain ⟨τ, hτ⟩ := t.tail
  have hCm : ∀ C : Chamber, (a ≤ C.first X → C.first X ∈ Icc a 1) ∧ (a ≤ C.last X → C.last X ∈ Icc a 1) := fun C =>
    ⟨fun h => ⟨h, (fmem X _).2⟩, fun h => ⟨h, (fmem X _).2⟩⟩
  have hXm : ∀ w, a ≤ X.firstTime {w} → X.firstTime {w} ∈ Icc a 1 := fun w hw => ⟨hw, (fmem X w).2⟩
  have hbk : ∀ s w, w ∈ (Z s).trace → w ∈ X.trace := fun s w hw => (h.back s).1 hw
  have tsub := trunc_sub h t
  have tl : ∀ {s w}, w ∈ (T s).trace → a ≤ X.firstTime {w} := fun {s w} hw => (trunc_iff h t (tsub s hw)).1 hw
  have offc : ∀ {s w}, w ∈ (T s).trace → w ∉ T.contacts → w ∉ Z.contacts := fun hw hn hc => hn ((contacts_iff h t).2 ⟨hc, tl hw⟩)
  refine ⟨fun s => ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun s => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, σ, hσ⟩ := t.bank s
    refine ⟨hσ.simple (h.walk s).1, ?_, ?_⟩
    · rw [hσ.start, hτ.finish]; exact (h.walk s).2.1
    · rw [hσ.finish, hτ.start, hb]
  · intro x hx y hy
    obtain ⟨hx1, hx2⟩ := (contacts_iff h t).1 hx
    obtain ⟨hy1, hy2⟩ := (contacts_iff h t).1 hy
    rw [trunc_prec h t hx1.1 hx2 hy1.1 hy2, trunc_prec h t hx1.2 hx2 hy1.2 hy2]
    exact h.order x hx1 y hy1
  · intro c hc hs
    exact h.thin c hc fun w hw => ((contacts_iff h t).1 (hs hw)).1
  · rintro s w ⟨hw, hwc⟩
    have hn := offc hw hwc
    obtain ⟨C, ⟨hC, h1⟩, h2⟩ := h.edge s w ⟨tsub s hw, hn⟩
    have hL : C ∈ late G X a := by
      refine ⟨hC, (chamber_side h t hC).resolve_left fun h3 => ?_⟩
      obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.walk s).1 (h.fit hC)
      rw [e3] at h1
      obtain ⟨u, hu, rfl⟩ := h1
      have hu' : u ∈ I := ⟨hl.1.trans hu.1.le, hu.2.le.trans he.2⟩
      have h4 : X.firstTime {(Z s).run u} ≤ X.firstTime {(Z s).run l} := (back_iff h t (run_mem _ hl) (run_mem _ hu')).1 (by
        rw [N15_1.firstTime_run (h.walk s).1 hl, N15_1.firstTime_run (h.walk s).1 hu']; exact hu.1.le)
      rw [e1] at h4
      have h5 := le_antisymm (h4.trans h3) (tl hw)
      have h6 := first_inj (hbk s _ (run_mem _ hu')) (xz h t) (h5.trans (cut_first t.cut).symm)
      exact hn (h6 ▸ zcon h t)
    refine ⟨C, ⟨hL, by rw [trunc_across h t hL]; exact h1⟩, fun B hB => h2 B ⟨hB.1.1, ?_⟩⟩
    rw [← trunc_across h t hB.1]; exact hB.2
  · exact fun C hC B hB => h.apart C hC.1 B hB.1
  · intro C hC
    obtain ⟨h1, h2, h3, h4, h5⟩ := trunc_piece h t hτ hC
    obtain ⟨hm, -, -, h6, h7, h8⟩ := h.tiled.1 C hC.1
    obtain ⟨-, -, h9, h10⟩ := late_pts h t hC
    exact ⟨hm, h4, h5, by rw [h2, h3]; exact hτ.mono (hXm _ h9) (hXm _ h10) h6, by rw [h1]; exact h7, by rw [h1]; exact h8⟩
  · intro C hC B hB hne
    obtain ⟨-, h2, h3, -⟩ := trunc_piece h t hτ hC
    obtain ⟨-, h2', h3', -⟩ := trunc_piece h t hτ hB
    obtain ⟨-, -, h9, h10⟩ := late_pts h t hC
    obtain ⟨-, -, h9', h10'⟩ := late_pts h t hB
    unfold Chamber.prior
    rw [h2, h3, h2', h3', hτ.le_iff ((hCm _).2 h10) ((hCm _).1 h9'), hτ.le_iff ((hCm _).2 h10') ((hCm _).1 h9)]
    exact h.tiled.2.1 C hC.1 B hB.1 hne
  · intro p q hp hpq hq
    obtain ⟨u, hu, rfl⟩ := hτ.surj ⟨hp, hpq.le.trans hq⟩
    obtain ⟨v, hv, rfl⟩ := hτ.surj ⟨hp.trans hpq.le, hq⟩
    have huv := (hτ.lt_iff hu hv).1 hpq
    obtain ⟨C, hC, r, hr, hr'⟩ := h.tiled.2.2 u v (hτ.sub hu).1 huv hv.2
    have hL : C ∈ late G X a := ⟨hC, (chamber_side h t hC).resolve_left fun h3 => by linarith [hr.1, hu.1, hr'.2]⟩
    obtain ⟨-, h2, h3, -⟩ := trunc_piece h t hτ hL
    obtain ⟨-, -, h9, h10⟩ := late_pts h t hL
    have hra : r ∈ Icc a 1 := ⟨hu.1.trans hr.1.le, hr.2.le.trans hv.2⟩
    refine ⟨C, hL, τ r, ⟨hτ.mono hu hra hr.1, hτ.mono hra hv hr.2⟩, ?_⟩
    show τ r ∈ Ioo (C.first X') (C.last X')
    rw [h2, h3]
    exact ⟨hτ.mono (hXm _ h9) hra hr'.1, hτ.mono hra (hXm _ h10) hr'.2⟩
  · exact fun w hw => (tail_iff h t (hbk s w (tsub s hw))).2 (tl hw)
  · intro x hx y hy
    have hx1 := tsub s hx
    have hy1 := tsub s hy
    rw [trunc_prec h t hx1 (tl hx) hy1 (tl hy), hτ.prec (hbk s y hy1) (hXm _ (tl hy)) (hbk s x hx1) (hXm _ (tl hx))]
    exact (h.back s).2 x hx1 y hy1
  · intro C hC B hB hne
    obtain ⟨-, h2, h3, -⟩ := trunc_piece h t hτ hC
    obtain ⟨-, h2', h3', -⟩ := trunc_piece h t hτ hB
    obtain ⟨c1, c2, h9, h10⟩ := late_pts h t hC
    obtain ⟨c1', c2', h9', h10'⟩ := late_pts h t hB
    unfold Chamber.prior
    rw [h3, h2', hτ.le_iff ((hCm _).2 h10) ((hCm _).1 h9'), trunc_prec h t c1'.1 h9' c2.1 h10]
    exact h.prior C hC.1 B hB.1 hne
  · intro w hw
    obtain ⟨hw1, hw2⟩ := (contacts_iff h t).1 hw
    have h1 := h.once w hw1
    unfold Curve.visits at h1 ⊢
    obtain ⟨u, hu⟩ := encard_eq_one.1 h1
    have hu' : X.firstTime {w} ∈ X.times w := ⟨fmem X w, first_run (hbk .left w hw1.1)⟩
    rw [hu] at hu'
    have e : X.times w ∩ Icc a 1 = {u} := by
      rw [hu]; exact inter_eq_left.2 (singleton_subset_iff.2 ((mem_singleton_iff.1 hu') ▸ hXm _ hw2))
    rw [hτ.times, e, image_singleton, encard_singleton]
  · rintro w ⟨hw, hwc⟩
    have hwX := hτ.trace_sub hw
    have hw2 := (tail_iff h t hwX).1 hw
    have hn : w ∉ Z.contacts := fun hc => hwc ((contacts_iff h t).2 ⟨hc, hw2⟩)
    have hall : X.times w ⊆ Icc a 1 := fun u hu => ⟨by
      have := cut_times t.cut hu.1 (by rw [hu.2]; exact hw2); exact this, hu.1.2⟩
    have hint : ∀ {C}, C ∈ late G X a → (X'.times w ⊆ C.interval X' ↔ X.times w ⊆ C.interval X) := fun {C} hC => by
      obtain ⟨-, h2, h3, -⟩ := trunc_piece h t hτ hC
      obtain ⟨-, -, h9, h10⟩ := late_pts h t hC
      unfold Chamber.interval
      rw [h2, h3, hτ.times, inter_eq_left.2 hall]
      constructor
      · intro h1 u hu
        have h4 := h1 (mem_image_of_mem τ hu)
        exact ⟨(hτ.le_iff (hXm _ h9) (hall hu)).1 h4.1, (hτ.le_iff (hall hu) (hXm _ h10)).1 h4.2⟩
      · rintro h1 _ ⟨u, hu, rfl⟩
        exact ⟨(hτ.le_iff (hXm _ h9) (hall hu)).2 (h1 hu).1, (hτ.le_iff (hall hu) (hXm _ h10)).2 (h1 hu).2⟩
    obtain ⟨C, ⟨hC, h1, h2⟩, h3⟩ := h.inside w ⟨hwX, hn⟩
    have hL : C ∈ late G X a := by
      refine ⟨hC, (chamber_side h t hC).resolve_left fun h4 => hn ?_⟩
      have h5 := h2 ⟨fmem X w, first_run hwX⟩
      exact first_inj hwX (xz h t) ((le_antisymm (h5.2.trans h4) hw2).trans (cut_first t.cut).symm) ▸ zcon h t
    exact ⟨C, ⟨hL, h1, (hint hL).2 h2⟩, fun B hB => h3 B ⟨hB.1.1, hB.2.1, (hint hB.1).1 hB.2.2⟩⟩
  · intro C hC
    obtain ⟨c1, c2, h9, h10⟩ := late_pts h t hC
    obtain ⟨-, -, h3, f, hf, hfb⟩ := h.fit hC.1
    refine ⟨(contacts_iff h t).2 ⟨c1, h9⟩, (contacts_iff h t).2 ⟨c2, h10⟩, fun s =>
      (trunc_prec h t (contact_on s c2) h10 (contact_on s c1) h9).2 (h3 s), f, hf, fun s => ?_⟩
    rw [trunc_across h t hC]; exact hfb s

end Main

end IGBlueprint.Lib.N57_2Fin

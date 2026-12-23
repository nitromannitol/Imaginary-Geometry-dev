import IGBlueprint.Lib.N57_2FinClo

/-!
# Node 68.1: the band of the beginning of a path

The companion of `N57_2FinTru`: the time `a` separates the past and the future of `X`, the curve `X'` is the past, and `T s` is the bank `Z s` from the
point `X a` on. `pre_early`: these pieces are the banks of the past, and their disks are those which the past has left. `early_ordered`: they form a band.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N57_2Fin (Rest fmem cutI cut_first first_inj exists_rest simple_move band_closed comp_adh disk_rim disk_open disk_conn)

local notation "I" => unitInterval

variable {Z T : BankPair} {G : Set Chamber} {X X' : Curve} {a : ℝ} {w z : Sph} {C : Chamber}

/-- The banks and the curve up to the time `a`. -/
structure Begin (Z T : BankPair) (X X' : Curve) (a : ℝ) : Prop where
  cut : Cut X.run a
  tail : ∃ τ, Rest X X' 0 a τ
  bank : ∀ s, ∃ b, (Z s).run b = X.run a ∧ ∃ τ, Rest (Z s) (T s) b 1 τ

/-- The chambers which are left before the time `a`. -/
def early (G : Set Chamber) (X : Curve) (a : ℝ) : Set Chamber := {C ∈ G | C.last X ≤ a}

section Main

variable (h : Pre Z G X) (t : Begin Z T X X' a)
include h t

theorem bz (s : Side) : X.run a ∈ (Z s).trace := by
  obtain ⟨b, hb, τ, hτ⟩ := t.bank s
  exact ⟨b, hτ.ha, hb⟩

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
    (Z s).firstTime {w} ∈ Icc b 1 ↔ X.firstTime {w} ≤ a := by
  have h1 := back_iff h t (bz h t s) hw
  rw [bfirst h t hb hb', cut_first t.cut] at h1
  exact ⟨fun h => h1.1 h.1, fun h => ⟨h1.2 h, (fmem _ _).2⟩⟩

theorem tail_iff (hw : w ∈ X.trace) : w ∈ X'.trace ↔ X.firstTime {w} ≤ a := by
  obtain ⟨τ, hτ⟩ := t.tail
  rw [hτ.trace]
  constructor
  · rintro ⟨u, hu, e⟩
    have h1 : X.firstTime {w} ≤ u := N4_1.firstTime_le ⟨hu.1, hu.2.trans (cutI t.cut).2⟩ (mem_singleton_iff.2 e)
    exact h1.trans hu.2
  · intro h1; exact ⟨_, ⟨(fmem X w).1, h1⟩, first_run hw⟩

theorem erl_iff {s : Side} (hw : w ∈ (Z s).trace) : w ∈ (T s).trace ↔ X.firstTime {w} ≤ a := by
  obtain ⟨b, hb, τ, hτ⟩ := t.bank s
  rw [← bank_iff h t hb hτ.ha hw]
  exact ⟨hτ.first_mem (h.walk s).1, hτ.mem_trace hw⟩

theorem erl_sub (s : Side) : (T s).trace ⊆ (Z s).trace := by
  obtain ⟨b, hb, τ, hτ⟩ := t.bank s
  exact hτ.trace_sub

theorem contacts_iff : w ∈ T.contacts ↔ w ∈ Z.contacts ∧ X.firstTime {w} ≤ a := by
  constructor
  · intro hw
    have h1 : w ∈ (Z .left).trace := erl_sub h t _ hw.1
    exact ⟨⟨h1, erl_sub h t _ hw.2⟩, (erl_iff h t h1).1 hw.1⟩
  · rintro ⟨hw, h1⟩
    exact ⟨(erl_iff h t hw.1).2 h1, (erl_iff h t hw.2).2 h1⟩

theorem erl_prec {s : Side} {x y : Sph} (hx : x ∈ (Z s).trace) (hx' : X.firstTime {x} ≤ a) (hy : y ∈ (Z s).trace)
    (hy' : X.firstTime {y} ≤ a) : (T s).precedes x y ↔ (Z s).precedes x y := by
  obtain ⟨b, hb, τ, hτ⟩ := t.bank s
  exact hτ.prec hx ((bank_iff h t hb hτ.ha hx).2 hx') hy ((bank_iff h t hb hτ.ha hy).2 hy')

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

theorem early_pts (hC : C ∈ early G X a) : C.enter ∈ Z.contacts ∧ C.leave ∈ Z.contacts ∧ C.first X ≤ a ∧ C.last X ≤ a := by
  have hD := h.fit hC.1
  exact ⟨hD.1, hD.2.1, (h.tiled.1 C hC.1).2.2.2.1.le.trans hC.2, hC.2⟩

theorem erl_across (hC : C ∈ early G X a) (s : Side) : T.across C s = Z.across C s := by
  obtain ⟨b, hb, τ, hτ⟩ := t.bank s
  obtain ⟨h1, h2, h3, h4⟩ := early_pts h t hC
  exact hτ.between (contact_on s h2) ((bank_iff h t hb hτ.ha (contact_on s h2)).2 h4) (contact_on s h1)
    ((bank_iff h t hb hτ.ha (contact_on s h1)).2 h3) ((h.fit hC.1).2.2.1 s).2.2

theorem erl_piece {τ : ℝ → ℝ} (hτ : Rest X X' 0 a τ) (hC : C ∈ early G X a) : C.piece X' = C.piece X ∧ C.first X' = τ (C.first X) ∧
    C.last X' = τ (C.last X) ∧ C.enter ∈ X'.trace ∧ C.leave ∈ X'.trace := by
  obtain ⟨-, -, h3, h4⟩ := early_pts h t hC
  obtain ⟨he, hl, h5, -⟩ := (h.tiled.1 C hC.1).2
  have m1 : C.first X ∈ Icc 0 a := ⟨(fmem X _).1, h3⟩
  have m2 : C.last X ∈ Icc 0 a := ⟨(fmem X _).1, h4⟩
  exact ⟨hτ.between he m1 hl m2 h5.le, hτ.first he m1, hτ.first hl m2, hτ.mem_trace he m1, hτ.mem_trace hl m2⟩

/-- **The cut banks are the banks of the future.** -/
theorem pre_early : Pre T (early G X a) X' := by
  obtain ⟨τ, hτ⟩ := t.tail
  have hCm : ∀ C : Chamber, (C.first X ≤ a → C.first X ∈ Icc 0 a) ∧ (C.last X ≤ a → C.last X ∈ Icc 0 a) := fun C =>
    ⟨fun h => ⟨(fmem X _).1, h⟩, fun h => ⟨(fmem X _).1, h⟩⟩
  have hXm : ∀ w, X.firstTime {w} ≤ a → X.firstTime {w} ∈ Icc 0 a := fun w hw => ⟨(fmem X w).1, hw⟩
  have hbk : ∀ s w, w ∈ (Z s).trace → w ∈ X.trace := fun s w hw => (h.back s).1 hw
  have tsub := erl_sub h t
  have tl : ∀ {s w}, w ∈ (T s).trace → X.firstTime {w} ≤ a := fun {s w} hw => (erl_iff h t (tsub s hw)).1 hw
  have offc : ∀ {s w}, w ∈ (T s).trace → w ∉ T.contacts → w ∉ Z.contacts := fun hw hn hc => hn ((contacts_iff h t).2 ⟨hc, tl hw⟩)
  refine ⟨fun s => ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun s => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, σ, hσ⟩ := t.bank s
    refine ⟨hσ.simple (h.walk s).1, ?_, ?_⟩
    · rw [hσ.start, hτ.finish, hb]
    · rw [hσ.finish, hτ.start]; exact (h.walk s).2.2
  · intro x hx y hy
    obtain ⟨hx1, hx2⟩ := (contacts_iff h t).1 hx
    obtain ⟨hy1, hy2⟩ := (contacts_iff h t).1 hy
    rw [erl_prec h t hx1.1 hx2 hy1.1 hy2, erl_prec h t hx1.2 hx2 hy1.2 hy2]
    exact h.order x hx1 y hy1
  · intro c hc hs
    exact h.thin c hc fun w hw => ((contacts_iff h t).1 (hs hw)).1
  · rintro s w ⟨hw, hwc⟩
    have hn := offc hw hwc
    obtain ⟨C, ⟨hC, h1⟩, h2⟩ := h.edge s w ⟨tsub s hw, hn⟩
    have hL : C ∈ early G X a := by
      refine ⟨hC, (chamber_side h t hC).resolve_right fun h3 => ?_⟩
      obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.walk s).1 (h.fit hC)
      rw [e3] at h1
      obtain ⟨u, hu, rfl⟩ := h1
      have hu' : u ∈ I := ⟨hl.1.trans hu.1.le, hu.2.le.trans he.2⟩
      have h4 : X.firstTime {(Z s).run e} ≤ X.firstTime {(Z s).run u} := (back_iff h t (run_mem _ hu') (run_mem _ he)).1 (by
        rw [N15_1.firstTime_run (h.walk s).1 he, N15_1.firstTime_run (h.walk s).1 hu']; exact hu.2.le)
      rw [e2] at h4
      have h5 := le_antisymm (tl hw) (h3.trans h4)
      have h6 := first_inj (hbk s _ (run_mem _ hu')) (xz h t) (h5.trans (cut_first t.cut).symm)
      exact hn (h6 ▸ zcon h t)
    refine ⟨C, ⟨hL, by rw [erl_across h t hL]; exact h1⟩, fun B hB => h2 B ⟨hB.1.1, ?_⟩⟩
    rw [← erl_across h t hB.1]; exact hB.2
  · exact fun C hC B hB => h.apart C hC.1 B hB.1
  · intro C hC
    obtain ⟨h1, h2, h3, h4, h5⟩ := erl_piece h t hτ hC
    obtain ⟨hm, -, -, h6, h7, h8⟩ := h.tiled.1 C hC.1
    obtain ⟨-, -, h9, h10⟩ := early_pts h t hC
    exact ⟨hm, h4, h5, by rw [h2, h3]; exact hτ.mono (hXm _ h9) (hXm _ h10) h6, by rw [h1]; exact h7, by rw [h1]; exact h8⟩
  · intro C hC B hB hne
    obtain ⟨-, h2, h3, -⟩ := erl_piece h t hτ hC
    obtain ⟨-, h2', h3', -⟩ := erl_piece h t hτ hB
    obtain ⟨-, -, h9, h10⟩ := early_pts h t hC
    obtain ⟨-, -, h9', h10'⟩ := early_pts h t hB
    unfold Chamber.prior
    rw [h2, h3, h2', h3', hτ.le_iff ((hCm _).2 h10) ((hCm _).1 h9'), hτ.le_iff ((hCm _).2 h10') ((hCm _).1 h9)]
    exact h.tiled.2.1 C hC.1 B hB.1 hne
  · intro p q hp hpq hq
    obtain ⟨u, hu, rfl⟩ := hτ.surj ⟨hp, hpq.le.trans hq⟩
    obtain ⟨v, hv, rfl⟩ := hτ.surj ⟨hp.trans hpq.le, hq⟩
    have huv := (hτ.lt_iff hu hv).1 hpq
    obtain ⟨C, hC, r, hr, hr'⟩ := h.tiled.2.2 u v hu.1 huv (hτ.sub hv).2
    have hL : C ∈ early G X a := ⟨hC, (chamber_side h t hC).resolve_right fun h3 => by linarith [hr.2, hv.2, hr'.1]⟩
    obtain ⟨-, h2, h3, -⟩ := erl_piece h t hτ hL
    obtain ⟨-, -, h9, h10⟩ := early_pts h t hL
    have hra : r ∈ Icc 0 a := ⟨hu.1.trans hr.1.le, hr.2.le.trans hv.2⟩
    refine ⟨C, hL, τ r, ⟨hτ.mono hu hra hr.1, hτ.mono hra hv hr.2⟩, ?_⟩
    show τ r ∈ Ioo (C.first X') (C.last X')
    rw [h2, h3]
    exact ⟨hτ.mono (hXm _ h9) hra hr'.1, hτ.mono hra (hXm _ h10) hr'.2⟩
  · exact fun w hw => (tail_iff h t (hbk s w (tsub s hw))).2 (tl hw)
  · intro x hx y hy
    have hx1 := tsub s hx
    have hy1 := tsub s hy
    rw [erl_prec h t hx1 (tl hx) hy1 (tl hy), hτ.prec (hbk s y hy1) (hXm _ (tl hy)) (hbk s x hx1) (hXm _ (tl hx))]
    exact (h.back s).2 x hx1 y hy1
  · intro C hC B hB hne
    obtain ⟨-, h2, h3, -⟩ := erl_piece h t hτ hC
    obtain ⟨-, h2', h3', -⟩ := erl_piece h t hτ hB
    obtain ⟨c1, c2, h9, h10⟩ := early_pts h t hC
    obtain ⟨c1', c2', h9', h10'⟩ := early_pts h t hB
    unfold Chamber.prior
    rw [h3, h2', hτ.le_iff ((hCm _).2 h10) ((hCm _).1 h9'), erl_prec h t c1'.1 h9' c2.1 h10]
    exact h.prior C hC.1 B hB.1 hne
  · intro w hw
    obtain ⟨hw1, hw2⟩ := (contacts_iff h t).1 hw
    have h1 := h.once w hw1
    unfold Curve.visits at h1 ⊢
    obtain ⟨u, hu⟩ := encard_eq_one.1 h1
    have hu' : X.firstTime {w} ∈ X.times w := ⟨fmem X w, first_run (hbk .left w hw1.1)⟩
    rw [hu] at hu'
    have e : X.times w ∩ Icc 0 a = {u} := by
      rw [hu]; exact inter_eq_left.2 (singleton_subset_iff.2 ((mem_singleton_iff.1 hu') ▸ hXm _ hw2))
    rw [hτ.times, e, image_singleton, encard_singleton]
  · rintro w ⟨hw, hwc⟩
    have hwX := hτ.trace_sub hw
    have hw2 := (tail_iff h t hwX).1 hw
    have hn : w ∉ Z.contacts := fun hc => hwc ((contacts_iff h t).2 ⟨hc, hw2⟩)
    have hall : X.times w ⊆ Icc 0 a := fun u hu => ⟨hu.1.1, by
      by_contra hn'
      push Not at hn'
      exact hn'.ne' (t.cut.2 _ ⟨(fmem X w).1, hw2⟩ u ⟨hn'.le, hu.1.2⟩ ((first_run hwX).trans hu.2.symm)).2⟩
    have hint : ∀ {C}, C ∈ early G X a → (X'.times w ⊆ C.interval X' ↔ X.times w ⊆ C.interval X) := fun {C} hC => by
      obtain ⟨-, h2, h3, -⟩ := erl_piece h t hτ hC
      obtain ⟨-, -, h9, h10⟩ := early_pts h t hC
      unfold Chamber.interval
      rw [h2, h3, hτ.times, inter_eq_left.2 hall]
      constructor
      · intro h1 u hu
        have h4 := h1 (mem_image_of_mem τ hu)
        exact ⟨(hτ.le_iff (hXm _ h9) (hall hu)).1 h4.1, (hτ.le_iff (hall hu) (hXm _ h10)).1 h4.2⟩
      · rintro h1 _ ⟨u, hu, rfl⟩
        exact ⟨(hτ.le_iff (hXm _ h9) (hall hu)).2 (h1 hu).1, (hτ.le_iff (hall hu) (hXm _ h10)).2 (h1 hu).2⟩
    obtain ⟨C, ⟨hC, h1, h2⟩, h3⟩ := h.inside w ⟨hwX, hn⟩
    have hL : C ∈ early G X a := by
      refine ⟨hC, (chamber_side h t hC).resolve_right fun h4 => hn ?_⟩
      have h5 := h2 ⟨fmem X w, first_run hwX⟩
      exact first_inj hwX (xz h t) ((le_antisymm hw2 (h4.trans h5.1)).trans (cut_first t.cut).symm) ▸ zcon h t
    exact ⟨C, ⟨hL, h1, (hint hL).2 h2⟩, fun B hB => h3 B ⟨hB.1.1, hB.2.1, (hint hB.1).1 hB.2.2⟩⟩
  · intro C hC
    obtain ⟨c1, c2, h9, h10⟩ := early_pts h t hC
    obtain ⟨-, -, h3, f, hf, hfb⟩ := h.fit hC.1
    refine ⟨(contacts_iff h t).2 ⟨c1, h9⟩, (contacts_iff h t).2 ⟨c2, h10⟩, fun s =>
      (erl_prec h t (contact_on s c2) h10 (contact_on s c1) h9).2 (h3 s), f, hf, fun s => ?_⟩
    rw [erl_across h t hC]; exact hfb s

end Main

/-- **The band of the beginning is a band.** -/
theorem early_ordered (h : Z.ordered X) (t : Begin Z T X X' a) : T.ordered X' ∧ T.disks = early Z.disks X a ∧ T.closed ⊆ Z.closed := by
  have hP := pre_of_ordered h
  have hT := pre_early hP t
  have hd := disks_eq hT
  have hrim : T.rim ⊆ Z.rim := union_subset_union (erl_sub hP t _) (erl_sub hP t _)
  have hdZ : T.disks ⊆ Z.disks := fun C hC => (hd ▸ hC : C ∈ early Z.disks X a).1
  have hsub : T.closed ⊆ Z.closed := union_subset_union (biUnion_subset_biUnion_left hdZ) hrim
  refine ⟨ordered_of hT (band_closed T) ?_, hd, hsub⟩
  have hcon := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hfr := h.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨q, hq⟩ := hcon.nonempty
  have hsub' : Z.closedᶜ ⊆ T.closedᶜ := compl_subset_compl.2 hsub
  refine ⟨⟨q, hsub' hq⟩, isPreconnected_of_forall q fun p hp => ?_⟩
  suffices hqp : q ∈ connectedComponentIn T.closedᶜ p from
    ⟨_, connectedComponentIn_subset _ _, hqp, mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩
  set V := connectedComponentIn T.closedᶜ p with hV
  have hVo : IsOpen V := (band_closed T).isOpen_compl.connectedComponentIn
  have hpV : p ∈ V := mem_connectedComponentIn hp
  by_cases hm : (V ∩ Z.closedᶜ).Nonempty
  · obtain ⟨v, hv, hv'⟩ := hm
    have h1 := hcon.isPreconnected.subset_connectedComponentIn hv' hsub'
    rw [← connectedComponentIn_eq hv] at h1
    exact h1 hq
  exfalso
  have hVZ : V ⊆ Z.closed := fun v hv => by_contra fun h1 => hm ⟨v, hv, h1⟩
  have hVr : ∀ v ∈ V, v ∉ Z.rim := fun v hv h1 => by
    rw [← hfr] at h1
    exact h1.2 (interior_maximal hVZ hVo hv)
  obtain ⟨C, hC, hpC⟩ := mem_iUnion₂.1 ((hVZ hpV).resolve_right (hVr p hpV))
  have hCT : C ∉ T.disks := fun h1 => hp (Or.inl (mem_iUnion₂.2 ⟨C, h1, hpC⟩))
  have hCU : C.U ⊆ T.closedᶜ := by
    intro v hv hv'
    rcases hv' with h1 | h1
    · obtain ⟨B, hB, hvB⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (hP.apart C hC B (hdZ hB) fun e => hCT (e ▸ hB)) hv hvB
    · exact disjoint_left.1 (disk_rim h hC) hv (hrim h1)
  have hCV : C.U ⊆ V := (disk_conn hC).isPreconnected.subset_connectedComponentIn hpC hCU
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.1 .left).1 hC
  have hu : (l + e) / 2 ∈ Ioo l e := ⟨by linarith, by linarith⟩
  set w := (Z .left).run ((l + e) / 2) with hw
  have hwe : w ∈ (Z.across C .left).openTrace := e3 ▸ mem_image_of_mem _ hu
  have hwz : w ∈ (Z .left).trace := across_sub hC (open_sub _ hwe)
  have hwn := edge_free (fun s => (h.1 s).1) h.2.1 hC hwe
  have hwT : w ∉ T.closed := by
    rintro (h1 | h1)
    · obtain ⟨B, hB, hvB⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (disk_rim h (hdZ hB)) hvB (Or.inl hwz)
    · have hwl : w ∈ (T .left).trace := by
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd ⟨hwz, erl_sub hP t _ h1⟩ hwn
      obtain ⟨B, ⟨hB, h2⟩, -⟩ := hT.edge .left w ⟨hwl, fun hc => hwn ((contacts_iff hP t).1 hc).1⟩
      rw [erl_across hP t hB] at h2
      exact hCT (hd ▸ (edge_unique (fun s => (h.1 s).1) h.2.1 hC hB.1 hwe h2 ▸ hB))
  exact hVr w (comp_adh (closure_mono hCV (frontier_subset_closure (across_open hC hwe))) hwT hp) (Or.inl hwz)


end IGBlueprint.Lib.N68_1Fin

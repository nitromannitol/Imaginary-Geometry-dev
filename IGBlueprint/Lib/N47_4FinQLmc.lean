import IGBlueprint.Lib.N47_4FinQLmb

/-!
# Node 47.4: the limit of late bands, part 3

* `W_cell`: the union `W` of the last cells is a cell of the limit, with ends zero and the first contact. Its chart comes from `strip_sides`; the sides are
  right since they are so for the late cells (`side_agree`).
* `cases`: the other cells have their ends on the circle, so they are cells of all late bands.
* `weak`: the walks with their cells satisfy `Weak`. `closed_eq`: the closed limit is the trace of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (edge_times edge_free edge_unique free_point prec_iff contact_on disk_ne mem0 mem1 run_mem prec_eq prec_total)
open IGBlueprint.Lib.N64_5Fin (Trk Loop strip_sides side_agree Weak)

local notation "I" => unitInterval

variable {K τ : ℝ} {X : Curve} {Z Y : BankPair} {V : Region} {s s' : Side} {w p q e : Sph} {C T : Chamber} {f : SphereMap}

namespace Lm

variable (h : Lm K X Z)
include h

theorem walk_disc : (Z s).trace ⊆ closure disc := fun w hw => by
  by_cases h0 : w = pt 0
  · rw [h0]; exact subset_closure zero_disc
  obtain ⟨τ, Y, V, -, h2, y⟩ := h.off h0 one_pos
  have h1 := (h.trace_iff y h2).1 hw
  exact y.bnd.band.2.2.1 (Or.inr (by cases s; exacts [Or.inl h1, Or.inr h1]))

theorem order : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y := by
  intro x hx p hp
  by_cases hx0 : x = pt 0
  · subst hx0; rw [h.zero_prec, h.zero_prec]; exact iff_of_true hp.1 hp.2
  by_cases hp0 : p = pt 0
  · subst hp0; rw [h.prec_zero, h.prec_zero]
  obtain ⟨τ, Y, V, -, -, y⟩ := h.late univ univ_mem 0 one_pos
  have hxV : x ∉ V := fun hh => hx0 (h.inner hx (y.sub hh))
  have hpV : p ∉ V := fun hh => hp0 (h.inner hp (y.sub hh))
  rw [h.prec_iff' y hxV, h.prec_iff' y hxV]
  exact y.bnd.order x ((h.con_iff y hxV).1 hx) p ((h.con_iff y hpV).1 hp)

theorem enter_out (hC : C ∈ Z.disks) : C.enter ∉ disc := fun hd => by
  have h1 := h.inner hC.1 hd
  have h2 := hC.2.2.1 .left
  rw [h1, h.prec_zero] at h2
  exact disk_ne hC (h2.trans h1.symm)

variable (he : Frs K X Z e)
include he

theorem beg_loop : Loop (beg Z e .left) (beg Z e .right) := by
  have h1 := fun s => h.beg_arc he (s := s)
  refine ⟨(h1 _).simple, (h1 _).simple, (h1 _).start.trans (h1 _).start.symm, (h1 _).finish.trans (h1 _).finish.symm, disjoint_left.2 fun q hq hq' => ?_⟩
  obtain ⟨a1, a2, a3⟩ := (h.beg_open he).1 hq
  obtain ⟨b1, -, -⟩ := (h.beg_open he).1 hq'
  exact a3 (prec_eq a1 (he.least q ⟨a1.1, b1.1⟩ a2 .left))

/-- **The sides of the chart of the last cell.** -/
theorem sides (hf : StripChart f (Wd K X Z) (pt 0) e) (hb : bank f s' = (beg Z e s).openTrace) : s = s' := by
  obtain ⟨Y, τ, V, T, -, -, y⟩ := h.lst univ_mem one_pos
  obtain ⟨g, hg, hgb⟩ := y.mem.2.2.2
  have hY := y.lt.bnd.simple s
  obtain ⟨φ, a, b, hφ⟩ := exists_clk (h.simple s) hY (y.lt.tail s)
  obtain ⟨t, ht, e1, e2, -, -⟩ := h.beg_time he (s := s)
  have htI : t ∈ I := ⟨ht.1.le, ht.2⟩
  have hat : a < t := (hφ.late htI (by rw [e1]; exact fun hh => he.out (y.lt.sub hh))).1
  obtain ⟨l, hl, m, hm, hlm, k1, k2, -⟩ := edge_times hY y.mem
  have hl0 : l = 0 := hY hl mem0 (by rw [k1, y.leave, y.lt.bnd.start s])
  have hta : t ∈ Icc a 1 := ⟨hat.le, ht.2⟩
  have hmt : φ t = m := hY (hφ.mem hta) hm (by rw [hφ.run t hta, e1, k2, he.last y])
  have harc : Y.across T s = (Y s).part l m := by
    show (Y s).between T.leave T.enter = _
    unfold Curve.between
    rw [← k1, ← k2, N15_1.firstTime_run hY hl, N15_1.firstTime_run hY hm]
  set t1 := (2 * a + t) / 3 with ht1
  set t2 := (a + 2 * t) / 3 with ht2
  have o1 : a < t1 := by rw [ht1]; linarith
  have o2 : t1 < t2 := by rw [ht1, ht2]; linarith
  have o3 : t2 < t := by rw [ht2]; linarith
  have m1 : t1 ∈ Icc a 1 := ⟨o1.le, (o2.trans o3).le.trans ht.2⟩
  have m2 : t2 ∈ Icc a 1 := ⟨(o1.trans o2).le, o3.le.trans ht.2⟩
  have q1 : φ t1 < φ t2 := hφ.mono m1 m2 o2
  have q0 : l < φ t1 := by rw [hl0]; exact hφ.hb.1.trans (hφ.zero ▸ hφ.mono ⟨le_rfl, hφ.ha.2.le⟩ m1 o1)
  have q2 : φ t2 < m := hmt ▸ hφ.mono m2 hta o3
  obtain ⟨χ, P⟩ := Trk.of_part (h.simple s) mem0 htI ht.1
  obtain ⟨χ', Q⟩ := Trk.of_part hY hl hm hlm
  have R : Trk id (Z s) t1 t2 (Y s) (φ t1) (φ t2) φ := ⟨o2, hφ.inI m1, hφ.inI m2, hφ.mem m1, hφ.mem m2, hφ.cont.mono (Icc_subset_Icc m1.1 m2.2),
    hφ.mono.mono (Icc_subset_Icc m1.1 m2.2), rfl, rfl, fun x hx => hφ.run x ⟨m1.1.trans hx.1, hx.2.trans m2.2⟩⟩
  have P1 := P.sub (x := t1) (y := t2) ⟨hφ.ha.1.le.trans o1.le, (o2.trans o3).le⟩ ⟨(hφ.inI m2).1, o3.le⟩ o2
  have Q1 := Q.sub (x := φ t1) (y := φ t2) ⟨q0.le, (q1.trans q2).le⟩ ⟨(q0.trans q1).le, q2.le⟩ q1
  obtain ⟨ψ, Q2⟩ := Q1.inv
  obtain ⟨ψ', R2⟩ := R.inv
  have F := (Q2.comp R2).comp P1
  have u1 := Q.mapsO (t := φ t1) ⟨q0, q1.trans q2⟩
  have u2 := Q.mapsO (t := φ t2) ⟨q0.trans q1, q2⟩
  have v1 := P.mapsO (t := t1) ⟨hφ.ha.1.trans o1, o2.trans o3⟩
  have v2 := P.mapsO (t := t2) ⟨hφ.ha.1.trans (o1.trans o2), o3⟩
  have ha := N47_2Fin.part_arc hY hl hm hlm
  have hb' := h.beg_arc he (s := s)
  rw [← e2] at F
  refine side_agree ha.simple hb'.simple (by rw [ha.start, ha.finish, k1, k2]; exact hg) (by rw [hgb s, harc])
    (by rw [hb'.start, hb'.finish]; exact hf) hb (show T.U ⊆ Wd K X Z from fun w hw => ⟨Y, τ, V, T, y, hw⟩) (fun hh => N47_2Fin.pole_cdisc (h.W_disc hh)) F u1.1 u2.2 v1.1 v2.2

/-- **The union of the last cells is a cell of the limit.** -/
theorem W_cell : (⟨Wd K X Z, e, pt 0⟩ : Chamber) ∈ Z.disks := by
  have hsub : ∀ s, (beg Z e s).trace ⊆ (Z s).trace := fun s q hq => ((h.beg_mem he).1 hq).1
  have hW := disjoint_union_right.1 h.W_rim
  have hpo : ∀ s, pole ∉ (beg Z e s).trace := fun s hh => N47_2Fin.pole_cdisc (h.walk_disc (hsub s hh))
  obtain ⟨-, f, hf, hb⟩ := strip_sides (p := pole) (h.beg_loop he) h.W_region (h.W_front he)
    (disjoint_union_right.2 ⟨hW.1.mono_right (hsub _), hW.2.mono_right (hsub _)⟩) (fun hh => N47_2Fin.pole_cdisc (h.W_disc hh)) (hpo _) (hpo _)
  rw [(h.beg_arc he).start, (h.beg_arc he).finish] at hf
  refine ⟨he.con, h.zero_mem, fun s => h.zero_prec.2 (contact_on s he.con), f, hf, ?_⟩
  rcases hb with hb | hb
  · intro s; cases s; exacts [hb.1, hb.2]
  · exact absurd (h.sides he hf hb.1) (by decide)

/-- The other cells have both ends on the circle. -/
theorem cases (hC : C ∈ Z.disks) : C = ⟨Wd K X Z, e, pt 0⟩ ∨ C.leave ∉ disc := by
  by_cases hd : C.leave ∈ disc
  swap
  · exact Or.inr hd
  left
  have key : ∀ {C : Chamber}, C ∈ Z.disks → C.leave = pt 0 → ∃ e ∈ I, 0 < e ∧ (Z.across C .left).openTrace = (Z .left).run '' Ioo 0 e := fun {C} hC h1 => by
    obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.simple .left) hC
    have : l = 0 := h.simple .left hl mem0 (by rw [e1, h1, h.start])
    subst this
    exact ⟨e, he, hle, e3⟩
  obtain ⟨a, ha, h0, h3⟩ := key hC (h.inner hC.2.1 hd)
  obtain ⟨a', ha', h0', h3'⟩ := key (h.W_cell he) rfl
  have hm : 0 < min a a' := lt_min h0 h0'
  refine edge_unique (s := .left) (w := (Z .left).run (min a a' / 2)) h.simple h.order hC (h.W_cell he) ?_ ?_
  · rw [h3]; exact ⟨_, ⟨by linarith, by linarith [min_le_left a a']⟩, rfl⟩
  · rw [h3']; exact ⟨_, ⟨by linarith, by linarith [min_le_right a a']⟩, rfl⟩

/-- Cells do not meet the walks. -/
theorem cell_walk (hC : C ∈ Z.disks) (hw : w ∈ C.U) : w ∉ (Z s).trace := by
  rcases h.cases he hC with rfl | hl
  · intro hh
    exact disjoint_left.1 h.W_rim hw (by cases s; exacts [Or.inl hh, Or.inr hh])
  · have hY : ∀ {Y τ V}, Lt K X Z Y τ V → w ∈ Y.occupied := fun y => mem_iUnion₂.2 ⟨C, (h.new y hC hl (h.enter_out hC)).1, hw⟩
    have h0 : w ≠ pt 0 := fun e' => by
      obtain ⟨τ, Y, V, -, -, y⟩ := h.late univ univ_mem 0 one_pos
      exact h.zero_off y (e' ▸ Or.inl (hY y))
    obtain ⟨τ, Y, V, -, h2, y⟩ := h.off h0 one_pos
    intro hh
    have h1 := (h.trace_iff y h2).1 hh
    exact disjoint_left.1 y.bnd.occ_rim (hY y) (by cases s; exacts [Or.inl h1, Or.inr h1])

/-- **The walks with their cells.** -/
theorem weak : Weak Z := by
  refine ⟨h.simple, fun s => (h.start s).trans (h.start .left).symm, fun s => (h.finish s).trans (h.finish .left).symm, h.order, ?_, ?_, ?_⟩
  · intro s l hl r hr hlr
    -- a piece away from zero
    set m := (l + r) / 2 with hm
    have hm0 : 0 < m := by rw [hm]; linarith [hl.1]
    have hmI : m ∈ I := ⟨hm0.le, by rw [hm]; linarith [hl.2, hr.2]⟩
    have hcl : IsClosed ((Z s).run '' Icc m 1) := (isCompact_Icc.image (N17_2Window.continuous_run (Z s))).isClosed
    have h0 : pt 0 ∉ (Z s).run '' Icc m 1 := by
      rintro ⟨t, ht, e1⟩
      have := h.simple s ⟨hm0.le.trans ht.1, ht.2⟩ mem0 (e1.trans (h.start s).symm)
      linarith [ht.1]
    obtain ⟨τ, Y, V, -, h2, y⟩ := h.late _ (hcl.isOpen_compl.mem_nhds h0) 0 one_pos
    obtain ⟨φ, a, b, hφ⟩ := exists_clk (h.simple s) (y.bnd.simple s) (y.tail s)
    have hV : ∀ t ∈ Icc m 1, (Z s).run t ∉ V := fun t ht hh => h2 hh ⟨t, ht, rfl⟩
    have ha : ∀ t ∈ Icc m 1, t ∈ Icc a 1 := fun t ht => Ioc_subset_Icc_self (hφ.late ⟨hm0.le.trans ht.1, ht.2⟩ (hV t ht))
    have hmm : m ∈ Icc m 1 := ⟨le_rfl, hmI.2⟩
    have hmr : m < r := by rw [hm]; linarith
    have hrm : r ∈ Icc m 1 := ⟨hmr.le, hr.2⟩
    obtain ⟨u, hu, hn⟩ := free_point (y.bnd.simple s) y.bnd.band.1.2.2.1 (hφ.mem (ha m hmm)) (hφ.mem (ha r hrm)) (hφ.mono (ha m hmm) (ha r hrm) hmr)
    have h3 : (Y s).run u ∈ (Y s).run '' Ioo (φ m) (φ r) := ⟨u, hu, rfl⟩
    rw [← hφ.image_Ioo (ha m hmm) (ha r hrm)] at h3
    obtain ⟨t, ht, e1⟩ := h3
    have ht' : t ∈ Icc m 1 := ⟨ht.1.le, ht.2.le.trans hr.2⟩
    refine ⟨t, ⟨by have := ht.1; rw [hm] at this; linarith, ht.2⟩, fun hc => hn ?_⟩
    rw [← e1]; exact (h.con_iff y (hV t ht')).1 hc
  · intro s t ht hn
    set z := (Z s).run t with hz
    have hzt : z ∈ (Z s).trace := run_mem _ ht
    have h0 : z ≠ pt 0 := fun e' => hn (e' ▸ h.zero_mem)
    obtain ⟨τ, Y, V, -, h2, y⟩ := h.off h0 one_pos
    obtain ⟨C, ⟨hC, h3⟩, -⟩ := y.bnd.band.1.2.2.2.1 s z ⟨(h.trace_iff y h2).1 hzt, fun hh => hn ((h.con_iff y h2).2 hh)⟩
    by_cases hl : C.leave ∈ disc
    · refine ⟨_, h.W_cell he, h.last_edge he ⟨y, hC, y.bnd.inner hC.2.1 hl⟩ h3 h2⟩
    · obtain ⟨h4, h5⟩ := h.old y hC hl
      exact ⟨C, h4, by rw [h5 s]; exact h3⟩
  · intro C hC
    exact ⟨fun hh => h.cell_walk he (s := .left) hC hh (run_mem _ mem0), fun hh => h.cell_walk he (s := .left) hC hh (run_mem _ mem1)⟩

/-- **The closed limit is the trace of the path.** -/
theorem closed_eq : Z.closed = X.trace := by
  have hYX : ∀ {Y τ V}, Lt K X Z Y τ V → Y.closed ⊆ X.trace := fun {Y τ V} y => by
    rw [h.band_eq y]; exact image_mono (Icc_subset_Icc_right y.time.2.le)
  apply Subset.antisymm
  · rintro w (hw | hw)
    · obtain ⟨C, hC, hw⟩ := mem_iUnion₂.1 hw
      rcases h.cases he hC with rfl | hl
      · obtain ⟨Y, τ, V, T, y, hw⟩ := hw
        exact hYX y.lt (Or.inl (mem_iUnion₂.2 ⟨T, y.mem, hw⟩))
      · obtain ⟨τ, Y, V, -, -, y⟩ := h.late univ univ_mem 0 one_pos
        exact hYX y (Or.inl (mem_iUnion₂.2 ⟨C, (h.new y hC hl (h.enter_out hC)).1, hw⟩))
    · by_cases h0 : w = pt 0
      · exact ⟨1, mem1, h.stop.trans h0.symm⟩
      · obtain ⟨τ, Y, V, -, h2, y⟩ := h.off h0 one_pos
        exact hYX y (Or.inr (hw.imp (h.trace_iff y h2).1 (h.trace_iff y h2).1))
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1, h.stop]; exact Or.inr (Or.inl h.zero_mem.1)
    · obtain ⟨τ, Y, V, h3, h2, y⟩ := h.off (h.zero t ⟨ht.1, h1⟩) h1
      have h4 : X.run t ∈ Y.closed := by rw [h.band_eq y]; exact ⟨t, ⟨ht.1, h3.le⟩, rfl⟩
      rcases h4 with h4 | h4
      · obtain ⟨C, hC, hw⟩ := mem_iUnion₂.1 h4
        by_cases hl : C.leave ∈ disc
        · exact Or.inl (mem_iUnion₂.2 ⟨_, h.W_cell he, _, _, _, _, ⟨y, hC, y.bnd.inner hC.2.1 hl⟩, hw⟩)
        · exact Or.inl (mem_iUnion₂.2 ⟨C, (h.old y hC hl).1, hw⟩)
      · exact Or.inr (h4.imp (h.trace_iff y h2).2 (h.trace_iff y h2).2)

end Lm

end IGBlueprint.Lib.N47_4Fin

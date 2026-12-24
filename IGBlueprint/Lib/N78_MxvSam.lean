import IGBlueprint.Lib.N78_MwdCom
import IGBlueprint.Lib.N78_MxiLns
import IGBlueprint.Lib.N78_MxiGat
import IGBlueprint.Lib.N78_RcvArr

/-!
# Node 78.1, `WorldStep`: on `Base` the two seeds are in one lens of the held path

`single`: a path comes to the end of its auxiliary once from its arrival on. `off_other`: this end is not on the other path.
**`same_gap`**: two lenses of the gap of the held path which hold the two seeds are equal. Else let `c` be the end of the earlier one. The path of its seed goes
through `c` after its arrival (`ahead`), so `c` is on its line. The other path is in `c` before its arrival (`behind`), so `c` is in the region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mxv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N29_5Fin (lineArc lt)
open IGBlueprint.Lib.N77_5Second (Span gap triple_of)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid inner)
open IGBlueprint.Lib.N78_SlnFin (phys ex_translate)
open IGBlueprint.Lib.N78_Mxi (sub_phys phys_off closure_sub arr aux_open)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

variable {e : Exp} {j : Bool} {x : DirectedPair} {γ : Ray × Ray} {a b : Passage} {n m : Lens}

/-- **One visit**: from its arrival on the path is only once at the end of its auxiliary. -/
theorem single (hB : Base e x γ) (i : Bool) {t : ℝ} (ht : t ∈ Icc (arrive e x γ i) 1) (h : (pr x i).run t = (aux e x γ i).finish) :
    t = arrive e x γ i := by
  obtain ⟨h1, h2, -, -, -, -, h7, -⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, b8, -, -, -, -, ⟨τ, hτ, eτ⟩, -, -, -, b17, -⟩ := h7 i
  obtain ⟨φJ, φP, mJ, sJ, -, -, mP, -, P0, sP, -, hr⟩ := line_clock e x γ i b8
  obtain ⟨hA, eA⟩ := arrive_mem e x γ i b8
  set A := arrive e x γ i with hAd
  by_contra hne
  have hlt : A < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
  have hd : 0 < 1 - A := by linarith [ht.2]
  have hJ : ∀ {r}, r ∈ I → (1 + φP r) / 2 ∈ I := fun {r} hr => ⟨by linarith [(sP hr).1], by linarith [(sP hr).2]⟩
  have key : ∀ {r}, r ∈ I → (pr x i).run (A + (1 - A) * r) = (aux e x γ i).finish → φJ ((1 + φP r) / 2) = τ := fun {r} hrI e1 => by
    have h3 : φJ ((1 + φP r) / 2) ∈ (line e x γ i).times ((line e x γ i).run τ) := ⟨sJ (hJ hrI), by rw [eτ, ← e1]; exact hr r hrI⟩
    rw [b17 τ hτ] at h3
    exact h3
  have hpr := N78_Mwd.pr_proper h1 h2 i
  have hsf : (pr x i).start ≠ (pr x i).finish := by rw [hpr.1, hpr.2.1]; exact OnePoint.coe_ne_infty _
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have e0 : φJ ((1 + φP 0) / 2) = τ := key h0 (by rw [mul_zero, add_zero]; exact eA)
  have hrt : (t - A) / (1 - A) ∈ I := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  have e1 : φJ ((1 + φP ((t - A) / (1 - A))) / 2) = τ := key hrt (by rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]; exact h)
  obtain ⟨v, hv1, hv2, hv⟩ := N38_1Fin.no_pause hsf (s := ⟨A, hA⟩) (t := ⟨t, hA.1.trans ht.1, ht.2⟩) hlt
  have hv1 : A ≤ (v : ℝ) := hv1
  have hv2 : (v : ℝ) ≤ t := hv2
  refine hv ?_
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
  show (pr x i).run v = (pr x i).run A
  have hrv : ((v : ℝ) - A) / (1 - A) ∈ I := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith [v.2.2])⟩
  have hle : ((v : ℝ) - A) / (1 - A) ≤ (t - A) / (1 - A) := (div_le_div_iff_of_pos_right hd).2 (by linarith)
  have e2 : φJ ((1 + φP (((v : ℝ) - A) / (1 - A))) / 2) = τ := le_antisymm
    (by rw [← e1]; exact mJ (hJ hrv) (hJ hrt) (by linarith [mP hrv hrt hle]))
    (by rw [← e0]; exact mJ (hJ h0) (hJ hrv) (by linarith [mP h0 hrv hrv.1]))
  have h4 := hr _ hrv
  rw [e2, mul_div_cancel₀ _ hd.ne', add_sub_cancel] at h4
  rw [← h4, eτ, eA]

/-- The end of an auxiliary is not on the other line. -/
theorem off_line (hB : Base e x γ) (i : Bool) : (aux e x γ i).finish ∉ (line e x γ (!i)).trace := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, b13, -, -, b16, -⟩ := h7 i
  exact disjoint_left.1 b16 b13

/-- The end of an auxiliary is not on the other path. -/
theorem off_other (hB : Base e x γ) (i : Bool) : (aux e x γ i).finish ∉ (pr x (!i)).trace := by
  rintro ⟨t, ht, et⟩
  have δ : Decor := ⟨fun _ _ => default, fun _ => 0⟩
  rcases lt_or_ge t (arrive e x γ (!i)) with h | h
  · exact N78_Mxi.finish_off (δ := δ) hB i (by rw [← et]; exact N78_Mxi.inside hB (!i) t ⟨ht.1, h⟩)
  · exact off_line hB i (by rw [(arr hB (!i)).2.2]; exact Or.inr ⟨t, ⟨h, ht.2⟩, et⟩)

/-- The end of the auxiliary of a seed in the lens `n`: on the held path it is on a wall, on the moving path it is in the lens. -/
theorem finish_in (hB : Base e x γ) (h : orderedLifts a b (pr x j, pr x (!j))) (hn : n.incident a (a.translate 1)) {s t s' t' : ℝ}
    (S : Span n a s t) (S' : Span n (a.translate 1) s' t') {i : Bool} (hz : pt (e.seed i) ∈ phys n) :
    (i = j ∧ (aux e x γ i).finish ∈ ex a '' Icc s t ∪ ex a '' Icc s' t') ∨ (i = !j ∧ (aux e x γ i).finish ∈ phys n) := by
  obtain ⟨c1, c2, c3⟩ := aux_open hB i
  have hstart : (aux e x γ i).run 0 = pt (e.seed i) := by
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
    exact (h7 i).2.2.2.2.1
  have hsub := sub_phys h hn c1 (c2.mono_right (by rw [N78_Mwd.pr_union x j]; exact subset_union_left))
    ⟨_, ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩, by rw [hstart]; exact hz⟩
  have h1 := closure_sub h hn S S' (closure_mono hsub c3)
  have h2 : (aux e x γ i).finish ∈ (pr x i).trace := ⟨_, (arr hB i).1, (arr hB i).2.1⟩
  have hw : ex a '' Icc s t ∪ ex a '' Icc s' t' ⊆ (pr x j).trace := by
    rw [N78_Mxi.lifts_trace h.1]
    exact union_subset (image_mono (Icc_subset_Icc S.s0.1 S.t1.2)) (image_mono (Icc_subset_Icc S'.s0.1 S'.t1.2))
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · exact Or.inl ⟨rfl, h1.resolve_left fun h3 => disjoint_left.1 (phys_off h hn) h3 h2⟩
  · refine Or.inr ⟨rfl, h1.resolve_right fun h3 => off_other hB (!j) ?_⟩
    rw [Bool.not_not]; exact hw h3

/-- A point of the moving path in the lens has a time in the span of the lens. -/
theorem time_in {F M : Curve} (h : orderedLifts a b (F, M)) (hn : n.incident a (a.translate 1)) {p q : ℝ} (Sb : Span n b p q) {z : Sph}
    (hz : z ∈ phys n) (hzM : z ∈ M.trace) : ∃ u ∈ Icc p q, ex b u = z := by
  obtain ⟨T, -, hp⟩ := triple_of h
  rw [N78_Mxi.lifts_trace h.2.1] at hzM
  obtain ⟨x, hx, rfl⟩ := hzM
  have hoff := disjoint_left.1 (phys_off h hn) hz
  obtain ⟨v', ⟨v, hv, rfl⟩, e⟩ := hz
  obtain ⟨hx', e'⟩ := inner hx (Complex.exp_ne_zero _) e.symm
  have hn' : b.pos (lt x) ∉ range a.pos ∪ range (a.translate 1).pos := by
    have key : ∀ y, ex b x ≠ ex a y ∨ y ∉ I := fun y => by
      by_contra hn
      rw [not_or, not_not, not_not] at hn
      exact hoff (by rw [N78_Mxi.lifts_trace h.1, hn.1]; exact ⟨y, hn.2, rfl⟩)
    rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;> obtain ⟨w, hw, rfl⟩ := N29_5Fin.exists_lt y <;> have hwI := Ioo_subset_Icc_self hw
    · exact (key w).resolve_right (not_not.2 hwI) (by rw [ex_mid hx', ex_mid hw, hy])
    · exact (key w).resolve_right (not_not.2 hwI) (by rw [← ex_translate a hwI, ex_mid hx', ex_mid hw, hy])
  have hg := N77_5Second.mem_gap T hn'
  have hvg : v ∈ gap a (a.translate 1) := by
    obtain ⟨w, -, e2⟩ := hn.2.1
    exact connectedComponentIn_subset _ w (e2 ▸ hv)
  have ev : b.pos (lt x) = v := hp.2.2.2.1.injOn hg hvg e'
  have h1 : pt (lineArc b.pos x) ∈ closure n.room := by
    rw [N77_5Second.arc_mid hx', ev]; exact subset_closure (mem_image_of_mem _ hv)
  exact ⟨x, N77_5Second.mem_span T.hb Sb (hp.2.2.2.2.2.1 n hn) hx h1, rfl⟩

/-- Two lifted times, read on the clock of the path. -/
theorem clock_le {M : Curve} {l : Passage} (h : l.lifts M) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v) :
    ∃ u' ∈ I, ∃ v' ∈ I, u' ≤ v' ∧ M.run u' = ex l u ∧ M.run v' = ex l v := by
  obtain ⟨T, C⟩ := N78_Mwd.exists_clk h
  exact ⟨T u, C.maps hu, T v, C.maps hv, C.mono.monotoneOn hu hv huv, C.run u hu, C.run v hv⟩

/-- The path of a seed in `n` comes to the end of `n` not before the end of its auxiliary; and it comes to the entry of `n` not after it. -/
theorem visits (hB : Base e x γ) (h : orderedLifts a b (pr x j, pr x (!j))) (hn : n.incident a (a.translate 1)) {s t s' t' p q : ℝ}
    (S : Span n a s t) (S' : Span n (a.translate 1) s' t') (Sb : Span n b p q) {i : Bool} (hz : pt (e.seed i) ∈ phys n) :
    ∃ l : Passage, l.lifts (pr x i) ∧ ∃ u ∈ I, ex l u = (aux e x γ i).finish ∧
      ((l = a ∧ (u ∈ Icc s t ∨ u ∈ Icc s' t')) ∨ (l = b ∧ u ∈ Icc p q)) := by
  rcases finish_in hB h hn S S' hz with ⟨rfl, ⟨u, hu, eu⟩ | ⟨u, hu, eu⟩⟩ | ⟨rfl, h1⟩
  · exact ⟨a, h.1, u, ⟨S.s0.1.trans hu.1, hu.2.trans S.t1.2⟩, eu, Or.inl ⟨rfl, Or.inl hu⟩⟩
  · exact ⟨a, h.1, u, ⟨S'.s0.1.trans hu.1, hu.2.trans S'.t1.2⟩, eu, Or.inl ⟨rfl, Or.inr hu⟩⟩
  · obtain ⟨u, hu, eu⟩ := time_in h hn Sb h1 ⟨_, (arr hB _).1, (arr hB _).2.1⟩
    exact ⟨b, h.2.1, u, ⟨Sb.s0.1.trans hu.1, hu.2.trans Sb.t1.2⟩, eu, Or.inr ⟨rfl, hu⟩⟩

/-- **No lens of one seed is before a lens of the other seed.** -/
theorem not_before (hB : Base e x γ) (h : orderedLifts a b (pr x j, pr x (!j))) (hn : n.incident a (a.translate 1))
    (hm : m.incident a (a.translate 1)) {s t α α₁ : ℝ} (S : Span n a s t) (A : Span m a α α₁) {i : Bool} (hz : pt (e.seed i) ∈ phys n)
    (hw : pt (e.seed (!i)) ∈ phys m) : ¬ t ≤ α := by
  intro hle
  obtain ⟨T, -, hp⟩ := triple_of h
  obtain ⟨-, ⟨s', t', S'⟩, ⟨p, q, Sb⟩⟩ := N78_Mxi.spans h hn
  obtain ⟨-, ⟨c, c₁, C⟩, ⟨β, β₁, B⟩⟩ := N78_Mxi.spans h hm
  have h1 := hp.2.2.2.2.2.2 n m hn hm ((N77_5Second.precedes_span T.ha S A).2 hle)
  have hc : t' ≤ c := (N77_5Second.precedes_span T.hc S' C).1 h1.1
  have hb : q ≤ β := (N77_5Second.precedes_span T.hb Sb B).1 h1.2
  have e1 : ex a t' = ex a t := by rw [← ex_translate a S'.t1]; exact congrArg expPacked (S'.exit.symm.trans S.exit)
  have e2 : ex b q = ex a t := congrArg expPacked (Sb.exit.symm.trans S.exit)
  have δ : Decor := ⟨fun _ _ => default, fun _ => 0⟩
  -- the path of the seed in `n` goes through the end of `n` after its arrival
  have f1 : ∃ v ∈ Icc (arrive e x γ i) 1, (pr x i).run v = ex a t := by
    have key : ∀ {l : Passage}, l.lifts (pr x i) → ∀ {u v : ℝ}, u ∈ I → v ∈ I → u ≤ v → ex l u = (aux e x γ i).finish → ex l v = ex a t →
        ∃ v ∈ Icc (arrive e x γ i) 1, (pr x i).run v = ex a t := fun {l} hl {u v} hu hv huv eu ev => by
      obtain ⟨u', hu', v', hv', h3, h4, h5⟩ := clock_le hl hu hv huv
      refine ⟨v', ⟨le_trans ?_ h3, hv'.2⟩, h5.trans ev⟩
      exact (N78_Mwd.firstTime_spec (M := pr x i) (p := (aux e x γ i).finish) ⟨u', hu', h4.trans eu⟩).2.2 u' hu' (h4.trans eu)
    obtain ⟨l, hl, u, hu, eu, ⟨rfl, hu' | hu'⟩ | ⟨rfl, hu'⟩⟩ := visits hB h hn S S' Sb hz
    · exact key hl hu S.t1 hu'.2 eu rfl
    · exact key hl hu S'.t1 hu'.2 eu e1
    · exact key hl hu Sb.t1 hu'.2 eu e2
  -- the other path is in the end of `n` before it comes to the end of its auxiliary
  have f2 : ∃ v ∈ Icc 0 (arrive e x γ (!i)), (pr x (!i)).run v = ex a t := by
    have key : ∀ {l : Passage}, l.lifts (pr x (!i)) → ∀ {u v : ℝ}, u ∈ I → v ∈ I → v ≤ u → ex l u = (aux e x γ (!i)).finish → ex l v = ex a t →
        ∃ v ∈ Icc 0 (arrive e x γ (!i)), (pr x (!i)).run v = ex a t := fun {l} hl {u v} hu hv huv eu ev => by
      obtain ⟨v', hv', u', hu', h3, h4, h5⟩ := clock_le hl hv hu huv
      refine ⟨v', ⟨hv'.1, h3.trans (single hB (!i) ⟨?_, hu'.2⟩ (h5.trans eu)).le⟩, h4.trans ev⟩
      exact (N78_Mwd.firstTime_spec (M := pr x (!i)) (p := (aux e x γ (!i)).finish) ⟨u', hu', h5.trans eu⟩).2.2 u' hu' (h5.trans eu)
    obtain ⟨l, hl, u, hu, eu, ⟨rfl, hu' | hu'⟩ | ⟨rfl, hu'⟩⟩ := visits hB h hm A C B hw
    · exact key hl hu S.t1 (hle.trans hu'.1) eu rfl
    · exact key hl hu S'.t1 (hc.trans hu'.1) eu e1
    · exact key hl hu Sb.t1 (hb.trans hu'.1) eu e2
  obtain ⟨v, hv, ev⟩ := f1
  obtain ⟨w, hw', ew⟩ := f2
  rcases hw'.2.lt_or_eq with h3 | h3
  · exact N78_Mxi.after_off (δ := δ) hB i v hv (by rw [ev, ← ew]; exact N78_Mxi.inside hB (!i) w ⟨hw'.1, h3⟩)
  · refine off_line hB (!i) ?_
    rw [Bool.not_not, (arr hB i).2.2, ← (arr hB (!i)).2.1, ← h3, ew]
    exact Or.inr ⟨v, hv, ev⟩

/-- **On `Base` the two seeds are in one lens of the gap of the held path.** -/
theorem same_gap (hB : Base e x γ) (h : orderedLifts a b (pr x j, pr x (!j))) (hn : n.incident a (a.translate 1))
    (hm : m.incident a (a.translate 1)) {i : Bool} (hz : pt (e.seed i) ∈ phys n) (hw : pt (e.seed (!i)) ∈ phys m) : points n.dom = points m.dom := by
  by_contra hd
  obtain ⟨T, hac, hp⟩ := triple_of h
  obtain ⟨⟨s, t, S⟩, -⟩ := N78_Mxi.spans h hn
  obtain ⟨⟨α, α₁, A⟩, -⟩ := N78_Mxi.spans h hm
  have oa : ∀ {l : Lens}, l.incident a (a.translate 1) → (a.packedLine.between l.entry l.exit).openTrace ⊆ closure l.room := fun {l} hl => by
    rw [hl.2.2.2.2.1]; exact N77_5Second.openTrace_closure hl.1 _
  rcases N77_5Second.wall_disjoint T hac hn hm hd a (Or.inl rfl) S A (oa hn) (oa hm) (hp.2.2.2.2.2.1 n hn) (hp.2.2.2.2.2.1 m hm) with h1 | h1
  · exact not_before hB h hn hm S A hz hw h1
  · exact not_before hB h hm hn A S hw (by rwa [Bool.not_not]) h1

end IGBlueprint.Lib.N78_Mxv

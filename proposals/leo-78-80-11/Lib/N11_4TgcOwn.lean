import IGBlueprint.Lib.N11_4TgmAsm
import IGBlueprint.Lib.N11_4TgeSep

/-! # What a flank meets after its cut (node 11.4)

Coordinates of the shields at the end of `J`; `t` a side with a shield. `low_arc`: the flank is a way through its tube up to the time `s` of its last visit of the cut, then a central
arc. `closing_cases`: a point of a closing is on such a way, deep, or on the cut. `own_box`: if the flank is after `s` once more in the part `re ≤ 2`, `|im| ≤ 2` of its box, it has not
left the levels up to `L` since `s` (`Straight`). `way_own`, `way_other`: where a central arc can meet a way of its own tube, or of the other one. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tgm IGBlueprint.Lib.N11_4F

local notation "I" => unitInterval

variable {J : Junction} {t t' : Side} {D D₀ : ℝ} {c c₀ : Curve} {s α τ : ℝ}

/-- Shield on the side `t`. -/
abbrev On (J : Junction) (t : Side) : Prop := J.e.wallValue (J.p.wall t) ≠ 0

theorem cut_iff (h : On J t) {p : Sph} : p ∈ cutOf J .redraw t D ↔ dn J D p ∈ (J.A.edge J.h t).B.v := by
  have hg : cutOf J .redraw t D = (J.A.edge J.h t).gate J.e (J.deep D) := by unfold cutOf; rw [flank_some h]; rfl
  rw [hg, mem_gate]; rfl

/-- **A flank is a way and then a central arc.** -/
theorem way_arc (hJ : J.OK) (h : On J t) (hc : halfChord c) (sc : c.Simple) (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) :
    ∃ s T, N11_4Rfl.FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (path J D c) s T ∧ Way (J.A.edge J.h t) J.e (seg (path J D c) s 0) ∧
      c.run (N11_4Tfa.dir J s) ∈ cutOf J .redraw t D ∧ ∀ u ∈ I, s < u → c.run (N11_4Tfa.dir J u) ∉ cutOf J .redraw t D := by
  have hL := hJ.pos
  rw [flank_some h] at hf
  obtain ⟨⟨-, -, u3⟩, h2⟩ := hf
  have hB := hJ.models.edgeBox J.h t h
  have hK := (hJ.central.edgeCompact J.h t h).2
  obtain ⟨s, T, P, hv, hv', hw, -, -⟩ := flank_more hL (hB.box ▸ hB.valid.1) (hJ.models.edgeThrough J.h t h) (fun y hy => (hK y hy).2.2.2.1) hc sc u3 h2
  exact ⟨s, T, P, hw, (cut_iff h).2 hv, fun u hu hsu => fun k => hv' u hu hsu ((cut_iff h).1 k)⟩

/-- The same with the times of `Low`. -/
theorem low_arc (hJ : J.OK) (h : On J t) (hc : halfChord c) (sc : c.Simple) (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c)
    (l : Low J t D c s α τ) :
    ∃ T, N11_4Rfl.FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (path J D c) s T ∧ Way (J.A.edge J.h t) J.e (seg (path J D c) s 0) := by
  obtain ⟨s', T, P, hw, k1, k2⟩ := way_arc hJ h hc sc hf
  have hsI : s' ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  have e : s' = s := by
    rcases lt_trichotomy s' s with q | q | q
    · exact absurd l.cut (k2 s l.sI q)
    · exact q
    · exact absurd k1 (l.after s' hsI q)
  subst e
  exact ⟨T, P, hw⟩

/-- **No way back into the front of the box.** -/
theorem own_box (hJ : J.OK) (h : On J t) {T : ℝ} (P : N11_4Rfl.FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (path J D c) s T)
    (hv : path J D c s ∈ (J.A.edge J.h t).B.v) {u : ℝ} (hsu : s < u) (hu : u ≤ 1)
    (hq : path J D c u ∈ (J.A.edge J.h t).B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2}) : ∀ v ∈ Icc s u, path J D c v ∈ lev J 1 := by
  have hL := hJ.pos
  have hB : (J.A.edge J.h t).B.valid := (hJ.valid.2.1 J.h t h).1
  have area : (J.A.edge J.h t).B.area ⊆ lev J 1 := fun p hp => band_sub J.e (by linarith) ((hJ.valid.2.1 J.h t h).2.1 hp)
  have s0 := P.s_mem.1
  have huT : u ≤ T := le_of_not_ge fun k => P.far u ⟨k, hu⟩ (lev_mono hL (by norm_num : (1 : ℝ) ≤ 15) (area (image_mono (fun _ h => h.1) hq)))
  obtain ⟨θ, θm, -, h3, θ0, -, h6⟩ := run_seg P.cont P.inj s0 (hsu.trans_le huT) P.t_mem.2
  obtain ⟨-, -, -, -, hs⟩ := (hJ.central.edgeCompact J.h t h).2 _ P.arc
  obtain ⟨b, hb, eb⟩ := h3 ⟨hsu.le, huT⟩
  set y := seg (path J D c) s T with hy
  obtain ⟨u₄, h4, ⟨w, ⟨hw, hw4⟩, ew⟩, hstr⟩ := hs.1
  obtain ⟨z₀, ⟨hz₀, hz0⟩, e0⟩ : y.run 0 ∈ (J.A.edge J.h t).B.v := by
    rw [h6 0 I0, θ0]; exact hv
  have hz0 : z₀.re = 0 := hz0
  obtain ⟨_, ⟨a, ha, rfl⟩, hl⟩ := N11_4Sra.meets_line hB (N11_4Sra.run_conn y le_rfl h4.2) (by
      rintro _ ⟨v, hv, rfl⟩
      exact image_mono (fun _ h => h.1) (hstr v hv)) (x := 9 / 4) hz₀ hw
    (e0 ▸ mem_image_of_mem _ ⟨le_rfl, h4.1⟩) (ew ▸ mem_image_of_mem _ ⟨h4.1, le_rfl⟩) (by rw [hz0]; norm_num) (by rw [hw4]; norm_num)
  have aI : a ∈ I := ⟨ha.1, ha.2.trans h4.2⟩
  have hba : b < a := by
    by_contra k
    refine hs.2 a aI b hb (not_lt.1 k) hl ?_
    rw [h6 b hb, eb]; exact hq
  intro v hv'
  obtain ⟨d, hd, ed⟩ := h3 ⟨hv'.1, hv'.2.trans huT⟩
  have hdb : d ≤ b := (θm.le_iff_le hd hb).1 (by rw [ed, eb]; exact hv'.2)
  have := hstr d ⟨hd.1, hdb.trans (hba.le.trans ha.2)⟩
  rw [h6 d hd, ed] at this
  exact area (image_mono (fun _ h => h.1) this)

/-- **Where a central arc can meet a way of its own tube.** -/
theorem way_own (hJ : J.OK) (h : On J t) {y r : Curve} (hy : y ∈ J.edgeK J.h t) (hr : Way (J.A.edge J.h t) J.e r) {q : Sph} (hqy : q ∈ y.trace) (hqr : q ∈ r.trace) :
    q ∈ (J.A.edge J.h t).B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2} := by
  have hL := hJ.pos
  have hK := (hJ.central.edgeCompact J.h t h).2 y hy
  rcases (N11_4Tge.way_case (hJ.models.edgeThrough J.h t h) hr.2.2.2.1 hqr (hr.1 hqr)).2 with h3 | ⟨k, hk, h3⟩
  · exact absurd (subset_closure (N11_4Rdn.near_mono (by linarith) h3)) (disjoint_left.1 hK.2.2.2.1.1 hqy)
  · rcases Nat.eq_zero_or_pos k with rfl | h0
    · have hbe := hJ.models.edgeBox J.h t h
      obtain ⟨z, ⟨hz, h2⟩, e⟩ := (hJ.models.edgeInner J.h t h).start (hbe.outer ▸ subset_closure h3)
      rw [hbe.box] at e
      refine ⟨z, ⟨hz, le_of_not_gt fun k => ?_, h2⟩, e⟩
      exact disjoint_left.1 hr.2.2.2.2.2 (show q ∈ r.rev.trace by rw [N14_1.trace_rev_eq]; exact hqr) ⟨z, ⟨hz, by linarith, h2⟩, e⟩
    · refine absurd hqy (disjoint_left.1 (hK.2.2.1 k h0 hk) ?_)
      rw [N11_4Wlk.patch_zero]; exact subset_closure h3

/-- **A central arc misses the ways and the box of the other shield.** -/
theorem way_other (hJ : J.OK) (h : On J t) (h' : On J t') (ne : t ≠ t') (hE : (J.edgeK J.h t').Nonempty) {y : Curve} (hy : y ∈ J.edgeK J.h t) {q : Sph} (hqy : q ∈ y.trace) :
    (∀ r, Way (J.A.edge J.h t') J.e r → q ∉ r.trace) ∧ q ∉ (J.A.edge J.h t').B.area := by
  have hL := hJ.pos
  have hK := (hJ.central.edgeCompact J.h t h).2 y hy
  obtain ⟨y', hy'⟩ := hE
  obtain ⟨-, s1, s2⟩ := hJ.central.shields J.i J.h J.j J.a J.b hJ.fits t t' ne h h' y hy y' hy'
  refine ⟨fun r hr hqr => ?_, fun k => disjoint_left.1 s2 hqy ⟨q, k, N11_4Rfl.dil_zero J.e q⟩⟩
  rcases (N11_4Tge.way_case (hJ.models.edgeThrough J.h t' h') hr.2.2.2.1 hqr (hr.1 hqr)).2 with h3 | ⟨k, hk, h3⟩
  · exact absurd (subset_closure (N11_4Rdn.near_mono (by linarith) h3)) (disjoint_left.1 hK.2.2.2.1.1 hqy)
  · refine absurd hqy (disjoint_left.1 (s1 k (Nat.zero_le _) hk) ?_)
    rw [N11_4Wlk.patch_zero]; exact subset_closure h3

theorem seg_mem' {F : ℝ → Sph} (hF : ContinuousOn F I) (sI : s ∈ I) {u : ℝ} (hu : u ∈ Icc 0 s) : F u ∈ (seg F s 0).trace := by
  rw [seg_trace hF sI I0, uIcc_of_ge sI.1]; exact ⟨u, hu, rfl⟩

/-- **A point of a closing** is on a way, deep, or on the cut. -/
theorem closing_cases (hJ : J.OK) (h : On J t) (hc : halfChord c₀) (sc : c₀.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D₀ (D₀ + (J.box .redraw).off) c₀) {p : Sph} (hp : p ∈ closing J .redraw c₀ D₀ D t c) :
    (∃ r, Way (J.A.edge J.h t) J.e r ∧ dn J D p ∈ r.trace) ∨ dn J D p ∈ J.e.near (9 * J.L) ∨ p ∈ cutOf J .redraw t D := by
  have hL := hJ.pos
  obtain ⟨s, T, P, hw, k1, k2⟩ := way_arc hJ h hc sc hf
  have sI : s ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  have hX := frm_cont J c₀
  have hB : (J.A.edge J.h t).B.valid := (hJ.valid.2.1 J.h t h).1
  have e1 := cutTo_eq (J := J) (c := c₀) (cutOf_closed hJ t D₀) sI k1 k2
  have hA : IsClosed (extendedLevel J.e (J.deep D₀ + 10 * J.L)) := N14_1.isClosed_atLevel _
  obtain ⟨x, hx, -, h2, h3⟩ := seg_through (b := 0) hX sI I0 hA
  have ex : s + (0 - s) * x = s * (1 - x) := by ring
  rw [ex] at h2 h3
  set w := s * (1 - x) with hw'
  have wI : w ∈ I := ⟨mul_nonneg sI.1 (by linarith [hx.2]), (mul_le_of_le_one_right sI.1 (by linarith [hx.1])).trans sI.2⟩
  have ws : w ≤ s := mul_le_of_le_one_right sI.1 (by linarith [hx.1])
  have e3 : farTail J .redraw c₀ D₀ t (J.edgePiece t) = seg (frm J c₀) s w := by
    unfold farTail; rw [e1, seg_rev hX I0 sI]; exact h3
  have deep : dn J D₀ (frm J c₀ w) ∈ J.e.near (9 * J.L) := by
    rcases hx.2.eq_or_lt with k | k
    · have : w = 0 := by rw [hw', k]; ring
      rw [this, frm_zero hc, dn_end]; exact N11_4Rfl.end_near _ _
    · exact ((level_near hL).1 ((level_dn hL).1 (h2 k))).2 _ (by linarith)
  unfold closing at hp
  rw [flank_some h] at hp
  rcases hp with ⟨q, hq | hq, rfl⟩ | ⟨u, -, rfl⟩
  · rw [e3] at hq
    rw [seg_trace hX sI wI, uIcc_of_ge ws] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    refine Or.inl ⟨_, hw, ?_⟩
    rw [up_shift]
    exact (seg_mem' P.cont sI) ⟨wI.1.trans hu.1, hu.2⟩
  · rw [e3, (seg_ends hX sI wI).2, endRay_eq] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    refine Or.inr (Or.inl ?_)
    rw [up_shift]
    exact (dn_near _ _ _ _).2 (ray_near ((dn_near _ _ _ _).1 deep) hr)
  · refine Or.inr (Or.inr ((cut_iff h).2 ?_))
    have : dn J D (dilation (Real.exp (J.e.sign * J.deep D)) (vPoint (J.A.edge J.h t).B (gateHeight (J.A.edge J.h t).B J.e (J.deep D) (dilation (Real.exp (J.e.sign * (D - D₀))) (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish))
        (gateHeight (J.A.edge J.h t).B J.e (J.deep D) (cutPoint J.e c)) u)) = _ := dn_up J D _
    exact mem_of_eq_of_mem this ⟨_, ⟨vPoint_mem_frame _ _ _, rfl⟩, rfl⟩

/-- **What a flank meets after its cut**, near the end of `J`: neither the first piece of the other flank nor the other closing; its own closing only before it has left
the levels up to `5L`. -/
theorem end_clear (hJ : J.OK) {c c₀ : Side → Curve} (hc : ∀ t, halfChord (c t) ∧ (c t).Simple) (hc₀ : ∀ t, halfChord (c₀ t) ∧ (c₀ t).Simple)
    (hf : ∀ t, J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) (c t)) (hf₀ : ∀ t, J.flankOK (J.flank .redraw t) t D₀ (D₀ + (J.box .redraw).off) (c₀ t))
    {s α τ : Side → ℝ} (l : ∀ t, Low J t D (c t) (s t) (α t) (τ t)) {u : ℝ} (hsu : s t ≤ u) (hu : u ≤ 1) (hh : path J D (c t) u ∈ half) (h15 : path J D (c t) u ∈ lev J 15) :
    On J t ∧ (∀ t', t ≠ t' → ∀ v ∈ Icc 0 (s t'), path J D (c t') v ≠ path J D (c t) u) ∧
      ∀ t' c' p, dn J D p = path J D (c t) u → p ∈ closing J .redraw (c₀ t') D₀ D t' c' → ∀ v ∈ Icc 0 u, path J D (c t) v ∈ lev J 5 := by
  have hL := hJ.pos
  have uI : u ∈ I := ⟨(l t).s0.trans hsu, hu⟩
  have hq := (l t).arc u ⟨hsu, hu⟩ h15
  have h : On J t := fun h => by
    unfold arcQ at hq
    rw [ite_eq_left h] at hq
    exact ray_off t hq.1 hh
  unfold arcQ at hq
  rw [ite_eq_right h] at hq
  obtain ⟨-, ⟨y, hy, hqy⟩, -⟩ := hq
  have ne : ∀ t', On J t' → (J.edgeK J.h t').Nonempty := fun t' h' => by
    obtain ⟨T, P, -⟩ := low_arc hJ h' (hc t').1 (hc t').2 (hf t') (l t')
    exact ⟨_, P.arc⟩
  have hK := (hJ.central.edgeCompact J.h t h).2 y hy
  refine ⟨h, fun t' htt v hv e => ?_, fun t' c' p e hp v hv => ?_⟩
  · by_cases h' : On J t'
    · obtain ⟨T, P, hw⟩ := low_arc hJ h' (hc t').1 (hc t').2 (hf t') (l t')
      exact (way_other hJ h h' htt (ne t' h') hy hqy).1 _ hw (e ▸ seg_mem' P.cont (l t').sI hv)
    · exact ray_off t' ((l t').wall (not_not.1 h') v ⟨hv.1, hv.2.trans (l t').sτ.le⟩) (e ▸ hh)
  · by_cases h' : On J t'
    · rcases closing_cases hJ h' (hc₀ t').1 (hc₀ t').2 (hf₀ t') hp with ⟨r, hr, h1⟩ | h1 | h1
      · by_cases htt : t = t'
        · subst htt
          rw [e] at h1
          obtain ⟨T, P, hw⟩ := low_arc hJ h (hc t).1 (hc t).2 (hf t) (l t)
          have hb := way_own hJ h hy hr hqy h1
          rcases le_total v (s t) with h2 | h2
          · exact (l t).near v ⟨hv.1, h2⟩
          · rcases hsu.eq_or_lt with h3 | h3
            · exact (l t).near v ⟨hv.1, hv.2.trans h3.ge⟩
            · exact lev_mono hL (by norm_num) (own_box hJ h P ((cut_iff h).1 (l t).cut) h3 hu hb v ⟨h2, hv.2⟩)
        · exact absurd (e ▸ h1) ((way_other hJ h h' htt (ne t' h') hy hqy).1 r hr)
      · exact absurd (subset_closure (N11_4Rdn.near_mono (by linarith) (e ▸ h1))) (disjoint_left.1 hK.2.2.2.1.1 hqy)
      · by_cases htt : t = t'
        · subst htt
          rcases hsu.eq_or_lt with h3 | h3
          · exact (l t).near v ⟨hv.1, hv.2.trans h3.ge⟩
          · exact absurd ((cut_iff h).2 (e ▸ (cut_iff h).1 h1 : path J D (c t) u ∈ (J.A.edge J.h t).B.v)) ((l t).after u uI h3)
        · have h2 : path J D (c t) u ∈ (J.A.edge J.h t').B.v := e ▸ (cut_iff h').1 h1
          exact absurd (image_mono (fun _ h => h.1) h2) (way_other hJ h h' htt (ne t' h') hy hqy).2
    · rw [closing_none (not_not.1 h')] at hp; exact hp.elim

end IGBlueprint.Lib.N11_4Tgc

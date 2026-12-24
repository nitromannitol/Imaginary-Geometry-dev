import IGBlueprint.Lib.N11_4SglRun
import IGBlueprint.Lib.N11_2FinStaTube

/-! # Node 11.4, one pass at the gate: the stroke at which the pass comes to the gate

`At n`: the stroke `n` is the first whose picture meets the gate. A nice pass comes to the gate iff there is such a stroke (`exists_at`), only one (`at_unique`);
the parts of the walk at the gate are those of `whole` (`at_thr`), and the walk goes on in the tube iff the stroke does and has no end (`at_fol`): a stroke which stops
stops at a point of the wall which is not in the tube. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg

variable {A : Scheme} {Φ : Strand A} {t : Side} {w : Wall} {φ : SphereMap} {h : HField} {n m : ℕ}

/-- A curve which follows a tube lies in its patches. -/
theorem follows_mem {T : Tube} (hT : T.valid) {c : Curve} (hc : T.follows c) {p : Sph} (hp : p ∈ c.trace) : ∃ i < T.n, p ∈ T.patch i := by
  obtain ⟨a, ha, h⟩ := hc
  obtain ⟨u, hu, rfl⟩ := hp
  have hex : ∃ j, j ≤ T.n ∧ u ≤ a j := ⟨T.n, le_rfl, by rw [ha.2.1]; exact hu.2⟩
  have h1 := Nat.find_spec hex
  have key : ∀ i < T.n, a i ≤ u → u ≤ a (i + 1) → ∃ i < T.n, c.run u ∈ T.patch i := fun i hi e1 e2 => by
    refine ⟨i, hi, h i hi ?_⟩
    rw [N15_1.trace_part c (N11_2FinSta.div_mem ha hi.le).1 (ha.2.2 i hi) (N11_2FinSta.div_mem ha hi).2]
    exact ⟨u, ⟨e1, e2⟩, rfl⟩
  rcases e : Nat.find hex with _ | j
  · rw [e, ha.1] at h1
    have h2 := N11_2FinSta.div_mem ha (i := 1) hT.1
    exact key 0 hT.1 (by rw [ha.1]; exact hu.1) (h1.2.trans h2.1)
  · rw [e] at h1
    have h2 := Nat.find_min hex (m := j) (by rw [e]; exact Nat.lt_succ_self j)
    rw [not_and, not_le] at h2
    exact key j (Nat.lt_of_succ_le h1.1) (h2 (by omega)).le h1.2

theorem trace_map_cont {f : SphereMap} {c : Curve} (hf : Continuous f) : (c.map f).trace = f '' c.trace := by
  have h1 : ContinuousOn (f ∘ c.run) unitInterval := hf.comp_continuousOn (N1_2.continuousOn_run c)
  show (Curve.ofFun (f ∘ c.run)).trace = _
  rw [N5_2.trace_ofFun h1, image_comp]; rfl

/-- The stroke `n` is the first at the gate. -/
structure At (Φ : Strand A) (t : Side) (w : Wall) (φ : SphereMap) (h : HField) (n : ℕ) : Prop where
  run : (pc Φ.k t w h n).done = false
  ready : (pc Φ.k t w h n).w.ready
  miss : Disjoint ((pc Φ.k t w h n).past.map φ).trace (gt Φ)
  hit : whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path ∈ Hit Φ

/-! ### The path of a nice pass -/

section
variable {k : ℝ}

theorem past_next (hd : (pc k t w h n).done = false) (hr : (pc k t w h n).w.ready) :
    (pc k t w h (n + 1)).past = (pc k t w h n).past.join ((sg k t w h n).path.map (pc k t w h n).chart) := by
  have e : pc k t w h (n + 1) = (pc k t w h n).step k t := cursor_succ (upPass k t w h) n
  rw [e, N9_3Fin.step_past hd]
  unfold N9_3Fin.pieceOf
  rw [ite_eq_left hr]

theorem past_grow (hN : Nice k t w h) (hk : ordinary k) (hw : w.valid) (hnm : n ≤ m) : (pc k t w h n).past.Prefix (pc k t w h m).past := by
  induction m, hnm using Nat.le_induction with
  | base => exact N11_4Strokes.prefix_refl _
  | succ m _ ih =>
    by_cases hd : (pc k t w h m).done = true
    · have e : pc k t w h (m + 1) = pc k t w h m := cursor_done (p := upPass k t w h) hd (m + 1) (Nat.le_succ m)
      rw [e]; exact ih
    · exact StrongMarkov.prefix_trans ih (N10_9Fin.grow (p := upPass k t w h) hk hw hN.fit (Bool.not_eq_true _ ▸ hd)).1

/-- The end of a nice pass. -/
theorem arc_end (hN : Nice k t w h) (hk : ordinary k) (hw : w.valid) : ∃ j, (pc k t w h j).done = false ∧ (pc k t w h (j + 1)).done = true ∧
    (upPass k t w h).arc = (pc k t w h (j + 1)).past := by
  obtain ⟨j, h0, h1⟩ := exists_end (p := upPass k t w h) hk hw hN.fit
  refine ⟨j, h0, h1, ?_⟩
  show ((upPass k t w h).cursor (upPass k t w h).length).past = _
  rw [length_eq h0 h1]

theorem past_arc (hN : Nice k t w h) (hk : ordinary k) (hw : w.valid) (n : ℕ) : (pc k t w h n).past.Prefix (upPass k t w h).arc := by
  obtain ⟨j, -, h1, e⟩ := arc_end hN hk hw
  rw [e, show pc k t w h (j + 1) = pc k t w h (max n (j + 1)) from (cursor_done (p := upPass k t w h) h1 _ (le_max_right _ _)).symm]
  exact past_grow hN hk hw (le_max_left _ _)

theorem arc_sub (hN : Nice k t w h) (hk : ordinary k) (hw : w.valid) : (upPass k t w h).arc.trace ⊆ closure half := by
  obtain ⟨j, h0, -, e⟩ := arc_end hN hk hw
  rw [e]
  exact (N10_9Fin.grow (p := upPass k t w h) hk hw hN.fit h0).2

theorem prefix_sub {a b : Curve} (h : a.Prefix b) : a.trace ⊆ b.trace := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [N15_1.trace_part b le_rfl hs.1 hs.2]
  exact image_mono (Icc_subset_Icc le_rfl hs.2)

/-- A stroke with a finite end does not end at `pole`. -/
theorem end_pole (hN : Nice k t w h) (hk : ordinary k) (hw : w.valid) (hd : (pc k t w h n).done = false) (hr : (pc k t w h n).w.ready) :
    (sg k t w h n).life = ⊤ ↔ (sg k t w h n).path.finish = pole := by
  have hF : Fit t (pc k t w h n).w (sg k t w h n) := hN.fit n hd hr
  constructor
  · intro hl
    show (Curve.ofFun (sg k t w h n).fromTime).finish = _
    rw [← N11_3Fin.seg_all, (N11_3Fin.seg_ends (N4_3Start.fromTime_continuousOn hF.gen) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).2]
    simp [Stage.fromTime, Stage.endPoint, hl]
  · intro he
    by_contra hl
    obtain ⟨r, -, -, e⟩ := dead_end hk (hN.st hk hw hd) hF (lt_top_iff_ne_top.2 hl)
    rw [he] at e
    exact OnePoint.infty_ne_coe _ e

/-- After a stroke without end the pass is done. -/
theorem arc_top (hN : Nice k t w h) (hk : ordinary k) (hw : w.valid) (hd : (pc k t w h n).done = false) (hr : (pc k t w h n).w.ready)
    (hl : (sg k t w h n).life = ⊤) : (upPass k t w h).arc = (pc k t w h (n + 1)).past := by
  have h1 : isLast k t (pc k t w h n) := by unfold isLast; rw [ite_eq_left hr]; exact hl
  have h2 : (pc k t w h (n + 1)).done = true := by
    have : pc k t w h (n + 1) = _ := done_of_last (p := upPass k t w h) hd h1
    rw [this]; rfl
  show ((upPass k t w h).cursor (upPass k t w h).length).past = _
  rw [length_eq (p := upPass k t w h) hd h2]
end

/-! ### The stroke at the gate -/

theorem Hyp.map_sub (H : Hyp Φ t w φ) {a b : Curve} (h : a.Prefix b) (hb : b.trace ⊆ closure half) : (a.map φ).Prefix (b.map φ) :=
  N11_1Rep.prefix_map h (H.cont.mono hb)

theorem At.whole_past (S : At Φ t w φ h n) : whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path = (pc Φ.k t w h (n + 1)).past.map φ := by
  rw [past_next S.run S.ready]; rfl

theorem At.stg (S : At Φ t w φ h n) (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) : Stg Φ t w (pc Φ.k t w h n) (sg Φ.k t w h n) :=
  ⟨hN.runs H.hk H.valid n S.run, ⟨h, hN.st H.hk H.valid S.run⟩, S.ready, hN.fit n S.run S.ready, hN.dead n S.run S.ready⟩

/-- **The walk comes to the gate within one stroke.** -/
theorem exists_at (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) (hh : (upPass Φ.k t w h).arc.map φ ∈ Hit Φ) : ∃ n, At Φ t w φ h n := by
  obtain ⟨j, h0, -, e⟩ := arc_end hN H.hk H.valid
  have hZ := H.closed
  have sub : ∀ i, (pc Φ.k t w h i).past.trace ⊆ closure half := fun i => (prefix_sub (past_arc hN H.hk H.valid i)).trans (arc_sub hN H.hk H.valid)
  have hex : ∃ i, ¬Disjoint ((pc Φ.k t w h i).past.map φ).trace (gt Φ) := ⟨j + 1, by rw [← e]; exact (hit_iff hZ).1 hh⟩
  have h1 := Nat.find_spec hex
  rcases e : Nat.find hex with _ | n
  · rw [e] at h1
    refine absurd ?_ h1
    rw [disjoint_left, (map_facts (sub 0) H.cont).2.2]
    rintro _ ⟨p, hp, rfl⟩ hg
    have hp : p ∈ (Curve.const (pt 0)).trace := hp
    rw [DefectA06.trace_const] at hp
    rw [mem_singleton_iff.1 hp] at hg
    exact H.zero (H.gt_half hg)
  · rw [e] at h1
    have h2 : Disjoint ((pc Φ.k t w h n).past.map φ).trace (gt Φ) := not_not.1 (Nat.find_min hex (m := n) (by rw [e]; exact Nat.lt_succ_self n))
    have hd : (pc Φ.k t w h n).done = false := by
      by_contra hc
      have : pc Φ.k t w h (n + 1) = pc Φ.k t w h n := cursor_done (p := upPass Φ.k t w h) (Bool.not_eq_false _ ▸ hc) (n + 1) (Nat.le_succ n)
      exact h1 (this ▸ h2)
    have hr : (pc Φ.k t w h n).w.ready := by
      obtain ⟨q, hq, hg⟩ := not_disjoint_iff.1 h1
      rw [(map_facts (sub _) H.cont).2.2] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      rcases N9_3Fin.past_succ (p := upPass Φ.k t w h) H.hk H.valid hN.fit hd hp with h3 | h3 | h3
      · exact absurd hg (disjoint_left.1 h2 (by rw [(map_facts (sub _) H.cont).2.2]; exact ⟨p, h3, rfl⟩))
      · rcases h3 with rfl | rfl | ⟨x, hx, rfl⟩
        · exact absurd (H.gt_half hg) H.zero
        · exact absurd (H.gt_half hg) H.inf
        · have h4 := H.off.gate (t.sign * x) hx
          rw [← mul_assoc, sign_sq, one_mul] at h4
          exact absurd hg h4
      · exact h3.2.1
    refine ⟨n, hd, hr, h2, ?_⟩
    show ((whole φ _ _).through (gt Φ)).finish ∈ gt Φ
    rw [hit_iff hZ, show whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path = (pc Φ.k t w h (n + 1)).past.map φ by rw [past_next hd hr]; rfl]
    exact h1

theorem At.pre (S : At Φ t w φ h n) (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) :
    (whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path).Prefix ((upPass Φ.k t w h).arc.map φ) := by
  rw [S.whole_past]
  exact H.map_sub (past_arc hN H.hk H.valid _) (arc_sub hN H.hk H.valid)

/-- **The path up to the gate.** -/
theorem at_thr (S : At Φ t w φ h n) (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) :
    ((upPass Φ.k t w h).arc.map φ).through (gt Φ) = (whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path).through (gt Φ) ∧
      (upPass Φ.k t w h).arc.map φ ∈ Hit Φ := by
  have hh : ((whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path).through (gt Φ)).finish ∈ gt Φ := S.hit
  have e := N14_1FinTrcFwd.through_pre H.closed hh (StrongMarkov.prefix_trans (N11_3Fin.through_pre _ _) (S.pre H hN))
  refine ⟨e, ?_⟩
  show (((upPass Φ.k t w h).arc.map φ).through (gt Φ)).finish ∈ gt Φ
  rw [e]; exact hh

theorem at_lt (S : At Φ t w φ h n) (T : At Φ t w φ h m) (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) : ¬n < m := fun hnm => by
  have h1 : ¬Disjoint (whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path).trace (gt Φ) := (hit_iff H.closed).1 S.hit
  rw [S.whole_past] at h1
  have h2 := H.map_sub (past_grow hN H.hk H.valid (show n + 1 ≤ m from hnm)) ((prefix_sub (past_arc hN H.hk H.valid m)).trans (arc_sub hN H.hk H.valid))
  exact h1 (T.miss.mono_left (prefix_sub h2))

theorem at_unique (S : At Φ t w φ h n) (T : At Φ t w φ h m) (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) : n = m :=
  le_antisymm (not_lt.1 (at_lt T S H hN)) (not_lt.1 (at_lt S T H hN))

/-- **The walk goes on in the tube** iff its stroke does and has no end. -/
theorem at_fol (S : At Φ t w φ h n) (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) :
    ((sg Φ.k t w h n).path.finish = pole → (upPass Φ.k t w h).arc.map φ = whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path) ∧
    ((upPass Φ.k t w h).arc.map φ ∈ Fol Φ → (sg Φ.k t w h n).path.finish = pole) := by
  refine ⟨fun hp => ?_, fun hf => ?_⟩
  · rw [S.whole_past, arc_top hN H.hk H.valid S.run S.ready ((end_pole hN H.hk H.valid S.run S.ready).2 hp)]
  rw [← end_pole hN H.hk H.valid S.run S.ready]
  by_contra hl
  have Q := S.stg H hN
  have hSt := hN.st H.hk H.valid S.run
  obtain ⟨r, hr, e, hv⟩ := dead_val H.hk hSt (dead_end H.hk hSt Q.fit (lt_top_iff_ne_top.2 hl))
  -- the end of the stroke is seen after the gate
  set C := (upPass Φ.k t w h).arc.map φ with hC
  obtain ⟨s, hs, es⟩ := S.pre H hN
  have cr := N11_3Fin.run_cont C
  have I0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have es' : whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path = N11_3Fin.seg C.run 0 s := es.symm
  obtain ⟨x, hx, a1, -, -, a4⟩ := N14_1FinTrc.through_seg C H.closed
  have hxs : x ≤ s := by
    by_contra hc
    rw [not_le] at hc
    refine (hit_iff H.closed).1 S.hit ?_
    rw [es', N11_3Fin.seg_trace cr I0 hs, uIcc_of_le hs.1, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩
    exact a1 y ⟨hy.1, hy.2.trans hs.2⟩ (hy.2.trans_lt hc)
  have hfin : C.run s = φ (realPt (t.sign * r)) := by
    rw [← (N11_3Fin.seg_ends cr I0 hs).2, ← es']
    obtain ⟨e1, l1⟩ := whole_eq H Q.st Q.fit.walk.start Q.fit.walk.sub
    rw [e1, N42_1Fin.finish_join l1, (map_facts Q.fit.walk.sub (psi_cont H Q.st)).2.1]
    show φ ((pc Φ.k t w h n).chart _) = _
    rw [e]
  have hmem : φ (realPt (t.sign * r)) ∈ (C.after (C.through (gt Φ))).trace := by
    rw [a4, N11_3Fin.seg_trace cr hx I1, uIcc_of_le hx.2, ← hfin]
    exact ⟨s, ⟨hxs, hs.2⟩, rfl⟩
  have hf : Φ.F₁.F.outer.follows (zoomEnd Φ.J₁.e (ht Φ) (C.after (C.through (gt Φ)))) := hf
  obtain ⟨i, hi, hp⟩ := follows_mem H.tube hf (p := dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) (φ (realPt (t.sign * r)))) (by
    rw [N11_4ProtectedStroke.zoom_apply, trace_map_cont (N11_4ProtectedStroke.cont_zoom _ _)]
    exact ⟨_, hmem, rfl⟩)
  exact H.off.tube r hr hv i hi hp

end IGBlueprint.Lib.N11_4Sgl

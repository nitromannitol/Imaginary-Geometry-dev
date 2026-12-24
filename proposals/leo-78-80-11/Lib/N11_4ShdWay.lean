import IGBlueprint.Lib.N11_4ShdRun
import IGBlueprint.Lib.N11_4ShaGeo
import IGBlueprint.Lib.N11_4SgdTop
import IGBlueprint.Lib.N63_6FinPas

/-! # Node 11.4, the middle of a walk: a path which goes on along the flank

`under_tip`: the domain of `Under` begins at the end of the path. `live_tip`: so a stroke from a live state begins at the end of the path. `run_on`: the cursor at
the end of a stroke runs along the flank to the next mark. `path_ext`: the path up to the second gate, and all that is read from it, stay when the path goes on.
`thin_ext`: the way along the flank to a mark has no points in the window of a boxed end. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Pt wal rdg wnd core Way Sofar)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd Under runs_st)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sha
open IGBlueprint.Lib.N7_3Fin (realPt_mem map_facts trace_join)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ} {Dm : ℝ} {u : Curve × Curve} {m σ P Q : Curve}

theorem start_mem (c : Curve) : c.start ∈ c.trace := N7_3Fin.start_mem c
theorem finish_mem (c : Curve) : c.finish ∈ c.trace := N7_3Fin.finish_mem c

/-! ### The end of the path so far -/

/-- The domain of `Under` begins at the end of the path. -/
theorem under_tip {Φ : Strand A} {t : Side} {c : Cursor} {z b : Curve} {d : ChordData} (hk : ordinary Φ.k) (hw : w.valid) (hφ : Cht φ)
    (H : Under t w φ Φ P c z b d) : d.launch = P.finish := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  obtain ⟨h, S⟩ := runs_st hk hw H.runs
  have I := H.back.inner
  have hz : zoomEnd Φ.J₁.e (ht Φ) (b.map (φ ∘ c.chart)) = zoomEnd Φ.J₁.e (ht Φ) z := by
    have K : IsCompact (closure half) := isClosed_closure.isCompact
    have h1 := H.back.img
    rw [N14_4.mapOnTrace_apply H.back.sub] at h1
    have h2 : b.map (dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) ∘ (φ ∘ c.chart)) = zoomEnd Φ.J₁.e (ht Φ) z := h1
    rwa [← N17_2Chart.map_map K isCompact_univ H.back.sub (cφ.comp S.trav.emb.cont S.trav.emb.maps) (mapsTo_univ _ _)
      (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn] at h2
  have hz' : z = b.map (φ ∘ c.chart) := by
    rw [← N11_4ProtectedStroke.zoom_cancel_neg Φ.J₁.e (ht Φ) z, ← hz, N11_4ProtectedStroke.zoom_cancel_neg]
  have h3 : z.start = (strokePath φ c).finish := by
    rw [hz', (map_facts H.back.sub (cφ.comp S.trav.emb.cont S.trav.emb.maps)).1, I.2.1]
    exact ((map_facts S.trav.walk.sub cφ).2.1.trans (congrArg φ S.trav.tip)).symm
  rw [H.stroke.path, N42_1Fin.finish_join h3.symm, H.stroke.dom]
  have h4 : ∀ (h : ℝ) (a : Curve), (zoomEnd Φ.J₁.e h a).finish = dilation (Real.exp (-(Φ.J₁.e.sign * h))) a.finish := fun h a =>
    N62_6Fin.finish_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
  show dilation (Real.exp (-(Φ.J₁.e.sign * -(ht Φ)))) (N11_4Rgd.slit (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)) b).launch = _
  rw [H.stroke.gate.launch, ← h4, N11_4ProtectedStroke.zoom_cancel_neg]

/-- A stroke from a live state begins at the end of the path. -/
theorem live_tip (T : N11_4Sch.Site Φ Dm) (b : BedOf Φ x y w φ) {z : Pt} (h : Live Φ w φ x y u m z) : z.d.launch = m.finish := by
  have e := (way_facts T.geo h.way h.link).2
  rcases h.mode with ⟨-, -, -, c, z', b', h1⟩ | ⟨-, -, -, c, h1, h2, h3, h4⟩
  · rw [← e]; exact under_tip (Φ := frs Φ) T.hk b.valid b.cht h1
  · have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := b.cht.ext; exact hV.2
    obtain ⟨h, S⟩ := runs_st T.hk b.valid h1
    rw [h4, ← e, ← h3]
    exact ((map_facts S.trav.walk.sub cφ).2.1.trans (congrArg φ S.trav.tip)).symm

/-! ### The cursor runs along the flank -/

theorem run_on (hk : ordinary Φ.k) (b : BedOf Φ x y w φ) {c : Cursor} (hc : N11_4Sdg.Runs Φ.k (sd Φ) w c) {r₀ r₁ : ℝ}
    (e : fp (sd Φ) φ r₀ = (strokePath φ c).finish) (S : Stop Φ w φ r₀ r₁) (hV : fp (sd Φ) φ r₁ ∉ Φ.V Φ.b) :
    ∃ c', N11_4Sdg.Runs Φ.k (sd Φ) w c' ∧ c'.w.ready ∧ strokePath φ c' = (strokePath φ c).join (leg (sd Φ) φ r₀ r₁) := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := b.cht.ext; exact hV.2
  obtain ⟨h, X⟩ := runs_st hk b.valid hc
  have sub := X.trav.walk.sub
  have e1 : c.past.finish = realPt ((sd Φ).sign * r₀) :=
    b.cht.inj (sub (finish_mem _)) (realPt_mem _) ((map_facts sub cφ).2.1.symm.trans e.symm)
  obtain ⟨c', h1, h2, h3⟩ := advance hk b.valid _ c hc le_rfl r₀ r₁ e1 S.le (S.mem.resolve_right hV) fun q h1 h2 => (S.first q h1 h2).1
  refine ⟨c', h1, h2, ?_⟩
  obtain ⟨a1, a2, a3⟩ := line_facts (sd Φ) r₀ r₁
  show c'.past.map φ = _
  rw [h3, N8_2Fin.map_join' (e1.trans a1.symm) sub (by rw [a3 S.le]; rintro _ ⟨r, -, rfl⟩; exact realPt_mem _) cφ]
  rfl

/-- The path of a cursor is simple, if it is not a point. -/
theorem runs_simple (hk : ordinary Φ.k) (b : BedOf Φ x y w φ) {c : Cursor} (hc : N11_4Sdg.Runs Φ.k (sd Φ) w c) {a : Curve} (ha : a.Simple)
    (hs : a.trace ⊆ (strokePath φ c).trace) : (strokePath φ c).Simple := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := b.cht.ext; exact hV.2
  obtain ⟨h, X⟩ := runs_st hk b.valid hc
  have sub := X.trav.walk.sub
  rcases X.trav.simple with h1 | h1
  · exact N7_3Fin.simple_map h1 sub cφ b.cht.inj
  · exfalso
    rw [show (strokePath φ c).trace = φ '' c.past.trace from (map_facts sub cφ).2.2, h1, DefectA06.trace_const, image_singleton] at hs
    have := ha ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ((hs (start_mem a)).trans (hs (finish_mem a)).symm)
    exact zero_ne_one this

/-! ### What is read from the beginning of the path -/

theorem path_ext (G : Geo Φ) (h : P.Prefix Q) (hit : (Φ.path P).finish ∈ Φ.W Φ.a) : Φ.path Q = Φ.path P := by
  refine N63_6Fin.thr_prefix h (G.W_closed _) (not_disjoint_iff.2 ⟨_, ?_, hit⟩)
  obtain ⟨-, τ, -, -, hτ, -, e1, -⟩ := N11_4Sdj.any_pieces G P
  rw [e1, (N11_3Fin.seg_ends (N11_3Fin.run_cont P) ⟨le_rfl, zero_le_one⟩ hτ).2]
  exact ⟨τ, hτ, rfl⟩

theorem dep_ext (e : Φ.path Q = Φ.path P) (h : Φ.Dep y P) : Φ.Dep y Q :=
  ⟨by rw [e]; exact h.hit, fun hb => by rw [e]; exact h.boxed hb, fun hb => by rw [e]; exact h.flat hb, fun hb => by rw [e]; exact h.twin hb⟩

theorem front_ext (e : Φ.path Q = Φ.path P) : Φ.front Q = Φ.front P := by
  unfold Strand.front Strand.cross Strand.out; rw [e]

/-! ### The window of a boxed end -/

/-- Near a boxed end the flank is not dead. -/
theorem boxed_rdg (T : N11_4Sch.Site Φ Dm) (hy : Before Φ y) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) {q : Sph} (h : q ∈ wal Φ y) (hn : q ∈ wnd Φ Φ.a) (h0 : q ≠ pt 0) (h1 : q ≠ pole) :
    -2 < rdg Φ q := by
  unfold N11_4Sde.Boxed at hb; unfold rdg
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [hi, ite_eq_left rfl] at hb
    rw [wal_up hi] at h
    rw [ite_eq_left hi, prof_val T.hp T.geo T.ok h hn h0 h1]; linarith
  · rw [hi, ite_eq_right Bool.false_ne_true] at hb
    have h2 : q ∈ closure Φ.s.physicalRay := ((ray_wal hy fun _ => hb.le).subset ⟨h, hn⟩).1
    rw [hi, ite_eq_right Bool.false_ne_true, ite_eq_left h2, prof_val T.hp T.geo T.ok h2 hn h0 h1]
    linarith [le_max_right 0 (-Φ.a.wallValue Φ.u)]

/-- The way along the flank to a mark outside of the window has no points in the window of a boxed end, except perhaps the first point of the flank. -/
theorem leg_far (T : N11_4Sch.Site Φ Dm) (hy : Before Φ y) (hx : Middle x) (b : Bd Φ w φ n B x y) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀)
    (S : Stop Φ w φ r₀ r₁) (hf : fp (sd Φ) φ r₁ ∉ wnd Φ Φ.a) {q : Sph} (hq : q ∈ (leg (sd Φ) φ r₀ r₁).trace) (hn : q ∈ wnd Φ Φ.a) : q = Φ.a.turn (pt 0) := by
  rw [(leg_facts (sd Φ) (lane_of hx b.bed).chart.2 r₀ r₁).2.2 S.le] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  by_contra hne
  have r0 : 0 < r := lt_of_le_of_ne (h0.trans hr.1) fun e => hne (by
    rw [← e]; show φ (realPt (_ * 0)) = _; rw [mul_zero, N7_3Fin.realPt_zero]; exact b.bed.zero)
  have hlt : r < r₁ := lt_of_le_of_ne hr.2 fun e => hf (e ▸ hn)
  obtain ⟨g1, g2⟩ := fp_ends hx b.bed r0
  have h1 := val_read T.hp hx b r0 (win_cst T.hp T.geo T.ok hy hx b r0 hn)
  have h2 := boxed_rdg T hy hb (wal_mem hx b.bed r0.le) hn g1 g2
  linarith [(S.first r hr.1 hlt).1]

/-- So the path along the flank has no more wall interval in this window than before. -/
theorem thin_ext {e : End} {d : ℝ} {o : Set Sph} (hs : P.start = e.turn (pt 0)) (ht : Q.trace ⊆ P.trace ∪ o) (ho : ∀ q ∈ o, q ∈ e.near d → q = e.turn (pt 0))
    (h : N11_4Sdj.ThinAt e d P) : N11_4Sdj.ThinAt e d Q := fun a c hac hn => by
  obtain ⟨z, hz, h1⟩ := h a c hac hn
  refine ⟨z, hz, fun h2 => ?_⟩
  rcases ht h2 with h3 | h3
  · exact h1 h3
  · exact h1 (by rw [ho _ h3 (hn (mem_image_of_mem _ hz)), ← hs]; exact start_mem P)

/-- **`NextStep`.** -/
theorem nextStep (i : Bool) (k : ℝ) (p : Profile) : NextStep i k p := by
  intro n B hk hp h1
  refine Eventually.of_forall fun L A _ J₀ J₁ _ _ s => ⟨(), 0, fun C D D₀ D₁ => ?_⟩
  intro Φ T x y w φ u m z σ r₀ r₁ hx hy hd b hL hσ hR hθ h0 hf S hV m' hK
  have hx' : Middle x := hx.1
  have L0 := ln_of hy hx' b.bed
  have tip : σ.start = m.finish := hσ.start.trans (live_tip T b.bed hL)
  have link := hL.link
  have w0 : (way u m).finish = m.finish := (way_facts T.geo hL.way link).2
  obtain ⟨l1, l2, l3⟩ := leg_facts (sd Φ) (lane_of hx' b.bed).chart.2 r₀ r₁
  have fσ : (m.join σ).finish = σ.finish := N42_1Fin.finish_join tip.symm
  have sσ : (m.join σ).start = u.1.finish := (N42_1Fin.start_join tip.symm).trans link
  have j1 : (m.join σ).finish = (leg (sd Φ) φ r₀ r₁).start := fσ.trans (hf.symm.trans l1.symm)
  -- the path before the stroke, with the stroke, and with the way along the flank
  have hu : (u.2.join u.1).finish = u.1.finish := by
    obtain ⟨g1, g2⟩ := front_path T.geo (way u m)
    rw [show Φ.cross (way u m) = u.1 from congrArg Prod.fst hL.way.front, show Φ.out (way u m) = u.2 from congrArg Prod.snd hL.way.front] at g1
    rw [show Φ.cross (way u m) = u.1 from congrArg Prod.fst hL.way.front] at g2
    rw [g1, g2]
  have e1 : way u (m.join σ) = (way u m).join σ := (N8_2Arc.join_assoc (hu.trans link.symm) tip.symm).symm
  have e2 : way u m' = (way u (m.join σ)).join (leg (sd Φ) φ r₀ r₁) := (N8_2Arc.join_assoc (hu.trans sσ.symm) j1).symm
  have f1 : (way u (m.join σ)).finish = σ.finish := by rw [e1]; exact N42_1Fin.finish_join (w0.trans tip.symm)
  have t1 : (way u (m.join σ)).trace = (way u m).trace ∪ σ.trace := by rw [e1]; exact trace_join (w0.trans tip.symm)
  have j2 : (way u (m.join σ)).finish = (leg (sd Φ) φ r₀ r₁).start := f1.trans (hf.symm.trans l1.symm)
  have t2 : (way u m').trace = (way u (m.join σ)).trace ∪ (leg (sd Φ) φ r₀ r₁).trace := by rw [e2]; exact trace_join j2
  have p1 : (way u m).Prefix (way u m') := by
    rw [e2]
    refine StrongMarkov.prefix_trans ?_ (N10_9Fin.prefix_join j2)
    rw [e1]; exact N10_9Fin.prefix_join (w0.trans tip.symm)
  -- the cursor
  obtain ⟨c, hc, ec⟩ := hR
  obtain ⟨c', c1, c2, c3⟩ := run_on T.hk b.bed hc (by rw [ec, f1]; exact hf) S hV
  rw [ec, ← e2] at c3
  have pe := path_ext T.geo p1 hL.way.dep.hit
  have hσ' : σ.trace ⊆ (way u m').trace := by rw [t2, t1]; exact fun q hq => Or.inl (Or.inr hq)
  have nc : ¬(N11_4Sde.Boxed Φ.i Φ.a Φ.u ∧ m' = Curve.const u.1.finish) := fun h => by
    have h2 : σ.trace ⊆ m'.trace := by
      rw [show m'.trace = (m.join σ).trace ∪ _ from trace_join j1, trace_join tip.symm]; exact fun q hq => Or.inl (Or.inr hq)
    rw [h.2, DefectA06.trace_const] at h2
    exact zero_ne_one (hσ.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ((h2 (start_mem σ)).trans (h2 (finish_mem σ)).symm))
  have far := hK.resolve_left nc
  have fm : m'.finish = fp (sd Φ) φ r₁ := (N42_1Fin.finish_join j1).trans l2
  refine ⟨⟨x, y, .launch, u, m', tidyData φ c'⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, dep_ext pe hL.way.dep, (front_ext pe).trans hL.way.front⟩, ?_, ?_, ?_⟩
  · rw [← c3]; exact runs_simple T.hk b.bed c1 hσ.simple (by rw [c3]; exact hσ')
  · rw [e2, N42_1Fin.start_join j2, e1, N42_1Fin.start_join (w0.trans tip.symm)]; exact hL.way.start
  · rw [t2, t1, disjoint_union_left, disjoint_union_left]
    exact ⟨⟨hL.way.off, by have := hσ.mid; rwa [hL.env.1] at this⟩, L0.dj.mono_left (leg_wal hx' b.bed h0 S.le)⟩
  · exact (N42_1Fin.start_join j1).trans sσ
  · intro hb
    refine thin_ext (P := way u (m.join σ)) ?_ t2.subset (fun q hq hn => leg_far T hy hx' b hb h0 S ?_ hq hn) (hθ hb)
    · rw [e1, N42_1Fin.start_join (w0.trans tip.symm)]; exact hL.way.start
    · rw [← fm]; exact fun h => far.fin (Or.inl h)
  · exact Or.inr ⟨rfl, nc, far, c', c1, c2, c3, rfl⟩

end IGBlueprint.Lib.N11_4Shd

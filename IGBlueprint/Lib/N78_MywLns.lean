import IGBlueprint.Lib.N78_MxtFix
import IGBlueprint.Lib.N78_MxyTxt
import IGBlueprint.Lib.N78_MxiLns
import IGBlueprint.Lib.N78_MufJme

/-!
# Node 78.1, `HeadStep`: the moving path in one lens, seen by `look`

`F` is the held path, `B` a path over it (`Ov F B`), `i` the number of a lens, `[s, t]` the times of the lens on the lift of `B`. `ex b y` is the point of `B` at the
time `y`, `pz y` its place in the chart. `mem_time`: `B` is in the open lens only at times in `(s, t)`. `init`: the path before the lens is known from the chords in the
earlier lenses.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myw

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf IGBlueprint.Lib.N78_Mxt
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N78_SlnFin (phys phys_eq closure_phys)
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one inner Clk exists_clk arc btw inv ChT)

local notation "I" => unitInterval

theorem zero_half : pt 0 ∈ closure half := N10_7.mem_closure_half_pt (by simp)
theorem pole_half : pole ∈ closure half := N17_2Chart.pole_mem
theorem pole_not_half : pole ∉ half := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h

theorem look_of {l : Lens} {z : Sph} (h : z ∈ closure half) : look l z = expPacked (l.chart z) := ite_eq_left h

theorem look_congr {l l' : Lens} (h : EqOn l.chart l'.chart (closure half)) : look l = look l' := by
  funext z
  by_cases hz : z ∈ closure half
  · rw [look_of hz, look_of hz, h hz]
  · rw [look, look, ite_eq_right hz, ite_eq_right hz]

/-- The pieces of a curve on the clock of its lift. -/
theorem part_trace {B : Curve} {b : Passage} {φ ψ : ℝ → ℝ} (hc : Clk B b φ ψ) {y : ℝ} (hy : y ∈ I) : (B.part 0 (φ y)).trace = ex b '' Icc 0 y := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  rw [N15_1.trace_part _ le_rfl (hc.mφ hy).1 (hc.mφ hy).2]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huI : u ∈ I := ⟨hu.1, hu.2.trans (hc.mφ hy).2⟩
    refine ⟨ψ u, ⟨(hc.mψ huI).1, ?_⟩, by rw [← hc.run _ (hc.mψ huI), hc.φψ u huI]⟩
    by_contra h
    have := hc.mono hy (hc.mψ huI) (not_le.1 h)
    rw [hc.φψ u huI] at this
    exact absurd hu.2 (not_le.2 this)
  · rintro ⟨u, hu, rfl⟩
    have huI : u ∈ I := ⟨hu.1, hu.2.trans hy.2⟩
    exact ⟨φ u, ⟨(hc.mφ huI).1, hc.mono.monotoneOn huI hy hu.2⟩, hc.run u huI⟩

section Over

variable {F B : Curve} (ho : Ov F B) {i : lensIdx F}
include ho

omit ho in
theorem dom_gap : points (Lf F i).dom ⊆ gap (heldLift F) ((heldLift F).translate 1) := by
  obtain ⟨z0, -, ed⟩ := (Lf_inc i).1.2.1
  rw [ed]; exact connectedComponentIn_subset _ _

omit ho in
/-- A point of the open half plane goes into the lens. -/
theorem look_half {z : Sph} (hz : z ∈ half) : ∃ u ∈ points (Lf F i).dom, (Lf F i).chart z = packed u ∧ look (Lf F i) z = pt (Complex.exp u) := by
  obtain ⟨u, hu, e⟩ := (Lf_inc i).1.1.2.1 hz
  refine ⟨u, hu, e.symm, ?_⟩
  rw [look_of (subset_closure hz), ← e]
  exact N34_3.expPacked_packed_gap u

omit ho in
theorem look_phys {z : Sph} (hz : z ∈ half) : look (Lf F i) z ∈ phys (Lf F i) := by
  obtain ⟨u, hu, -, e⟩ := look_half (i := i) hz
  rw [e]; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩

theorem look_inj : InjOn (look (Lf F i)) half := by
  intro z hz w hw e
  obtain ⟨u, hu, e1, e2⟩ := look_half (i := i) hz
  obtain ⟨v, hv, e3, e4⟩ := look_half (i := i) hw
  rw [e2, e4] at e
  have h := (gapInj ho).injOn (dom_gap hu) (dom_gap hv) (OnePoint.coe_injective e)
  exact (Lf_inc i).1.1.2.2.2.1.injOn (subset_closure hz) (subset_closure hw) (by rw [e1, e3, h])

theorem look_cont' : ContinuousOn (look (Lf F i)) (closure half) := by
  have T := trip ho
  have hl := (Lf_inc i).1
  have h1 : ContinuousOn (fun y => expPacked ((Lf F i).chart y)) (closure half) :=
    N53_2Fin.exp_cont.comp hl.1.2.2.1 fun y hy => N78_SlnFin.closure_room_Pts T.ha T.hc hl (hl.1.2.2.2.1.mapsTo hy)
  exact h1.congr fun z hz => look_of hz

variable {s t : ℝ} (S : Span (Lf F i) (lf F B) s t)
include S

/-- The place in the chart. -/
theorem place {y : ℝ} (hy : y ∈ Icc s t) :
    inv (Lf F i) (pt (lineArc (lf F B).pos y)) ∈ closure half ∧ look (Lf F i) (inv (Lf F i) (pt (lineArc (lf F B).pos y))) = ex (lf F B) y := by
  obtain ⟨h1, h2⟩ := N77_5FinFst.Len.inv_spec (Lf_inc i).1.1 (N77_5Second.span_room (trip ho).hb S (crs ho i) hy)
  exact ⟨h1, by rw [look_of h1, h2]⟩

omit ho in
theorem look_zero : look (Lf F i) (pt 0) = ex (lf F B) s := by
  rw [look_of zero_half]
  exact congrArg expPacked S.entry

/-- The path is in the open lens only at inner times of the lens; its place is in the open half plane. -/
theorem mem_time {y : ℝ} (hy : y ∈ I) (h : ex (lf F B) y ∈ phys (Lf F i)) :
    y ∈ Ioo s t ∧ inv (Lf F i) (pt (lineArc (lf F B).pos y)) ∈ half := by
  have hv := (Lf_inc i).1.1
  obtain ⟨h1, h2⟩ := tip_dom ho hy h
  have hr : pt (lineArc (lf F B).pos y) ∈ (Lf F i).room := by rw [N77_5Second.arc_mid h1]; exact mem_image_of_mem _ h2
  have hh := N77_5FinFst.Len.inv_room hv hr
  have hm := N77_5Second.mem_span (trip ho).hb S (crs ho i) hy (subset_closure hr)
  refine ⟨⟨hm.1.lt_of_ne ?_, hm.2.lt_of_ne ?_⟩, hh⟩
  · rintro rfl
    rw [← S.entry, show (Lf F i).entry = (Lf F i).chart (pt 0) from rfl, N77_5FinFst.Len.inv_left hv zero_half] at hh
    exact StrongMarkov.pt_zero_not_mem_half hh
  · rintro rfl
    rw [← S.exit, show (Lf F i).exit = (Lf F i).chart pole from rfl, N77_5FinFst.Len.inv_left hv pole_half] at hh
    exact pole_not_half hh

/-- At a time of the lens the path is in the open lens, or on the held path. -/
theorem time_phys {y : ℝ} (hy : y ∈ Icc s t) (h : ex (lf F B) y ∉ F.trace) : ex (lf F B) y ∈ phys (Lf F i) := by
  have T := trip ho
  have hl := (Lf_inc i).1
  obtain ⟨⟨x, y1, A⟩, ⟨x', y1', C⟩, -⟩ := N78_Mxi.spans ho hl
  have h1 : ex (lf F B) y ∈ closure (phys (Lf F i)) := by
    rw [closure_phys T.ha T.hc hl]
    exact ⟨_, N77_5Second.span_room T.hb S (crs ho i) hy, rfl⟩
  rcases N78_Mxi.closure_sub ho hl A C h1 with h2 | ⟨u, hu, e⟩ | ⟨u, hu, e⟩
  · exact h2
  · exact (h (by rw [N78_Mxi.lifts_trace ho.1]; exact ⟨u, ⟨A.s0.1.trans hu.1, hu.2.trans A.t1.2⟩, e⟩)).elim
  · exact (h (by rw [N78_Mxi.lifts_trace ho.1]; exact ⟨u, ⟨C.s0.1.trans hu.1, hu.2.trans C.t1.2⟩, e⟩)).elim

/-- The lift up to the lens. -/
theorem init_eq (hF : Full F) : (fun u => pt (lineArc (lf F B).pos u)) '' Icc 0 s =
    insert (Lf F i).entry (closure (⋃ j ∈ {j : lensIdx F | j ≠ i ∧ ¬ Later F i j}, (btw (lf F B) (Lf F j)).trace)) := by
  have T := trip ho
  have hc := N77_2Fin.arc_cont (pl T.hb)
  have hsI : Icc 0 s ⊆ I := Icc_subset_Icc_right S.s0.2
  refine subset_antisymm ?_ (insert_subset ?_ (closure_minimal ?_ (isCompact_Icc.image_of_continuousOn (hc.mono hsI)).isClosed))
  · rintro _ ⟨u, hu, rfl⟩
    have hm : pt (lineArc (lf F B).pos u) ∈ (fun u => pt (lineArc (lf F B).pos u)) '' Icc 0 t := ⟨u, ⟨hu.1, hu.2.trans S.lt.le⟩, rfl⟩
    rw [fill ho hF S S.lt le_rfl, closure_union] at hm
    rcases hm with hm | hm
    · exact Or.inr hm
    · rw [(arc_facts T.hb S.s0 S.t1 S.lt.le).2.2.1, ((isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc S.s0.1 S.t1.2))).isClosed).closure_eq] at hm
      obtain ⟨v, hv, e⟩ := hm
      have huv := N77_5Second.arc_inj T.hb ⟨S.s0.1.trans hv.1, hv.2.trans S.t1.2⟩ (hsI hu) e
      left
      rw [S.entry]
      show pt (lineArc _ u) = pt (lineArc _ s)
      rw [show u = s by linarith [hu.2, hv.1]]
  · exact ⟨s, ⟨S.s0.1, le_rfl⟩, S.entry.symm⟩
  · refine iUnion₂_subset fun j hj => ?_
    obtain ⟨s', t', S'⟩ := span ho j
    rw [show (N77_5FinFst.Len.btw (lf F B) (Lf F j)).trace = _ from (N77_5Second.between_span T.hb S').1, image_image]
    exact image_mono (Icc_subset_Icc S'.s0.1 (early_le ho hj.1 hj.2 S S'))

end Over

/-- **The path before the lens** is known from the chords in the earlier lenses. -/
theorem init {F B B' : Curve} (hF : Full F) (ho : Ov F B) (ho' : Ov F B') {i : lensIdx F} {s t s' t' : ℝ} (S : Span (Lf F i) (lf F B) s t)
    (S' : Span (Lf F i) (lf F B') s' t') (e : ∀ j : lensIdx F, j ≠ i → lensPart F (Lf F j) B = lensPart F (Lf F j) B') :
    ex (lf F B) '' Icc 0 s = ex (lf F B') '' Icc 0 s' := by
  have h : (fun u => pt (lineArc (lf F B).pos u)) '' Icc 0 s = (fun u => pt (lineArc (lf F B').pos u)) '' Icc 0 s' := by
    rw [init_eq ho S hF, init_eq ho' S' hF]
    congr 2
    refine iUnion₂_congr fun j hj => ?_
    rw [← N77_5FinFst.Len.back (fam ho hF) (lift ho) j, ← N77_5FinFst.Len.back (fam ho' hF) (lift ho') j]
    exact congrArg (fun c : Curve => (c.map (Lf F j).chart).trace) (e j hj.1)
  have h2 := congrArg (image expPacked) h
  rwa [image_image, image_image] at h2

/-- The entry is the start on both lifts or on none. -/
theorem init_zero {F B B' : Curve} (ho' : Ov F B') {i : lensIdx F} {s t s' t' : ℝ} (S : Span (Lf F i) (lf F B) s t)
    (S' : Span (Lf F i) (lf F B') s' t') (h : s = 0) : s' = 0 := by
  subst h
  refine N77_5Second.arc_inj (trip ho').hb S'.s0 ⟨le_rfl, zero_le_one⟩ ?_
  rw [← S'.entry, S.entry, N29_5Fin.lineArc_zero, N29_5Fin.lineArc_zero]

/-- The lens of a seed is a lens of the list. -/
theorem seed_lens {F B : Curve} (ho : Ov F B) (hF : Full F) {z : ℂ} (hz : N78_Mxf.Holds F z) :
    (N78_Mxf.lensAtSeed F z).incident (heldLift F) ((heldLift F).translate 1) ∧ (N78_Mxf.lensAtSeed F z).scaled ∧
    ∃ i : lensIdx F, look (N78_Mxf.lensAtSeed F z) = look (Lf F i) ∧ (∀ q, (N78_Mxf.lensAtSeed F z).traversal q = (Lf F i).traversal q) ∧
      (N78_Mxf.lensAtSeed F z).dom = (Lf F i).dom ∧ pt z ∈ phys (Lf F i) := by
  have h0 : Complex.exp (N78_Mxf.liftSeed (heldLift F) z) = z ∧ ∃ l, gapLensProp (heldLift F) (N78_Mxf.liftSeed (heldLift F) z) l :=
    Classical.epsilon_spec hz
  have h2 : gapLensProp (heldLift F) (N78_Mxf.liftSeed (heldLift F) z) (N78_Mxf.lensAtSeed F z) := Classical.epsilon_spec h0.2
  set l := N78_Mxf.lensAtSeed F z
  obtain ⟨hl, hs, hm, -⟩ := h2
  obtain ⟨i, hi⟩ := (fam ho hF).all (points l.dom) hl.2.1
  have hc := N77_2Fin.core_of_ordered ho
  obtain ⟨e0, e1⟩ := N78_Mlp.ends_same (c := (heldLift F).translate 1) hc.lf (N77_2Fin.proper_deck hc.lf 1) (hc.lo.trans hc.hi) hl (Lf_inc i).1 hi.symm
  have hd : l.dom = (Lf F i).dom := TopologicalSpace.Opens.ext hi.symm
  have he := N78_Mlp.chart_same ho hl (Lf_inc i).1 hs (Lf_inc i).2 hd
  exact ⟨hl, hs, i, look_congr he, N78_Mlp.traversal_same he e0 e1, hd, ⟨z, ⟨_, hi.symm ▸ hm, h0.1⟩, rfl⟩⟩

end IGBlueprint.Lib.N78_Myw

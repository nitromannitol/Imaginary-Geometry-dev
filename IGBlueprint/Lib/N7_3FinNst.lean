import IGBlueprint.Lib.N7_3FinFitM
import IGBlueprint.Lib.N7_3FinRuns
import IGBlueprint.Lib.N8_1FinChn
import IGBlueprint.Lib.N42_1FinSampler

/-!
# Node 7.3: one step of a pass is a measurable map

The state of a cursor is its arc, its word and its chart on the closed half-plane. `nst` and `nfd` are
measurable maps that give the next state and the next field from the state, the stage and the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N8_1Fin (bk bk_congr fill_bk measurable_bk Reg reg_facts measurableSet_reg st
  imgB measurable_imgB step_st actS conS arcOf nxt along_sub line_sub emb_translate)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The states of a pass. -/
abbrev Cst := N8_1Fin.St

/-- The stage launched from a word; a constant when the word is not ready. -/
def smp (k : ℝ) (p : Word × HField) : Stage := if p.1.ready then sampleStage (k, p.1, p.2) else default

theorem measurableSet_rdy : MeasurableSet {w : Word | w.ready} := N42_1Fin.measurableSet_ready measurable_id

theorem measurable_smp (k : ℝ) : Measurable (smp k) :=
  Measurable.ite (measurable_fst measurableSet_rdy)
    (N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
    measurable_const

/-- The states and stages at which the pass ends. -/
def lst (s : Side) : Set (Cst × Stage) := {p | (p.1.2.1.ready ∧ p.2.life = ⊤) ∨
  (¬ p.1.2.1.ready ∧ p.1.2.1.sites s ∩ s.ray = ∅)}

theorem measurable_wd : Measurable fun p : Cst × Stage => p.1.2.1 :=
  measurable_fst.comp (measurable_snd.comp measurable_fst)

theorem measurable_ch : Measurable fun p : Cst × Stage => p.1.2.2 :=
  measurable_snd.comp (measurable_snd.comp measurable_fst)

theorem measurableSet_lst (s : Side) : MeasurableSet (lst s) := by
  have h1 : MeasurableSet {p : Cst × Stage | p.1.2.1.ready} := measurable_wd measurableSet_rdy
  have h2 : MeasurableSet {p : Cst × Stage | p.2.life = ⊤} :=
    (PathMeasurable.measurable_life.comp measurable_snd) (measurableSet_singleton ⊤)
  exact (h1.inter h2).union (h1.compl.inter (measurable_wd (measurableSet_noSites s)))

theorem measurable_translate (z : Sph) : Measurable fun x : ℝ => translate (x : ℂ) z := by
  induction z using OnePoint.rec with
  | infty => exact measurable_const
  | coe w =>
    show Measurable fun x : ℝ => pt (w + x)
    exact PathMeasurable.measurable_pt.comp
      (Complex.continuous_ofReal.measurable.const_add w)

/-- The chart of the piece. -/
def zet (s : Side) (p : Cst × Stage) : BankMap :=
  if p.1.2.1.ready then zipB p.2 else bk (translate ((nextMark p.1.2.1 s : ℝ) : ℂ))

theorem measurable_zet (s : Side) : Measurable (zet s) := by
  refine Measurable.ite (measurable_wd measurableSet_rdy) (measurable_zipB.comp measurable_snd) ?_
  have h1 : Measurable fun x : ℝ => (translate (x : ℂ) : SphereMap) :=
    Measurable.of_eval measurable_translate
  exact measurable_bk.comp (h1.comp ((measurable_nextMark s).comp measurable_wd))

theorem measurable_linePiece : Measurable fun x : ℝ => linePiece 0 x := by
  simp_rw [linePiece_eq]
  refine CurveBorel.continuous_ofRaw.measurable.comp (Continuous.measurable ?_)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
    ((continuous_subtype_val.comp continuous_snd).mul continuous_fst))

/-- The curve of the piece, before the chart. -/
def pce (s : Side) (p : Cst × Stage) : Curve :=
  if p.1.2.1.ready then pth p.2 else
    if p.1.2.1.sites s ∩ s.ray = ∅ then alongRay s else linePiece 0 (nextMark p.1.2.1 s)

theorem measurable_pce (s : Side) : Measurable (pce s) :=
  Measurable.ite (measurable_wd measurableSet_rdy) (measurable_pth.comp measurable_snd)
    (Measurable.ite (measurable_wd (measurableSet_noSites s)) measurable_const
      (measurable_linePiece.comp ((measurable_nextMark s).comp measurable_wd)))

/-- The arc after the piece. -/
def narc (s : Side) (p : Cst × Stage) : Curve := p.1.1.join (imgB (p.1.2.2, pce s p))

theorem measurable_narc (s : Side) : Measurable (narc s) :=
  CurveMeas.measurable_join.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_imgB.comp (measurable_ch.prodMk (measurable_pce s))))

/-- The word after the piece. -/
def nwd (k : ℝ) (s : Side) (p : Cst × Stage) : Word :=
  if p.1.2.1.ready then (cv p.2).reword p.1.2.1 (tm (p.1.2.1, p.2)) else
    p.1.2.1.atNewRoot k (nextMark p.1.2.1 s)

theorem measurable_nwd (k : ℝ) (s : Side) : Measurable (nwd k s) :=
  Measurable.ite (measurable_wd measurableSet_rdy)
    (measurable_rew.comp (measurable_wd.prodMk measurable_snd))
    (N42_1Fin.measurable_atNewRoot measurable_wd k ((measurable_nextMark s).comp measurable_wd))

/-- The state after the piece. -/
def nst (k : ℝ) (s : Side) (p : Cst × Stage) : Cst :=
  (narc s p, nwd k s p, bk (fillChart p.1.2.2 ∘ fillChart (zet s p)))

theorem measurable_nst (k : ℝ) (s : Side) : Measurable (nst k s) := by
  refine (measurable_narc s).prodMk ((measurable_nwd k s).prodMk (measurable_bk.comp ?_))
  refine Measurable.of_eval fun z => ?_
  exact measurable_fillChart.comp (measurable_ch.prodMk (measurable_fillChart.comp
    ((measurable_zet s).prodMk measurable_const)))

/-- The field after the piece. -/
def nfd (k : ℝ) (s : Side) (p : (Cst × Stage) × HField) : HField := fld k s (zet s p.1, p.2)

theorem measurable_nfd (k : ℝ) (s : Side) : Measurable (nfd k s) :=
  (measurable_fld k s).comp (((measurable_zet s).comp measurable_fst).prodMk measurable_snd)

/-! ### The step of a cursor -/

theorem Trav.sees {s : Side} {f : SphereMap} {P : Curve} (h : Trav s f P) : Sees s f := by
  by_contra hn
  have h1 : ∀ q : ℚ, s.sign * q ≤ 0 → f (realPt q) ∈ P.trace := fun q hq => by
    have h2 : f (realPt q) ∈ f '' shut s := ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [h.left] at h2
    exact h2.resolve_left fun h3 => hn ⟨q, h3⟩
  have hcl : IsClosed {y : ℝ | f (realPt y) ∈ P.trace} := by
    have h2 : Continuous fun y : ℝ => f (realPt y) :=
      h.emb.cont.comp_continuous N4_5ZE.continuous_realPt fun y => realPt_mem y
    exact (N9_8.isClosed_trace P).preimage h2
  have h3 : ∀ y : ℝ, s.sign * y < 0 → f (realPt y) ∈ P.trace := by
    intro y hy
    by_contra hm
    have h4 : ∀ᶠ z in 𝓝 y, s.sign * z < 0 ∧ f (realPt z) ∉ P.trace :=
      Filter.Eventually.and ((continuous_const.mul continuous_id).tendsto y |>.eventually
        (Iio_mem_nhds hy)) (hcl.isOpen_compl.mem_nhds hm)
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open isOpen_interior
      ⟨y, mem_interior_iff_mem_nhds.2 h4⟩
    have hq' := interior_subset hq
    exact hq'.2 (h1 q hq'.1.le)
  -- the point `f (realPt y)` over an opposite point lies on the trace
  have h5 : realPt s.opp.sign ∈ s.opp.physicalRay := ⟨_, by
    show 0 < s.opp.sign * s.opp.sign
    rw [sign_sq]
    exact one_pos, rfl⟩
  have h6 : realPt s.opp.sign ∈ f '' shut s := by rw [h.left]; exact Or.inl h5
  obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h6
  rcases (show s.sign * y ≤ 0 from hy).lt_or_eq with h7 | h7
  · exact disjoint_left.1 h.walk.off (e ▸ h3 y h7) h5
  · have hy0 : y = ((0 : ℚ) : ℝ) := by
      rw [Rat.cast_zero]; exact (mul_eq_zero.1 h7).resolve_left (sign_ne s)
    refine disjoint_left.1 h.walk.off (e ▸ ?_) h5
    rw [hy0]
    exact h1 0 (by simp)

variable {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}

theorem isLast_iff : isLast k s c ↔ (st c, smp k (c.w, c.h)) ∈ lst s := by
  unfold isLast lst smp
  by_cases hr : c.w.ready
  · simp [hr, st]
  · simp [hr, st]

theorem imgB_eq {F : BankMap} {d : Curve} (hd : d.trace ⊆ closure half) :
    imgB (F, d) = d.map (fillChart F) := ite_eq_left hd

/-- **One step of a pass on states and fields.** -/
theorem step_eq (hk : ordinary k) (hS : St k s u h c)
    (hfit : c.w.ready → (c.w, smp k (c.w, c.h)) ∈ fitSet s)
    (hl : (st c, smp k (c.w, c.h)) ∉ lst s) :
    st (c.step k s) = nst k s (st c, smp k (c.w, c.h)) ∧
      (c.step k s).h = nfd k s ((st c, smp k (c.w, c.h)), c.h) := by
  have hc := hS.trav.emb.cont
  have hd : ¬ c.done = true := by rw [hS.run]; exact Bool.false_ne_true
  obtain ⟨h1, h2⟩ := step_st (k := k) (s := s) hc hd
  have hwd : (st c).2.1 = c.w := rfl
  by_cases hr : c.w.ready
  · have hsm : smp k (c.w, c.h) = sampleStage (k, c.w, c.h) := ite_eq_left hr
    rw [hsm] at hfit hl ⊢
    obtain ⟨hR, hF⟩ := hfit hr
    set a := sampleStage (k, c.w, c.h) with ha
    have hlt : a.life ≠ ⊤ := fun e => hl (Or.inl ⟨hr, e⟩)
    obtain ⟨-, h3, -⟩ := (h1 hr hR).2 hlt
    obtain ⟨h4, h5⟩ := reg_facts hR
    obtain ⟨h6, h7⟩ := h5 hlt
    obtain ⟨x, hX, -, -⟩ := hF.stop_at (lt_top_iff_ne_top.2 hlt)
    have hz : zet s (st c, a) = bk (a.zipChart a.life.toNNReal) := by
      unfold zet
      rw [hwd, ite_eq_left hr, zipB_eq hR hlt]
    constructor
    · rw [h3]
      unfold actS nst narc nwd arcOf pce
      rw [hwd, ite_eq_left hr, ite_eq_left hr, pth_eq hR, cv_eq hR, imgB_eq h4, hz]
      refine congrArg (Prod.mk _) (congrArg (Prod.mk _) (bk_congr fun z hz' => ?_))
      show _ = fillChart (st c).2.2 (fillChart (bk _) z)
      rw [fill_bk h6 hz']
      rfl
    · have e : (c.step k s).h = a.active k c.h a.life.toNNReal := by
        unfold Cursor.step
        rw [ite_eq_right hd, ite_eq_left hr]
        unfold Cursor.activeStep
        simp only [← ha, hlt, ite_false]
      rw [e]
      unfold nfd
      rw [hz]
      exact (hX.frel c.h).fld hX.emb hX.trav.sees
  · have hE : c.w.sites s ∩ s.ray ≠ ∅ := fun e => hl (Or.inr ⟨hr, e⟩)
    obtain ⟨-, h3, -⟩ := (h2 hr).2 hE
    have hthr := hS.hgt.thr hk hS.ord hr
    obtain ⟨g1, -, -, -, -⟩ := conn_facts hk hS.ord hS.trav hS.hgt hthr hE
    obtain ⟨g2, -, -⟩ := trav_translate g1
    have hz : zet s (st c, smp k (c.w, c.h)) = bk (translate ((nextMark c.w s : ℝ) : ℂ)) := by
      unfold zet
      rw [hwd, ite_eq_right hr]
    constructor
    · rw [h3]
      unfold conS nst narc nwd arcOf pce
      have hls : (linePiece 0 (nextMark c.w s)).trace ⊆ closure half := line_sub s c.w
      rw [hwd, ite_eq_right hr, ite_eq_right hr, ite_eq_right hE, show nxt s c.w = nextMark c.w s from rfl,
        imgB_eq hls, hz]
      refine congrArg (Prod.mk _) (congrArg (Prod.mk _) (bk_congr fun z hz' => ?_))
      show _ = fillChart (st c).2.2 (fillChart (bk _) z)
      rw [fill_bk g2.emb.cont hz']
      rfl
    · have e : (c.step k s).h = pullAdd hWin (fun z => z + ((nextMark c.w s : ℝ) : ℂ)) (fun _ => 0) c.h := by
        unfold Cursor.step
        rw [ite_eq_right hd, ite_eq_right hr]
        unfold Cursor.connect
        simp only [hE, ite_false]
        rfl
      rw [e]
      unfold nfd
      rw [hz]
      refine FRel.fld ?_ g2.emb g2.sees
      have h8 := FRel.scale (k := k) (s := s) one_pos (nextMark c.w s) c.h
      rw [translate_eq]
      convert h8 using 2
      funext z
      simp

end IGBlueprint.Lib.N7_3Fin

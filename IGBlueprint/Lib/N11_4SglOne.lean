import IGBlueprint.Lib.N11_4SglStr
import IGBlueprint.Lib.N11_4SglDed
import IGBlueprint.Lib.N11_4SdgLaw

/-! # Node 11.4, one pass at the gate: the law of one stroke

`one_stroke`: **the Markov property at the gate for the stroke which begins at a cursor `c`**, for the pictures `whole φ c`, tested with functions. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdg IGBlueprint.Lib.N11_4Rgd
open IGBlueprint.Lib.N8_1Fin (Reg)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {A : Scheme} {Φ : Strand A} {t : Side} {w : Wall} {φ : SphereMap} {c : Cursor} {a : Stage}

/-- The chord of the stroke, in the coordinates of the box. -/
abbrev zch (Φ : Strand A) (φ : SphereMap) (c : Cursor) : ChordData := zoomData Φ.J₁.e (ht Φ) (tidyData φ c)

theorem zch_good (H : Hyp Φ t w φ) (hS : ∃ h, St Φ.k t w h c) (hr : c.w.ready) : (zch Φ φ c).good :=
  N11_4ProtectedStroke.good_zoom (tidy_good H hS hr) Φ.J₁.e (ht Φ)

theorem dil_inj {s : ℝ} (hs : 0 < s) : Function.Injective (dilation s) := (dilationHomeo hs.ne').injective

theorem zch_inj (H : Hyp Φ t w φ) (hS : ∃ h, St Φ.k t w h c) : InjOn (zch Φ φ c).f (closure half) := by
  obtain ⟨h, S⟩ := hS
  exact (dil_inj (Real.exp_pos _)).comp_injOn (H.cht.inj.comp S.trav.emb.inj S.trav.emb.maps)

theorem zch_law (H : Hyp Φ t w φ) (hS : ∃ h, St Φ.k t w h c) : chordal Φ.k c.w = chordal Φ.k (zch Φ φ c).w := by
  obtain ⟨h, S⟩ := hS
  exact (tidy_same H.hk.1 S.ord).1.symm

/-- The path up to the gate, from its picture in the box. -/
def jn (Φ : Strand A) (φ : SphereMap) (c : Cursor) (u : Curve) : Curve := (c.past.map φ).join (zoomEnd Φ.J₁.e (-(ht Φ)) u)

theorem meas_jn : Measurable (jn Φ φ c) :=
  CurveMeas.measurable_join.comp (measurable_const.prodMk (N11_4ProtectedStroke.meas_zoom _ _))

/-- The picture of the stage in the box. -/
theorem pic_eq (H : Hyp Φ t w φ) (S : Stg Φ t w c a) (ha : a ∈ Reg) : pic (zch Φ φ c) a = zoomEnd Φ.J₁.e (ht Φ) (a.path.map (psi φ c)) := by
  unfold pic
  rw [pth_eq ha, N14_4.mapOnTrace_apply S.fit.walk.sub, N11_4ProtectedStroke.zoom_apply]
  exact (N17_2Chart.map_map half_cpt isCompact_univ S.fit.walk.sub (psi_cont H S.st) (mapsTo_univ _ _) (N11_4ProtectedStroke.cont_zoom _ _).continuousOn).symm

/-- **The parts of one stroke at the gate.** -/
theorem stroke_facts (H : Hyp Φ t w φ) (S : Stg Φ t w c a) (ha : a ∈ Reg) (hm : Disjoint (c.past.map φ).trace (gt Φ)) :
    (a ∈ cutSet (zch Φ φ c) Φ.F₁.F.box.v ↔ whole φ c a.path ∈ Hit Φ) ∧
    (whole φ c a.path ∈ Hit Φ →
      (pic (zch Φ φ c) a).through Φ.F₁.F.box.v = zoomEnd Φ.J₁.e (ht Φ) ((a.path.map (psi φ c)).through (gt Φ)) ∧
      thr Φ (whole φ c a.path) = jn Φ φ c ((pic (zch Φ φ c) a).through Φ.F₁.F.box.v) ∧
      aft Φ (whole φ c a.path) = zoomEnd Φ.J₁.e (-(ht Φ)) ((pic (zch Φ φ c) a).after ((pic (zch Φ φ c) a).through Φ.F₁.F.box.v)) ∧
      ((pic (zch Φ φ c) a).after ((pic (zch Φ φ c) a).through Φ.F₁.F.box.v) ∈ {y : Curve | y.finish = (zch Φ φ c).goal ∧ Φ.F₁.F.outer.follows y} ↔
        whole φ c a.path ∈ Fol Φ ∧ a.path.finish = pole)) := by
  have hs := S.fit.walk.sub
  have hZ := N11_3Fin.v_closed H.box
  have cz := N11_4ProtectedStroke.cont_zoom Φ.J₁.e (ht Φ)
  have cψ := psi_cont H S.st
  set r := a.path.map (psi φ c) with hr
  have e0 : pic (zch Φ φ c) a = zoomEnd Φ.J₁.e (ht Φ) r := pic_eq H S ha
  obtain ⟨e1, e2⟩ : (pic (zch Φ φ c) a).through Φ.F₁.F.box.v = zoomEnd Φ.J₁.e (ht Φ) (r.through (gt Φ)) ∧
      (pic (zch Φ φ c) a).after ((pic (zch Φ φ c) a).through Φ.F₁.F.box.v) = zoomEnd Φ.J₁.e (ht Φ) (r.after (r.through (gt Φ))) := by
    rw [e0]; exact map_cut cz hZ
  have fz : ∀ q : Curve, (zoomEnd Φ.J₁.e (ht Φ) q).finish = dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) q.finish := fun q =>
    N62_6Fin.finish_map' cz.continuousOn
  have fr : r.finish = psi φ c a.path.finish := (map_facts hs cψ).2.1
  obtain ⟨we, wl⟩ := whole_eq H S.st S.fit.walk.start hs
  refine ⟨⟨fun hC => ?_, fun hh => ⟨?_, fun h => ?_⟩⟩, fun hh => ?_⟩
  · have h1 : ((pic (zch Φ φ c) a).through Φ.F₁.F.box.v).finish ∈ Φ.F₁.F.box.v := hC.1
    rw [e1, fz] at h1
    have h2 : (r.through (gt Φ)).finish ∈ gt Φ := h1
    show ((whole φ c a.path).through (gt Φ)).finish ∈ gt Φ
    rw [hit_iff H.closed, we, trace_join wl, disjoint_union_left, not_and_or]
    exact Or.inr ((hit_iff H.closed).1 h2)
  · show ((pic (zch Φ φ c) a).through Φ.F₁.F.box.v).finish ∈ Φ.F₁.F.box.v
    rw [e1, fz]
    exact (whole_cut H S.st S.fit.walk.start hs hm hh).1
  · rw [e1, e0] at h
    have h2 := congrArg (zoomEnd Φ.J₁.e (-(ht Φ))) h
    rw [N11_4ProtectedStroke.zoom_cancel_neg, N11_4ProtectedStroke.zoom_cancel_neg] at h2
    have h3 := (whole_cut H S.st S.fit.walk.start hs hm hh).1
    rw [← hr, h2, fr] at h3
    exact fin_off H S hm h3
  · obtain ⟨-, w2, w3⟩ := whole_cut H S.st S.fit.walk.start hs hm hh
    refine ⟨e1, ?_, ?_, ?_⟩
    · unfold jn
      rw [e1, N11_4ProtectedStroke.zoom_cancel_neg]; exact w2
    · rw [e2, N11_4ProtectedStroke.zoom_cancel_neg]; exact w3
    · rw [e2]
      have g1 : (zoomEnd Φ.J₁.e (ht Φ) (r.after (r.through (gt Φ)))).finish = (zch Φ φ c).f a.path.finish := by
        rw [fz, (after_finish H.closed).1, fr]; rfl
      show (_ ∧ _) ↔ (_ ∧ _)
      rw [g1, and_comm]
      refine and_congr ?_ ⟨fun h => zch_inj H S.st (hs (finish_mem _)) N17_2Chart.pole_mem h, fun h => by rw [h]; rfl⟩
      show Φ.F₁.F.outer.follows _ ↔ Φ.F₁.F.outer.follows (zoomEnd Φ.J₁.e (ht Φ) ((whole φ c a.path).after ((whole φ c a.path).through (gt Φ))))
      rw [w3]

/-- Almost every stage is a stroke. -/
theorem ae_stg (H : Hyp Φ t w φ) (hR : N11_4Sdg.Runs Φ.k t w c) (hS : ∃ h, St Φ.k t w h c) (hr : c.w.ready) :
    ∀ᵐ a ∂stageLaw Φ.k c.w, a ∈ Reg ∧ Stg Φ t w c a := by
  obtain ⟨h, S⟩ := id hS
  have hc : Cls Φ.k t c.w := ⟨S.ord, fun r hr' => S.hgt.cum_opp H.hk S.ord hr'⟩
  filter_upwards [ae_smp_fit H.hk hr hc, ae_dead H.hk hr hc] with a h1 h2
  exact ⟨h1.1, hR, hS, hr, h1.2, h2⟩

/-- **The Markov property at the gate, for one stroke.** -/
theorem one_stroke (H : Hyp Φ t w φ) (hR : N11_4Sdg.Runs Φ.k t w c) (hS : ∃ h, St Φ.k t w h c) (hr : c.w.ready)
    (hm : Disjoint (c.past.map φ).trace (gt Φ)) (K : Kernel Curve Curve) (hK : ∀ P c z b d, Under t w φ Φ P c z b d → K P = N11_4Sda.awl Φ d)
    {F : Curve × Curve → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, (if whole φ c a.path ∈ Hit Φ ∧ whole φ c a.path ∈ Fol Φ ∧ a.path.finish = pole then
        F (thr Φ (whole φ c a.path), aft Φ (whole φ c a.path)) else 0) ∂stageLaw Φ.k c.w =
      ∫⁻ a, (if whole φ c a.path ∈ Hit Φ then
        ∫⁻ y, F (thr Φ (whole φ c a.path), y) ∂(K.map (zoomEnd Φ.J₁.e (-(ht Φ)))) (thr Φ (whole φ c a.path)) else 0) ∂stageLaw Φ.k c.w := by
  have hd := zch_good H hS hr
  have mz := N11_4ProtectedStroke.meas_zoom Φ.J₁.e (-(ht Φ))
  have hst : c.past.finish = c.chart (pt 0) := by obtain ⟨h, S⟩ := hS; exact S.trav.tip
  have hpast : (zch Φ φ c).launch ∉ Φ.F₁.F.box.v := by
    intro h
    have h2 : φ (c.chart (pt 0)) ∈ (c.past.map φ).trace := by
      obtain ⟨h, S⟩ := hS
      rw [(map_facts S.trav.walk.sub H.cont).2.2, ← hst]
      exact ⟨_, finish_mem _, rfl⟩
    exact disjoint_left.1 hm h2 h
  have hgoal : (zch Φ φ c).goal ∉ Φ.F₁.F.box.v := by
    intro h
    have h' : φ (c.chart pole) ∈ gt Φ := h
    obtain ⟨h, S⟩ := hS
    rw [S.trav.emb.inf] at h'
    exact H.inf (H.gt_half h')
  obtain ⟨L, hL, g1, g2⟩ := gate_test H.hk hd (zch_inj H hS) (N11_3Fin.v_closed H.box) H.sub hpast hgoal hr (zch_law H hS)
  set S₀ : Set Curve := {y : Curve | y.finish = (zch Φ φ c).goal ∧ Φ.F₁.F.outer.follows y} with hS₀
  have mS₀ : MeasurableSet S₀ := (N11_3Fin.meas_finish (A := {(zch Φ φ c).goal}) isClosed_singleton).inter (N11_3Fin.meas_follows H.tube)
  let G : Curve × Curve → ℝ≥0∞ := (Prod.snd ⁻¹' S₀).indicator fun x => F (jn Φ φ c x.1, zoomEnd Φ.J₁.e (-(ht Φ)) x.2)
  have hG : Measurable G := (hF.comp ((meas_jn.comp measurable_fst).prodMk (mz.comp measurable_snd))).indicator (measurable_snd mS₀)
  have ae := ae_stg H hR hS hr
  have e1 := g1 G hG
  refine Eq.trans (lintegral_congr_ae (ae.mono fun a ha => ?_)) (e1.trans (lintegral_congr_ae ((ae.and g2).mono fun a ha => ?_)))
  · obtain ⟨f1, f2⟩ := stroke_facts H ha.2 ha.1 hm
    beta_reduce
    by_cases hh : whole φ c a.path ∈ Hit Φ
    · obtain ⟨-, k2, k3, k4⟩ := f2 hh
      rw [indicator_of_mem (f1.2 hh)]
      by_cases hf : whole φ c a.path ∈ Fol Φ ∧ a.path.finish = pole
      · rw [if_pos ⟨hh, hf⟩]
        refine Eq.trans ?_ (indicator_of_mem (s := Prod.snd ⁻¹' S₀) (k4.2 hf) _).symm
        rw [k2, k3]
      · rw [if_neg fun h => hf h.2]
        exact (indicator_of_notMem (s := Prod.snd ⁻¹' S₀) (mt k4.1 hf) _).symm
    · rw [indicator_of_notMem (mt f1.1 hh), if_neg fun h => hh h.1]
  · obtain ⟨⟨hreg, S⟩, g3⟩ := ha
    obtain ⟨f1, f2⟩ := stroke_facts H S hreg hm
    beta_reduce
    by_cases hh : whole φ c a.path ∈ Hit Φ
    · obtain ⟨k1, k2, -, -⟩ := f2 hh
      rw [indicator_of_mem (f1.2 hh), if_pos hh]
      obtain ⟨b, d, U⟩ := under_of H S hm hh
      have hb : Back (zch Φ φ c) ((pic (zch Φ φ c) a).through Φ.F₁.F.box.v) b := by rw [k1]; exact U.back
      have e2 := g3 (f1.2 hh) b hb
      have hgd : (slit (zch Φ φ c) b).good := hb.good
      have e3 : K (thr Φ (whole φ c a.path)) = Φ.F₁.F.outer.complete (slit (zch Φ φ c) b) Φ.k := by
        rw [show K (thr Φ (whole φ c a.path)) = N11_4Sda.awl Φ d from hK _ _ _ _ _ U, U.stroke.dom]
        unfold N11_4Sda.awl
        rw [zoom_inv]
      have goal : (slit (zch Φ φ c) b).goal = (zch Φ φ c).goal := U.stroke.gate.goal
      have once : ∀ q ∈ closure half, (slit (zch Φ φ c) b).f q = (slit (zch Φ φ c) b).goal → q = pole := fun q hq h => by
        refine back_pole hb hq (zch_inj H hS (seg_maps' hb hq) N17_2Chart.pole_mem ?_)
        exact h.trans goal
      have m1 : Measurable fun y => F (thr Φ (whole φ c a.path), y) := hF.comp (measurable_const.prodMk measurable_id)
      have m2 : Measurable fun y => F (thr Φ (whole φ c a.path), zoomEnd Φ.J₁.e (-(ht Φ)) y) := hF.comp (measurable_const.prodMk mz)
      rw [Kernel.map_apply _ mz, e3, lintegral_map m1 mz, e2, ← complete_test H.hk hgd once H.tube m2, goal]
      refine lintegral_congr fun y => ?_
      show S₀.indicator (fun y => F (jn Φ φ c _, _)) y = _
      rw [← k2]
    · rw [indicator_of_notMem (mt f1.1 hh), if_neg hh]

end IGBlueprint.Lib.N11_4Sgl

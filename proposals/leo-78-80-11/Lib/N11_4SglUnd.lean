import IGBlueprint.Lib.N11_4SglDefs
import IGBlueprint.Lib.N11_4SglTip
import IGBlueprint.Lib.N11_4RgdScl
import IGBlueprint.Lib.N11_4RgdSeg
import IGBlueprint.Lib.N8_2FinJn
import IGBlueprint.Lib.N11_4SdjEvt

/-! # Node 11.4, one pass at the gate: the stroke at the gate

`Hyp`: the hypotheses of `LawStepP`. `Stg`: a stroke of the pass. `under_of`: **a stroke whose picture comes to the gate, after a past which does not, gives `Under`**. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdg IGBlueprint.Lib.N11_4Rgd IGBlueprint.Lib.StrongMarkov

variable {A : Scheme}

/-- The hypotheses of `LawStepP`. -/
structure Hyp (Φ : Strand A) (t : Side) (w : Wall) (φ : SphereMap) : Prop where
  hk : ordinary Φ.k
  valid : w.valid
  cht : Cht φ
  zero : φ (pt 0) ∉ half
  inf : φ pole ∉ half
  tube : Φ.F₁.F.outer.valid
  box : Φ.F₁.F.box.valid
  sub : Φ.F₁.F.box.v ⊆ half
  off : Off Φ t w φ

/-- The stroke `a` which begins at the cursor `c`. -/
structure Stg (Φ : Strand A) (t : Side) (w : Wall) (c : Cursor) (a : Stage) : Prop where
  runs : N11_4Sdg.Runs Φ.k t w c
  st : ∃ h, St Φ.k t w h c
  ready : c.w.ready
  fit : Fit t c.w a
  dead : a.path.trace ∩ dead t c.w ⊆ {a.path.finish}

variable {Φ : Strand A} {t : Side} {w : Wall} {φ : SphereMap} {c : Cursor} {a : Stage}

theorem gt_pre (Φ : Strand A) : gt Φ = dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) ⁻¹' Φ.F₁.F.box.v := rfl

theorem Hyp.closed (H : Hyp Φ t w φ) : IsClosed (gt Φ) :=
  (N11_3Fin.v_closed H.box).preimage (N11_4ProtectedStroke.cont_zoom _ _)

theorem Hyp.gt_half (H : Hyp Φ t w φ) : gt Φ ⊆ half := fun q hq =>
  (dilationHomeo_mem_half (Real.exp_pos _) q).1 (H.sub hq)

theorem Hyp.cont (H : Hyp Φ t w φ) : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := H.cht.ext; exact hV.2

/-- The chart of a stroke. -/
abbrev psi (φ : SphereMap) (c : Cursor) : SphereMap := φ ∘ c.chart

theorem psi_cont (H : Hyp Φ t w φ) (S : ∃ h, St Φ.k t w h c) : ContinuousOn (psi φ c) (closure half) := by
  obtain ⟨h, S⟩ := S
  exact H.cont.comp S.trav.emb.cont S.trav.emb.maps

/-- The chord of a stroke is good. -/
theorem tidy_good (H : Hyp Φ t w φ) (S : ∃ h, St Φ.k t w h c) (hr : c.w.ready) : (tidyData φ c).good := by
  obtain ⟨h, S⟩ := S
  obtain ⟨V, hV, hVh⟩ := H.cht.ext
  obtain ⟨h1, h2⟩ := extended_emb hV hVh S.trav.emb
  exact ⟨(tidy_same H.hk.1 S.ord).2.1.2 hr, h1, h2.trans hVh⟩

/-- **A stroke meets the gate only in the open half-plane.** -/
theorem gate_in (H : Hyp Φ t w φ) (S : ∃ h, St Φ.k t w h c) (hm : Disjoint (c.past.map φ).trace (gt Φ)) {p : Sph} (hp : p ∈ closure half)
    (ho : p ∉ t.opp.physicalRay) (hg : psi φ c p ∈ gt Φ) : p ∈ half := by
  obtain ⟨h, S⟩ := S
  have hT := S.trav
  rcases N7_4.mem_closure_half_cases t hp with h1 | rfl | rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact h1
  · refine absurd hg (disjoint_left.1 hm ?_)
    rw [(map_facts hT.walk.sub H.cont).2.2]
    exact ⟨_, finish_mem _, by rw [hT.tip]; rfl⟩
  · refine absurd (H.gt_half hg) ?_
    show φ (c.chart pole) ∉ half
    rw [hT.emb.inf]; exact H.inf
  · obtain ⟨r, hr, e⟩ := trav_ray hT hy
    refine absurd hg ?_
    show φ (c.chart (realPt y)) ∉ gt Φ
    rw [← e, show r = t.sign * (t.sign * r) by rw [← mul_assoc, sign_sq, one_mul]]
    exact H.off.gate _ hr
  · exact absurd ⟨y, hy, rfl⟩ ho

/-- The end of a stroke is not on the gate. -/
theorem fin_off (H : Hyp Φ t w φ) (S : Stg Φ t w c a) (hm : Disjoint (c.past.map φ).trace (gt Φ)) : psi φ c a.path.finish ∉ gt Φ := by
  intro hg
  have h1 := gate_in H S.st hm (S.fit.walk.sub (finish_mem _)) (fun h => disjoint_left.1 S.fit.off (finish_mem _) h) hg
  rcases eq_or_ne a.life ⊤ with hl | hl
  · have : a.path.finish = pole := by
      show (Curve.ofFun a.fromTime).finish = _
      have hF := N4_3Start.fromTime_continuousOn S.fit.gen
      rw [← N11_3Fin.seg_all, (N11_3Fin.seg_ends hF ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).2]
      simp [Stage.fromTime, Stage.endPoint, hl]
    rw [this] at h1
    exact N17_2Comp.pole_not_mem_half h1
  · obtain ⟨x, hX, -, -⟩ := S.fit.stop_at (lt_top_iff_ne_top.2 hl)
    rw [hX.fin] at h1
    exact realPt_not_half x h1

/-- The whole picture up to the end of the stroke. -/
def whole (φ : SphereMap) (c : Cursor) (a : Curve) : Curve := (c.past.join (a.map c.chart)).map φ

theorem whole_eq (H : Hyp Φ t w φ) (S : ∃ h, St Φ.k t w h c) {q : Curve} (hq : q.start = pt 0) (hs : q.trace ⊆ closure half) :
    whole φ c q = (c.past.map φ).join (q.map (psi φ c)) ∧ (c.past.map φ).finish = (q.map (psi φ c)).start := by
  obtain ⟨h, S⟩ := S
  have K : IsCompact (closure half) := isClosed_closure.isCompact
  have hT := S.trav
  have m := map_facts hs hT.emb.cont
  have sub : (q.map c.chart).trace ⊆ closure half := by rw [m.2.2]; rintro _ ⟨p, hp, rfl⟩; exact hT.emb.maps (hs hp)
  have e : (q.map c.chart).map φ = q.map (psi φ c) := N17_2Chart.map_map K K hs hT.emb.cont hT.emb.maps H.cont
  have hl : c.past.finish = (q.map c.chart).start := by rw [m.1, hq, hT.tip]
  refine ⟨?_, ?_⟩
  · unfold whole
    rw [N8_2Fin.map_join' hl hT.walk.sub sub H.cont, e]
  · rw [← e, (map_facts hT.walk.sub H.cont).2.1, (map_facts sub H.cont).1, hl]

/-- **The cut at the gate is within the stroke.** -/
theorem whole_cut (H : Hyp Φ t w φ) (S : ∃ h, St Φ.k t w h c) {q : Curve} (hq : q.start = pt 0) (hs : q.trace ⊆ closure half)
    (hm : Disjoint (c.past.map φ).trace (gt Φ)) (hh : whole φ c q ∈ Hit Φ) :
    ((q.map (psi φ c)).through (gt Φ)).finish ∈ gt Φ ∧
    (whole φ c q).through (gt Φ) = (c.past.map φ).join ((q.map (psi φ c)).through (gt Φ)) ∧
    (whole φ c q).after ((whole φ c q).through (gt Φ)) = (q.map (psi φ c)).after ((q.map (psi φ c)).through (gt Φ)) := by
  obtain ⟨e, hl⟩ := whole_eq H S hq hs
  have hh : ((whole φ c q).through (gt Φ)).finish ∈ gt Φ := hh
  have h1 : ((q.map (psi φ c)).through (gt Φ)).finish ∈ gt Φ := by
    rw [hit_iff H.closed, e, trace_join hl, disjoint_union_left, not_and_or] at hh
    exact (hit_iff H.closed).2 (hh.resolve_left (not_not.2 hm))
  rw [e]
  exact ⟨h1, join_cut H.closed hl hm h1⟩

/-- The first hit is the only one. -/
theorem first_only {b : Curve} {Z : Set Sph} (hZ : IsClosed Z) : (b.through Z).trace ∩ Z ⊆ {(b.through Z).finish} := by
  obtain ⟨x, hx, h1, -, h3, -⟩ := N14_1FinTrc.through_seg b hZ
  have cr := N11_3Fin.run_cont b
  have I0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  rw [h3, (N11_3Fin.seg_ends cr I0 hx).2]
  rintro p ⟨hp, hZp⟩
  rw [N11_3Fin.seg_trace cr I0 hx, uIcc_of_le hx.1] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  rcases hu.2.eq_or_lt with h | h
  · rw [h]; rfl
  · exact absurd hZp (h1 u ⟨hu.1, hu.2.trans hx.2⟩ h)

/-- **A stroke which comes to the gate gives `Under`.** -/
theorem under_of (H : Hyp Φ t w φ) (S : Stg Φ t w c a) (hm : Disjoint (c.past.map φ).trace (gt Φ)) (hh : whole φ c a.path ∈ Hit Φ) :
    ∃ b d, Under t w φ Φ ((whole φ c a.path).through (gt Φ)) c ((a.path.map (psi φ c)).through (gt Φ)) b d := by
  have hs := S.fit.walk.sub
  have cψ := psi_cont H S.st
  have K : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨h1, h2, -⟩ := whole_cut H S.st S.fit.walk.start hs hm hh
  set z := (a.path.map (psi φ c)).through (gt Φ) with hz
  have T := N11_3Fin.through_map (f := psi φ c) hs cψ H.closed
  set K' := closure half ∩ psi φ c ⁻¹' gt Φ with hK'
  set b := a.path.through K' with hb
  have hzb : z = b.map (psi φ c) := T.1
  have pre : b.Prefix a.path := N11_3Fin.through_pre _ _
  have bsub : b.trace ⊆ a.path.trace := N14_1FinTrcFwd.thr_sub _ _
  have bcl := bsub.trans hs
  have hbf : psi φ c b.finish ∈ gt Φ := by rw [← (map_facts bcl cψ).2.1, ← hzb]; exact h1
  have hbh : b.finish ∈ half := gate_in H S.st hm (bcl (finish_mem _)) (fun h => disjoint_left.1 S.fit.off (bsub (finish_mem _)) h) hbf
  obtain ⟨v, v0, vl, eb, ef⟩ := prefix_seg S.fit.gen pre (fun h => StrongMarkov.pt_zero_not_mem_half (h ▸ hbh)) fun h => fin_off H S hm (h ▸ hbf)
  obtain ⟨c', F', es, eη⟩ := word_stage S.fit (tidy c.w) vl
  have him : 0 < (c'.η v).im := by
    rw [ef] at hbh; obtain ⟨y, hy, e⟩ := hbh
    rw [eη, ← OnePoint.coe_injective e]; exact hy
  obtain ⟨h₀, St₀⟩ := S.st
  have good := N11_4ProtectedStroke.good_zoom (tidy_good H S.st S.ready) Φ.J₁.e (ht Φ)
  obtain ⟨x, hx, -, -, h3, -⟩ := N14_1FinTrc.through_seg a.path (Z := K') (cψ.preimage_isClosed_of_isClosed isClosed_closure H.closed)
  have cr := N11_3Fin.run_cont a.path
  have I0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  -- the cut path does not reach the end of the stroke
  have hlt : a.path.finish ∉ b.trace := by
    intro h
    rw [hb, h3, N11_3Fin.seg_trace cr I0 hx, uIcc_of_le hx.1] at h
    obtain ⟨u, hu, e⟩ := h
    have : u = 1 := S.fit.simple ⟨hu.1, hu.2.trans hx.2⟩ ⟨zero_le_one, le_rfl⟩ e
    have hx1 : x = 1 := le_antisymm hx.2 (this ▸ hu.2)
    refine fin_off H S hm ?_
    have : b.finish = a.path.finish := by rw [hb, h3, (N11_3Fin.seg_ends cr I0 hx).2, hx1]; rfl
    exact this ▸ hbf
  have hsim : b.Simple := by
    have x0 : 0 < x := lt_of_le_of_ne hx.1 fun h => by
      have : b.finish = pt 0 := by rw [hb, h3, (N11_3Fin.seg_ends cr I0 hx).2, ← h]; exact S.fit.walk.start
      exact StrongMarkov.pt_zero_not_mem_half (this ▸ hbh)
    rw [hb, h3]
    exact N11_4Sdj.simple_part S.fit.simple cr I0 hx x0
  have B : Back (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)) (zoomEnd Φ.J₁.e (ht Φ) z) b := by
    have e := es.trans eb.symm
    have B := back_of_stage good F'.good (N11_3Fin.wordM_of_fine F') v0 (e ▸ hsim) (e ▸ bcl) (ready_in F' (tidy_ordered St₀.ord) v0 him)
    rw [e] at B
    have e2 : b.map (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)).f = zoomEnd Φ.J₁.e (ht Φ) z := by
      rw [hzb]
      exact (N17_2Chart.map_map K isCompact_univ bcl cψ (mapsTo_univ _ _) (N11_4ProtectedStroke.cont_zoom _ _).continuousOn).symm
    rwa [e2] at B
  have zz := map_cut (c := a.path.map (psi φ c)) (N11_4ProtectedStroke.cont_zoom Φ.J₁.e (ht Φ)) (N11_3Fin.v_closed H.box)
  have zz1 : zoomEnd Φ.J₁.e (ht Φ) z = (zoomEnd Φ.J₁.e (ht Φ) (a.path.map (psi φ c))).through Φ.F₁.F.box.v := zz.1.symm
  have cz : (zoomEnd Φ.J₁.e (ht Φ) z).finish ∈ Φ.F₁.F.box.v := by
    rw [N11_4ProtectedStroke.zoom_apply, N62_6Fin.finish_map' (N11_4ProtectedStroke.cont_zoom _ _).continuousOn]; exact h1
  refine ⟨b, _, S.runs, B, disjoint_left.2 fun q hq hd => ?_, S.fit.off.mono_left bsub, S.ready, gate_of_back good B cz ?_, h2, rfl⟩
  · have := S.dead ⟨bsub hq, hd⟩
    rw [mem_singleton_iff] at this
    exact hlt (this ▸ hq)
  · rw [zz1]; exact first_only (N11_3Fin.v_closed H.box)

end IGBlueprint.Lib.N11_4Sgl

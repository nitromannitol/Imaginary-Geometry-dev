import IGBlueprint.Lib.N11_4ShbTip
import IGBlueprint.Lib.N11_4ShlCov
import IGBlueprint.Lib.N11_4ShlStg
import IGBlueprint.Lib.N11_4ShjCrv
import IGBlueprint.Lib.N11_4ShfPas
import IGBlueprint.Lib.N11_4ShdRun

/-! # Node 11.4, the middle of a walk, `FineStep`: the next stage of a pass

`Nxt`: the walk `C` goes on after the path `P` with the picture of the path of a fine stage of the domain `d`, which ends at a dead point of the flank or with the
walk. `nxt_launch`, `nxt_under`: so it is after a cursor with a ready word, and after a stroke under way. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd Under runs_st dead)
open IGBlueprint.Lib.N7_3Fin (map_facts trace_join start_mem finish_mem Fit realPt_mem)
open IGBlueprint.Lib.N11_4Sgl (Nice pc sg)
open IGBlueprint.Lib.StrongMarkov (segWord segChart)

variable {k : ℝ} {t : Side} {w : Wall} {φ : SphereMap} {h : HField} {C P : Curve}

theorem cl_cpt : IsCompact (closure half) := isClosed_closure.isCompact

/-- The walk `C` goes on after `P` with a stage of the domain `d`. -/
structure Nxt (t : Side) (w : Wall) (φ : SphereMap) (C P : Curve) (d : ChordData) (e : Stage) : Prop where
  fine : N11_1FinDefs.Fine d.w e
  cont : ContinuousOn d.f (closure half)
  tip : d.f (pt 0) = P.finish
  inf : d.f pole = φ pole
  pic : (e.path.map d.f).Simple
  pre : (P.join (e.path.map d.f)).Prefix C
  fin : C = P.join (e.path.map d.f) ∨ ∃ r : ℝ, 0 < r ∧ (e.path.map d.f).finish = fp t φ r ∧ w.val r ≤ 0
  first : ∀ r : ℝ, 0 < r → w.val r ≤ 0 → fp t φ r ∈ (e.path.map d.f).trace → fp t φ r ∉ P.trace → fp t φ r = (e.path.map d.f).finish
  rim : ∀ q ∈ e.path.trace, q ∉ half → q ≠ pole → d.f q ∈ P.trace ∨ ∃ r : ℝ, 0 < r ∧ d.f q = fp t φ r

/-- The stage of the pass which begins at a cursor of `Runs`. -/
theorem stage_at (hk : ordinary k) (hw : w.valid) (hφ : Cht φ) (hN : Nice k t w h) {c : Cursor} (H : N11_4Sdg.Runs k t w c) (hr : c.w.ready)
    (hp : (strokePath φ c).Prefix ((upPass k t w h).arc.map φ)) :
    ∃ a : Stage, Fit t c.w a ∧ 0 < a.life ∧ ((strokePath φ c).join (a.path.map (φ ∘ c.chart))).Prefix ((upPass k t w h).arc.map φ) ∧
      ((a.path.finish = pole ∧ (upPass k t w h).arc.map φ = (strokePath φ c).join (a.path.map (φ ∘ c.chart))) ∨ a.path.finish ∈ dead t c.w) ∧
      a.path.trace ∩ dead t c.w ⊆ {a.path.finish} := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  obtain ⟨m, hd, hr', e⟩ := N11_4Shl.exists_launch hk hw hφ hN H hr hp
  obtain ⟨e1, e2⟩ := launch_det (φ := φ) hk hw hφ H hr (hN.runs hk hw m hd) hr' e.symm
  have hF : Fit t (pc k t w h m).w (sg k t w h m) := hN.fit m hd hr'
  have S := hN.st hk hw hd
  have ea : strokePath φ c = (pc k t w h m).past.map φ := e.symm
  have key : (pc k t w h (m + 1)).past.map φ = (strokePath φ c).join ((sg k t w h m).path.map (φ ∘ c.chart)) := by
    have f1 := map_facts hF.walk.sub S.trav.emb.cont
    have hs : ((sg k t w h m).path.map (pc k t w h m).chart).trace ⊆ closure half := by
      rw [f1.2.2]; rintro _ ⟨p, hp, rfl⟩; exact S.trav.emb.maps (hF.walk.sub hp)
    rw [N11_4Sgl.past_next hd hr', N8_2Fin.map_join' (N11_4Sgd.link S.trav hF.walk) S.trav.walk.sub hs cφ,
      N17_2Chart.map_map cl_cpt cl_cpt hF.walk.sub S.trav.emb.cont S.trav.emb.maps cφ, ea]
    congr 1
    exact N17_2Chart.map_congr hF.walk.sub fun q hq => congrArg φ (e1 hq).symm
  have hsub := N11_4Sgl.arc_sub hN hk hw
  have hreg := hN.reg m hd hr'
  refine ⟨sg k t w h m, e2 ▸ hF, hreg.2.2.2.1, ?_, ?_, e2 ▸ hN.dead m hd hr'⟩
  · rw [← key]; exact N11_1Rep.prefix_map (N11_4Sgl.past_arc hN hk hw _) (cφ.mono hsub)
  · rcases eq_or_ne (sg k t w h m).life ⊤ with hl | hl
    · exact Or.inl ⟨(N11_4Sgl.end_pole hN hk hw hd hr').1 hl, by rw [← key, N11_4Sgl.arc_top hN hk hw hd hr' hl]⟩
    · exact Or.inr (e2 ▸ N11_4Sgl.dead_end hk S hF (lt_top_iff_ne_top.2 hl))

/-- A real point of a chart of the pass. -/
theorem real_fp {f : SphereMap} (T : N7_3Fin.Trav t f P) {y : ℝ} (hy : y ∈ t.ray) : ∃ r : ℝ, 0 < r ∧ f (realPt y) = realPt (t.sign * r) := by
  obtain ⟨z, hz, e⟩ := N11_4.trav_ray T hy
  exact ⟨t.sign * z, hz, by rw [N8_4Fin.ss]; exact e.symm⟩

/-- A point of the flank at which the wall is not positive is a dead point of the word. -/
theorem dead_at {c : Cursor} {a : Stage} (hk : ordinary k) (S : N7_3Fin.St k t w h c) (hF : Fit t c.w a) (hφ : Cht φ) {r : ℝ} {q : Sph} (hr : w.val r ≤ 0)
    (hq : q ∈ a.path.trace) (h0 : q ≠ pt 0) (e : (φ ∘ c.chart) q = fp t φ r) : q ∈ dead t c.w := by
  have hc := hF.walk.sub hq
  have e : c.chart q = realPt (t.sign * r) := hφ.inj (S.trav.emb.maps hc) (realPt_mem _) e
  rcases N7_3.closure_half_cases t hc with h3 | h3 | h3 | h3 | h3
  · rw [h3, S.trav.emb.inf] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
  · exact absurd h3 h0
  · exact absurd (e ▸ S.trav.emb.up (h3.elim fun z hz => ⟨z, hz.1, hz.2.symm⟩)) (N7_3Fin.realPt_not_half _)
  · obtain ⟨y, hy, rfl⟩ := h3
    obtain ⟨G, hG⟩ := N11_4Shd.line_eval hk S
    have y0 : 0 < t.sign * y := hy
    have ey : y = t.sign * (t.sign * y) := (N8_4Fin.ss t y).symm
    rw [ey, hG.eq _ y0.le] at e
    refine ⟨t.sign * y, y0, ?_, by rw [← ey]⟩
    rw [hG.val _ y0.le, N11_4Shd.line_inj t e]; linarith
  · exact absurd h3 fun h4 => disjoint_left.1 hF.off hq h4

/-- **After a cursor with a ready word.** -/
theorem nxt_launch (hk : ordinary k) (hw : w.valid) (hφ : Cht φ) (hN : Nice k t w h) {c : Cursor} (H : N11_4Sdg.Runs k t w c) (hr : c.w.ready)
    (hp : (strokePath φ c).Prefix ((upPass k t w h).arc.map φ)) : ∃ e, Nxt t w φ ((upPass k t w h).arc.map φ) (strokePath φ c) (tidyData φ c) e := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  obtain ⟨h', S⟩ := runs_st hk hw H
  have T := S.trav
  obtain ⟨a, hF, h0, h1, h2, hD⟩ := stage_at hk hw hφ hN H hr hp
  obtain ⟨e, he, -, e1, e2⟩ := N11_4Shl.any_word hF h0 (tidy_ordered S.ord)
  have ep : e.path = a.path := (N11_4Shl.path_congr e1 e2 0).1
  have ct : ContinuousOn (φ ∘ c.chart) (closure half) := cφ.comp T.emb.cont T.emb.maps
  have ij : InjOn (φ ∘ c.chart) (closure half) := hφ.inj.comp T.emb.inj T.emb.maps
  have tip : (φ ∘ c.chart) (pt 0) = (strokePath φ c).finish := ((map_facts T.walk.sub cφ).2.1.trans (congrArg φ T.tip)).symm
  refine ⟨e, he, ct, tip, congrArg φ T.emb.inf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ep]; exact N11_4Shl.simple_pic hF.simple hF.walk.sub ct ij
  · rw [ep]; exact h1
  · rw [ep]
    rcases h2 with ⟨-, h4⟩ | h4
    · exact Or.inl h4
    · obtain ⟨r, r0, h5, h6⟩ := N11_4Sgl.dead_val hk S h4
      exact Or.inr ⟨r, r0, (map_facts hF.walk.sub ct).2.1.trans (congrArg φ h5), h6⟩
  · rw [ep]
    have fa := map_facts hF.walk.sub ct
    intro r _ h5 h6 h7
    rw [show (tidyData φ c).f = φ ∘ c.chart from rfl] at h6 ⊢
    rw [fa.2.2] at h6
    obtain ⟨p, hp', e3⟩ := h6
    have h8 := hD ⟨hp', dead_at hk S hF hφ h5 hp' (fun h9 => h7 (by rw [← e3, h9, tip]; exact finish_mem _)) e3⟩
    rw [← e3, fa.2.1, show p = a.path.finish from h8]
  · rw [ep]
    intro q hq hh hq'
    rcases N7_3.closure_half_cases t (hF.walk.sub hq) with h3 | h3 | h3 | h3 | h3
    · exact absurd h3 hq'
    · left; rw [h3]
      show (φ ∘ c.chart) (pt 0) ∈ _
      rw [tip]; exact finish_mem _
    · exact absurd (h3.elim fun z hz => ⟨z, hz.1, hz.2.symm⟩) hh
    · obtain ⟨y, hy, rfl⟩ := h3
      obtain ⟨r, r0, h4⟩ := real_fp T hy
      exact Or.inr ⟨r, r0, congrArg φ h4⟩
    · exact absurd h3 fun h4 => disjoint_left.1 hF.off hq h4

/-- **After a stroke under way.** -/
theorem nxt_under {A : Scheme} {Ψ : Strand A} (hk : ordinary Ψ.k) (hw : w.valid) (hφ : Cht φ) (hN : Nice Ψ.k t w h) {c : Cursor} {y b : Curve} {d : ChordData}
    (U : Under t w φ Ψ P c y b d) (hp : P.Prefix ((upPass Ψ.k t w h).arc.map φ)) : ∃ e, Nxt t w φ ((upPass Ψ.k t w h).arc.map φ) P d e := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  obtain ⟨h', S⟩ := runs_st hk hw U.runs
  have T := S.trav
  have ct : ContinuousOn (φ ∘ c.chart) (closure half) := cφ.comp T.emb.cont T.emb.maps
  have ij : InjOn (φ ∘ c.chart) (closure half) := hφ.inj.comp T.emb.inj T.emb.maps
  -- the domain and the piece `y`, read in the chart of the cursor
  have dd : ∀ q : Sph, dilation (Real.exp (-(Ψ.J₁.e.sign * -(ht Ψ)))) (dilation (Real.exp (-(Ψ.J₁.e.sign * ht Ψ))) q) = q := fun q => by
    rw [N11_4.dil_dil, ← Real.exp_add, show -(Ψ.J₁.e.sign * -(ht Ψ)) + -(Ψ.J₁.e.sign * ht Ψ) = 0 by ring, Real.exp_zero, N11_4.dil_one]
  have ew : d.w = segWord (tidy c.w) b := congrArg ChordData.w U.stroke.dom
  have ef : d.f = (φ ∘ c.chart) ∘ segChart b := funext fun q => by
    have h1 : d.f q = _ := congrFun (congrArg ChordData.f U.stroke.dom) q
    rw [h1]; exact dd _
  have hbs : b.trace ⊆ closure half := U.back.sub
  have ey : b.map (φ ∘ c.chart) = y := by
    have h1 := U.back.img
    rw [N14_4.mapOnTrace_apply hbs] at h1
    have h2 : b.map (dilation (Real.exp (-(Ψ.J₁.e.sign * ht Ψ))) ∘ (φ ∘ c.chart)) = zoomEnd Ψ.J₁.e (ht Ψ) y := h1
    rw [← N17_2Chart.map_map cl_cpt isCompact_univ hbs ct (mapsTo_univ _ _) (N11_4ProtectedStroke.cont_zoom _ _).continuousOn] at h2
    have h3 : zoomEnd Ψ.J₁.e (ht Ψ) (b.map (φ ∘ c.chart)) = zoomEnd Ψ.J₁.e (ht Ψ) y := h2
    have h4 := congrArg (zoomEnd Ψ.J₁.e (-(ht Ψ))) h3
    rwa [N11_4ProtectedStroke.zoom_cancel_neg, N11_4ProtectedStroke.zoom_cancel_neg] at h4
  have ho := tidy_ordered S.ord
  have B : N11_4Shf.Beg (tidy c.w) b := by
    obtain ⟨a, T, h1, -, h2, -, h3⟩ := U.back.stage
    exact ⟨ho, U.back.simple, a, T, h1, h2, h3⟩
  obtain ⟨W, hW, hK⟩ := B.chart
  have hWh : W ⊆ half := by obtain ⟨q, -, rfl⟩ := hW; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hgm : MapsTo (segChart b) (closure half) (closure half) :=
    (show MapsTo (segChart b) half half from fun q hq => hWh (hK.1.1.2.2.1.mapsTo hq)).closure_of_continuousOn hK.1.2
  have b0 : b.start = pt 0 := B.nice.start
  have tip : (strokePath φ c).finish = (φ ∘ c.chart) (pt 0) := (map_facts T.walk.sub cφ).2.1.trans (congrArg φ T.tip)
  have fb := map_facts hbs ct
  have l1 : (strokePath φ c).finish = (b.map (φ ∘ c.chart)).start := by rw [fb.1, b0, tip]
  have eP : P = (strokePath φ c).join (b.map (φ ∘ c.chart)) := by rw [ey]; exact U.stroke.path
  have hp' := hp
  rw [eP] at hp'
  obtain ⟨a, hF, h0, h1, h2, hD⟩ := stage_at hk hw hφ hN U.runs U.stroke.ready (StrongMarkov.prefix_trans (N10_9Fin.prefix_join l1) hp')
  have has := hF.walk.sub
  have fa := map_facts has ct
  have l2 : (strokePath φ c).finish = (a.path.map (φ ∘ c.chart)).start := by rw [fa.1, hF.walk.start, tip]
  -- `b` is a beginning of the stage
  have nf : a.path.finish ∉ b.trace := by
    rcases h2 with ⟨h3, -⟩ | h3
    · rw [h3]; exact B.nice.fin
    · exact fun h4 => disjoint_left.1 U.live h4 h3
  have hba : b.Prefix a.path := by
    rcases pre_total hp' h1 with h3 | h3
    · exact N11_4Shl.prefix_unmap ct ij hbs has (cancel l1 l2 h3)
    · exact absurd (pre_sub (N11_4Shl.prefix_unmap ct ij has hbs (cancel l2 l1 h3)) (finish_mem _)) nf
  have bn : b.finish ≠ a.path.finish := fun h3 => nf (h3 ▸ finish_mem b)
  obtain ⟨τ, τ0, τ1, eb, -⟩ := N11_4Sgl.prefix_seg hF.gen hba (b0 ▸ start_ne B.simple) bn
  obtain ⟨e, he, hY⟩ := N11_4Shl.rest_path hF ho τ0 τ1
  rw [← eb] at he hY
  have es : e.path.trace ⊆ closure half := N4_1.trace_path_subset he.traced.generated
  obtain ⟨j1, j2⟩ := N64_2Fin.join_after hba
  rw [hY] at j1 j2
  set Y := e.path.map (segChart b) with hYd
  have fY := map_facts es hK.1.2
  have Ys : Y.trace ⊆ closure half := by rw [fY.2.2]; rintro _ ⟨q, hq, rfl⟩; exact hgm (es hq)
  have Yt : Y.trace ⊆ a.path.trace := by rw [← j1, trace_join j2]; exact subset_union_right
  have Yf : Y.finish = a.path.finish := by rw [← j1, join_finish j2]
  have Yn : Y.Simple := by
    obtain ⟨r, hr, e1, e2⟩ := N60_4Fin.join_split j2
    rw [j1] at e1 e2
    rw [← e2]
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun e3 => bn (by rw [← e1, e3, N1_1.part_zero_one])
    exact N4_5B.simple_part hF.simple hr.1 hr1 le_rfl
  have eX : e.path.map d.f = Y.map (φ ∘ c.chart) := by
    rw [ef, hYd, N17_2Chart.map_map cl_cpt cl_cpt es hK.1.2 hgm ct]
  have tr : ∀ q ∈ b.trace, (φ ∘ c.chart) q ∈ P.trace := fun q hq => by
    rw [eP, trace_join l1, fb.2.2]; exact Or.inr (mem_image_of_mem _ hq)
  have eC : P.join (e.path.map d.f) = (strokePath φ c).join (a.path.map (φ ∘ c.chart)) := by
    have fY' := map_facts Ys ct
    rw [eX, eP, ← j1, N8_2Fin.map_join' j2 hbs Ys ct]
    exact N8_2Fin.join_assoc' l1 (by rw [fb.2.1, fY'.1, j2])
  refine ⟨e, ew ▸ he, ef ▸ ct.comp hK.1.2 hgm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ef, eP, join_finish l1, fb.2.1]
    exact congrArg (φ ∘ c.chart) hK.2.1
  · rw [ef]
    show φ (c.chart (segChart b pole)) = _
    rw [hK.2.2, T.emb.inf]
  · rw [eX]; exact N11_4Shl.simple_pic Yn Ys ct ij
  · rw [eC]; exact h1
  · rcases h2 with ⟨-, h4⟩ | h4
    · exact Or.inl (h4.trans eC.symm)
    · obtain ⟨r, r0, h5, h6⟩ := N11_4Sgl.dead_val hk S h4
      exact Or.inr ⟨r, r0, by rw [eX, (map_facts Ys ct).2.1, Yf]; exact congrArg φ h5, h6⟩
  · intro r _ h5 h6 h7
    rw [eX] at h6 ⊢
    have fY' := map_facts Ys ct
    rw [fY'.2.2] at h6
    obtain ⟨p, hp', e3⟩ := h6
    have h8 := hD ⟨Yt hp', dead_at hk S hF hφ h5 (Yt hp') (fun h9 => h7 (by
      rw [← e3, h9, ← tip, eP, trace_join l1]; exact Or.inl (finish_mem _))) e3⟩
    rw [← e3, fY'.2.1, Yf, show p = a.path.finish from h8]
  · intro q hq hh hq'
    have hY' : segChart b q ∈ a.path.trace := Yt (by rw [fY.2.2]; exact mem_image_of_mem _ hq)
    by_cases hb : segChart b q ∈ b.trace
    · left; rw [ef]; exact tr _ hb
    right
    obtain ⟨u, rfl⟩ : ∃ u : ℝ, q = realPt u := by
      rcases N11_1FinSta.closed_cases (es hq) with h3 | h3 | h3
      · exact absurd h3 hh
      · exact absurd h3 hq'
      · exact h3
    have hu : u ≠ 0 := fun h3 => hb (by
      rw [h3, N7_3Fin.realPt_zero, hK.2.1]; exact finish_mem b)
    obtain ⟨s, hs⟩ : ∃ s : Side, u ∈ s.ray := by
      rcases lt_or_gt_of_ne hu with h3 | h3
      · exact ⟨.left, by show 0 < (-1 : ℝ) * u; linarith⟩
      · exact ⟨.right, by show 0 < (1 : ℝ) * u; linarith⟩
    obtain ⟨v, hv, h3, -⟩ := B.free hs hb
    have hst : s = t := by
      by_contra hne
      have h4 : s = t.opp := by cases s <;> cases t <;> first | rfl | exact absurd rfl hne
      subst h4
      exact disjoint_left.1 hF.off hY' (h3 ▸ ⟨v, hv, rfl⟩)
    subst hst
    obtain ⟨r, r0, h4⟩ := real_fp T hv
    exact ⟨r, r0, by rw [ef]; show φ (c.chart (segChart b (realPt u))) = _; rw [h3, h4]; rfl⟩

end IGBlueprint.Lib.N11_4Shb

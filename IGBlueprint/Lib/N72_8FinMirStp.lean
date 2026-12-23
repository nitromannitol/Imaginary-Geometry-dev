import IGBlueprint.Lib.N72_8FinMirStg

/-!
# Node 72.8, `MirStep`: one step of the mirrored program

`Tw.step`: a step keeps the relation `Tw`, when the mirrored strand is the strand of the mirrored field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Mi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (reflStage reflStage_reflStage)
open IGBlueprint.Lib.N8_4Fin (mir)
open IGBlueprint.Lib.N43_3Fin (flip)
open IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {b b' : Steps} {u u' : BoundaryPlan} {c c' : Outward}

/-- The mirrored field gives the mirrored strands at the state `c`. -/
def Sy (k : ℝ) (u : BoundaryPlan) (c : Outward) : Prop := ∀ i, u[c.index]? = some i → c.state.runs k i.θ →
  sampleStage (k, (c.state.turn k i.θ).swap, flip (shift c.state.h (i.θ * chi k))) = reflStage (c.state.strand k i.θ)

theorem glue {f f' : SphereMap} {q d : Curve} (hg : Geo f q) (hf : EqOn f' (mirror ∘ f ∘ mirror) (closure half)) (h0 : d.start = pt 0) (hd : d.trace ⊆ closure half) :
    (mir q).join ((mir d).map f') = mir (q.join (d.map f)) := by
  have h2 : q.finish = (d.map f).start := by rw [(N7_3Fin.map_facts hd hg.cont).1, h0, hg.tip]
  rw [N9_4Fin.mir_join h2, N17_2Chart.map_congr (N9_4Fin.mir_sub hd) hf, N9_4Fin.mir_map hd hg.cont]

theorem comp_mir {f f' ζ ζ' : SphereMap} (hf : EqOn f' (mirror ∘ f ∘ mirror) (closure half)) (hz : EqOn ζ' (mirror ∘ ζ ∘ mirror) (closure half))
    (hm : MapsTo ζ (closure half) (closure half)) : EqOn (f' ∘ ζ') (mirror ∘ (f ∘ ζ) ∘ mirror) (closure half) := fun z hz' => by
  have h1 : mirror (ζ (mirror z)) ∈ closure half := N3_2.mapsTo_mirror (hm (N3_2.mapsTo_mirror hz'))
  show f' (ζ' z) = _
  rw [hz hz']
  refine (hf h1).trans ?_
  show mirror (f (mirror (mirror (ζ (mirror z))))) = _
  rw [N1_1.mirror_mirror]; rfl

theorem Tw.strand (h : Tw c c') (hd : c.state.done = false) {i : BoundaryTurn} (hS : sampleStage (k, (c.state.turn k i.θ).swap, flip (shift c.state.h (i.θ * chi k))) = reflStage (c.state.strand k i.θ)) :
    c'.state.strand k (mT i).θ = reflStage (c.state.strand k i.θ) := by
  show sampleStage (k, c'.state.turn k (-i.θ), shift c'.state.h (-i.θ * chi k)) = _
  rw [h.turn hd, (h.live hd).2.2, neg_mul, ← N63_6Fin.flip_shift]
  exact hS

/-- **An active step.** -/
theorem Tw.flow (hk : flowing k) (h : Tw c c') (hd : c.state.done = false) {i : BoundaryTurn} (hf : Fit k b u c.state.chart c.state.past c.state.w c.state.last)
    (g : StrandOK k (c.state.turn k i.θ) (c.state.strand k i.θ)) (g' : StrandOK k (c'.state.turn k (mT i).θ) (c'.state.strand k (mT i).θ))
    (hS : c'.state.strand k (mT i).θ = reflStage (c.state.strand k i.θ)) : Tw (c.flow k i) (c'.flow k (mT i)) := by
  have ho : (c.state.turn k i.θ).ordered := turnW_ordered hf.ord _
  have ho' : (c'.state.turn k (mT i).θ).ordered := by
    show (c'.state.turn k (-i.θ)).ordered
    rw [h.turn hd]; exact N15_3.ordered_swap ho
  have ht : (mT i).test c'.log (c'.state.strand k (mT i).θ) = i.test c.log (c.state.strand k i.θ) := by
    rw [hS]
    show i.test (c'.log.map mE) (reflStage (reflStage _)) = _
    rw [h.log, map_mE, reflStage_reflStage]
  have hl : (c'.state.strand k (mT i).θ).life = (c.state.strand k i.θ).life := by rw [hS]; rfl
  have htm : ftime c' k (mT i) = ftime c k i := by unfold ftime; rw [ht, hl]
  have g2 := g'.reg
  rw [hS] at g2
  rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with h1 | h1
  · rw [flow_fin h1, flow_fin (by rw [htm]; exact h1), htm, ht, hl, hS]
    have hle : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by
      rw [ENNReal.coe_toNNReal h1.ne]; exact min_le_right _ _
    have hp := (g.reg.pieceAll hk ho g.pos hle).geo
    refine ⟨?_, rfl, rfl, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
    · simp only
      rw [h.past, segment_refl g.reg]
      exact glue hf.geo (h.live hd).1 hp.start hp.sub
    · simp only [h.idx]
    · simp only [h.log, List.map_append, List.map_cons, List.map_nil]
      rw [cut_refl]; rfl
    · show EqOn (c'.state.chart ∘ _) (mirror ∘ (c.state.chart ∘ _) ∘ mirror) (closure half)
      refine comp_mir (h.live hd).1 (zip_refl hk ho ho' g.reg g2 g.pos hle) ?_
      exact (show MapsTo _ half half from fun z hz => (hp.up hz).1).closure_of_continuousOn hp.cont
    · show (reflStage _).reword (c'.state.turn k (-i.θ)) _ = _
      rw [h.turn hd]; exact reword_refl _ _ _
    · simp only
      rw [(h.live hd).2.2]; exact active_refl g.reg g2 hle _
  · rw [flow_top h1, flow_top (by rw [htm]; exact h1), htm, ht, hl, hS]
    have hlt : (c.state.strand k i.θ).life = ⊤ := top_le_iff.1 (h1 ▸ min_le_right _ _)
    obtain ⟨p1, -, p3, -⟩ := g.reg.path_facts g.pos hlt
    refine ⟨?_, rfl, rfl, ?_, ?_, fun h => Bool.noConfusion h⟩
    · simp only
      rw [h.past, pathM_refl (PathMeasurable.good_of_generated g.reg.gen)]
      exact glue hf.geo (h.live hd).1 p1 p3
    · simp only [h.idx]
    · simp only [h.log, List.map_append, List.map_cons, List.map_nil]
      rw [cut_refl]; rfl

theorem trans_mir (x : ℝ) (z : Sph) : translate ((-x : ℝ) : ℂ) z = mirror (translate (x : ℂ) (mirror z)) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + ((-x : ℝ) : ℂ)) = mirror (translate _ (mirror (pt z)))
    rw [N1_1.mirror_pt]
    show _ = mirror (pt (-star z + x))
    rw [N1_1.mirror_pt]
    congr 1
    rw [star_add, star_neg, star_star, show star (x : ℂ) = (starRingEnd ℂ) (x : ℂ) from rfl, Complex.conj_ofReal]; push_cast; ring

/-- **A step along the line.** -/
theorem Tw.goAlong (h : Tw c c') (hd : c.state.done = false) {i : BoundaryTurn} (hf : Fit k b u c.state.chart c.state.past c.state.w c.state.last) :
    Tw (c.goAlong k i) (c'.goAlong k (mT i)) := by
  have ho : (c.state.turn k i.θ).ordered := turnW_ordered hf.ord _
  have ht := h.time (k := k) hd i
  rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with h1 | h1
  · rw [walk_fin h1, walk_fin (by rw [ht]; exact h1), ht, h.walk hd, h.len hd, h.side hd, h.wend hd]
    have hl : (linePiece 0 (N42_1Fin.wend c k i)).start = pt 0 ∧ (linePiece 0 (N42_1Fin.wend c k i)).trace ⊆ closure half := by
      rw [N7_3Fin.linePiece_eq]
      refine ⟨?_, ?_⟩
      · rw [N4_3Rep.start_ofRaw]
        show realPt (0 * N42_1Fin.wend c k i) = pt 0
        rw [zero_mul, N7_3Fin.realPt_zero]
      · rw [N19_2.trace_ofRaw]
        rintro _ ⟨t, rfl⟩
        exact N7_3Fin.realPt_mem _
    refine ⟨?_, rfl, rfl, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
    · simp only
      rw [h.past, ← N9_4Fin.mir_line]
      exact glue hf.geo (h.live hd).1 hl.1 hl.2
    · simp only [h.idx]
    · simp only [h.log, List.map_append, List.map_cons, List.map_nil]
      rfl
    · show EqOn (c'.state.chart ∘ translate _) (mirror ∘ (c.state.chart ∘ translate _) ∘ mirror) (closure half)
      refine comp_mir (h.live hd).1 (fun z _ => trans_mir _ z) fun z hz => ?_
      rw [N7_3Fin.translate_eq]
      exact (N7_3Fin.Emb.aff one_pos _).maps hz
    · show (c'.state.turn k (-i.θ)).atNewRoot k _ = _
      rw [h.turn hd]; exact N9_4Fin.atNewRoot_swap ho _
    · simp only
      rw [(h.live hd).2.2]
      have := N62_6Fin.flip_move (N42_1Fin.wend c k i) 0 c.state.h
      rwa [neg_zero] at this
  · rw [walk_top h1, walk_top (by rw [ht]; exact h1), ht, h.walk hd, h.len hd, h.side hd]
    refine ⟨?_, rfl, rfl, ?_, ?_, fun h => Bool.noConfusion h⟩
    · simp only
      rw [h.past, ← N9_4Fin.mir_ray]
      refine glue hf.geo (h.live hd).1 (N14_1.alongRay_start _) ?_
      rw [N7_3Fin.alongRay_trace]
      rintro _ (rfl | ⟨x, -, rfl⟩)
      · exact N1_1.pole_mem_closure_half
      · exact N7_3Fin.realPt_mem _
    · simp only [h.idx]
    · simp only [h.log, List.map_append, List.map_cons, List.map_nil]
      rfl

/-- **One step.** -/
theorem Tw.step (hk : flowing k) (h : Tw c c') (hs : St k b u c) (g : N42_1Fin.Launch k u c) (g' : N42_1Fin.Launch k (mP u) c') (hS : Sy k u c) : Tw (c.step k u) (c'.step k (mP u)) := by
  by_cases he : c.ended u
  · rwa [step_ended he, step_ended ((h.ended u).2 he)]
  have he' : ¬ c'.ended (mP u) := fun h1 => he ((h.ended u).1 h1)
  obtain ⟨hd, i, -, hidx⟩ := exists_turn he
  have hidx' : (mP u)[c'.index]? = some (mT i) := by rw [h.idx, mP_get, hidx]; rfl
  have hf := (hs.live hd).1
  by_cases hr : c.state.runs k i.θ
  · have hr' : c'.state.runs k (mT i).θ := (h.runs i.θ).2 hr
    rw [step_flow he hidx hr, step_flow he' hidx' hr']
    exact h.flow hk hd hf (g i hidx hr).ok (g' _ hidx' hr').ok (h.strand hd (hS i hidx hr))
  · have hr' : ¬ c'.state.runs k (mT i).θ := fun h1 => hr ((h.runs i.θ).1 h1)
    rw [step_walk he hidx hr, step_walk he' hidx' hr']
    exact h.goAlong hd hf

end IGBlueprint.Lib.N72_8Fin.Mi

import IGBlueprint.Lib.N11_4Rdm2Sdl
import IGBlueprint.Lib.N11_4RdmDep

/-! # Node 11.4: the departures of a chord, read in another scale of the half plane

`back_of_dep`: after a departure `u` of the chord `d₀` the path has a path back in the chord `rsc s d₀`, in the sense of the core lemma (`N11_4RgdCor`).
`dep_of_back`: a path back in `rsc s d₀` gives a departure of `d₀`, and the slit chords are the same up to the scale. The word has all its marks at `0`, so it does not
change with the scale. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rgd IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.R11w.Rdm
open IGBlueprint.Lib.N13_1Fin (Stub)

variable {d₀ : ChordData} {J₀ : Junction} {D₀ s : ℝ} {u y : Curve} {d : ChordData}

theorem closed_half : IsCompact (closure half) := isClosed_closure.isCompact

theorem cont_dil (hs : 0 < s) : Continuous (dilation s) := N61_1.continuous_dilation hs.ne'

theorem dil_zero (s : ℝ) : dilation s (pt 0) = pt 0 := by
  show pt ((s : ℂ) * 0) = pt 0
  rw [mul_zero]

theorem dil_dil_inv (hs : 0 < s) (y : Curve) : (y.map (dilation s⁻¹)).map (dilation s) = y := by
  have := N61_1.map_map_dil (inv_pos.2 hs) y
  rwa [inv_inv] at this

theorem dil_sub (hs : 0 < s) (h : y.trace ⊆ closure half) : (y.map (dilation s)).trace ⊆ closure half := by
  rw [N62_6Fin.trace_map' (cont_dil hs).continuousOn]
  rintro _ ⟨q, hq, rfl⟩
  exact PocketExist.mapsTo_dil_closure hs (h hq)

theorem dil_injective (hs : 0 < s) : Function.Injective (dilation s) := fun x z h => by
  rw [← dil_inv hs x, h, dil_inv hs]

theorem stub_dil (hs : 0 < s) (h : Stub y) : Stub (y.map (dilation s)) := by
  have hi := inv_pos.2 hs
  refine stub_of_map (f := dilation s⁻¹) (cont_dil hi).continuousOn (dil_injective hi).injOn (dil_zero _)
    (dil_sub hs (N11_4Pok.stub_closure h)) (N61_1.map_map_dil hs y) h.simple h.start ?_
  rintro _ ⟨r, hr, rfl⟩
  rcases hr.1.eq_or_lt with h0 | h0
  · exact Or.inl (h0 ▸ h.start)
  · exact Or.inr (by rw [PocketExist.image_dil_half hi]; exact h.sub ⟨r, ⟨h0, hr.2⟩, rfl⟩)

/-- The path read in the scale `s`. -/
theorem map_scale (hs : 0 < s) {f : SphereMap} (hf : ContinuousOn f (closure half)) (hy : y.trace ⊆ closure half) :
    (y.map (dilation s⁻¹)).map (f ∘ dilation s) = y.map f := by
  have hi := inv_pos.2 hs
  rw [N17_2Chart.map_map closed_half closed_half hy (cont_dil hi).continuousOn (PocketExist.mapsTo_dil_closure hi)
    (hf.comp (cont_dil hs).continuousOn (PocketExist.mapsTo_dil_closure hs))]
  congr 1
  funext z
  exact congrArg f (PocketExist.dilation_inv hs z)

theorem wdil_inv (hs : 0 < s) (w : Word) : N61_1.wdil s (N61_1.wdil s⁻¹ w) = w := by
  cases w with | mk l r =>
    simp only [N61_1.wdil, List.map_map]
    congr 1
    · simp only [Function.comp_def, mul_inv_cancel_left₀ hs.ne', Prod.mk.eta]; exact List.map_id _
    · simp only [Function.comp_def, mul_inv_cancel_left₀ hs.ne', Prod.mk.eta]; exact List.map_id _

theorem good_of_rsc (hs : 0 < s) (h : (rsc s d).good) : d.good := by
  have := rsc_good (inv_pos.2 hs) h
  have e : rsc s⁻¹ (rsc s d) = d := by
    show (⟨N61_1.wdil s⁻¹⁻¹ (N61_1.wdil s⁻¹ d.w), (rsc s⁻¹ (rsc s d)).f⟩ : ChordData) = d
    rw [rsc_rsc hs, inv_inv, wdil_inv hs]
  rwa [e] at this

/-- **A departure gives a path back in the scale `s`.** -/
theorem back_of_dep (hs : 0 < s) (hg : d₀.good) (hinj : InjOn d₀.f (closure half)) (hl : d₀.launch = pt 0)
    (hu : Stub (zoomEnd J₀.e (-(h₀ J₀ D₀)) u)) (h : Departed J₀ d₀ D₀ u d) :
    ∃ y, d = slit d₀ y ∧ Stub y ∧ Back (rsc s d₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u) (y.map (dilation s⁻¹)) := by
  obtain ⟨-, dgood, -, -, -, c, t, hc, hm, ht, hst, hde, hPt, hPf⟩ := h
  set P := zoomEnd J₀.e (-(h₀ J₀ D₀)) u with hP
  have hf : ContinuousOn d₀.f (closure half) := hg.2.1.2
  have hsw := N11_4Pok.segment_word d₀.w hc hm ht
  have ed : d = slit d₀ (c.segment t) := by
    rw [hde]
    show _ = (⟨segWord d₀.w _, _⟩ : ChordData)
    rw [hsw]
  have hyc := N11_4Pok.stub_closure hst
  have hstage : N11_4Gate.StageOf d₀.w (c.segment t) := ⟨c, t, hc, hm, ht, hsw, rfl⟩
  obtain ⟨g1, g2, g3⟩ := slit_dil (d := d₀) hs hstage
  have hsy := stub_dil (inv_pos.2 hs) hst
  refine ⟨c.segment t, ed, hst, g1, hsy.simple, N11_4Pok.stub_closure hsy, ?_, N11_4Gate.good_congr g2 g3 (rsc_good hs (ed ▸ dgood))⟩
  rw [N14_4.mapOnTrace_apply (N11_4Pok.stub_closure hsy)]
  show ((c.segment t).map (dilation s⁻¹)).map (d₀.f ∘ dilation s) = P
  rw [map_scale hs hf hyc]
  refine N11_4Gate.eq_of_trace ?_ hu.simple ?_ ?_
  · exact N7_3Base.curve_simple_map hst.simple closed_half hf hyc hinj
  · rw [N62_6Fin.start_map' (hf.mono hyc), hst.start, hu.start]
    exact hl
  · rw [N62_6Fin.trace_map' (hf.mono hyc), hPt]

/-- **A path back in the scale `s` gives a departure.** -/
theorem dep_of_back (hs : 0 < s) (hg : d₀.good) (hgo : d₀.goal = pole) (hw : ∀ a : ℝ, N61_1.wdil a d₀.w = d₀.w)
    (hfr : (box₀ J₀).front u) (hy : Stub y) (h : Back (rsc s d₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u) y) :
    Departed J₀ d₀ D₀ u (slit d₀ (y.map (dilation s))) ∧ (rsc s (slit d₀ (y.map (dilation s)))).w = (slit (rsc s d₀) y).w ∧
      EqOn (rsc s (slit d₀ (y.map (dilation s)))).f (slit (rsc s d₀) y).f (closure half) := by
  set P := zoomEnd J₀.e (-(h₀ J₀ D₀)) u with hP
  have hi := inv_pos.2 hs
  have hf : ContinuousOn d₀.f (closure half) := hg.2.1.2
  have e0 : N61_1.wdil s⁻¹ d₀.w = d₀.w := hw _
  have st0 : N11_4Gate.StageOf d₀.w y := e0 ▸ h.stage
  have st : N11_4Gate.StageOf d₀.w (y.map (dilation s)) := by
    have h1 := (slit_dil (d := d₀) hi st0).1
    rw [inv_inv] at h1
    exact (hw _) ▸ h1
  have hsy := stub_dil hs hy
  have hsc := N11_4Pok.stub_closure hsy
  obtain ⟨-, g2, g3⟩ := slit_dil (d := d₀) hs st
  rw [N61_1.map_map_dil hs] at g2 g3
  have good : (slit d₀ (y.map (dilation s))).good := good_of_rsc hs (N11_4Gate.good_congr g2.symm g3.symm h.good)
  have eP : P = (y.map (dilation s)).map d₀.f := by
    have := h.img
    rw [N14_4.mapOnTrace_apply h.sub] at this
    rw [← this, ← map_scale hs hf hsc, N61_1.map_map_dil hs]
    rfl
  obtain ⟨c, t, hc, hm, ht, hsw, ey⟩ := st
  obtain ⟨U, hU, hch⟩ := segChart_chord hc ht
  rw [← ey] at hch
  have hfin : P.finish = d₀.f (y.map (dilation s)).finish := by rw [eP, N62_6Fin.finish_map' (hf.mono hsc)]
  refine ⟨⟨hfr, good, ?_, ?_, fun N B hb => ?_, c, t, hc, hm, ht, ey ▸ hsy, ?_, ?_, ?_⟩, g2.symm, g3.symm⟩
  · show d₀.f (segChart _ (pt 0)) = P.finish
    rw [hch.2.1, hfin]
  · show d₀.f (segChart _ pole) = pole
    rw [hch.2.2]
    exact hgo
  · have h1 := N11_3Fin.after_lengths hg.1.1 hb hc hm t
    intro r
    have h2 := h1 r
    rw [N11_3Fin.after_word hg.1.1 hc hm, ← hsw] at h2
    exact h2
  · show (⟨segWord d₀.w _, d₀.f ∘ segChart _⟩ : ChordData) = _
    rw [hsw, ey]
  · rw [← ey]
    show P.trace = _
    rw [eP, N62_6Fin.trace_map' (hf.mono hsc)]
  · rw [← ey]
    exact hfin

end IGBlueprint.Lib.N11_4Rdm2

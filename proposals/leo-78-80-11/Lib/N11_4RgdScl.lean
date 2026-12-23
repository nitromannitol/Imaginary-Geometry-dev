import IGBlueprint.Lib.N11_4RgdFam
import IGBlueprint.Lib.N11_4Rdm2Bak
import IGBlueprint.Lib.S2_N11_4ProtectedPieces

/-! # Node 11.4: the second gate of the redrawn chord in another scale

`back_rsc`, `back_unrsc`: the paths back of a chord in two scales. `complete_rsc`, `complete_congr`: the law of an arrival does not see the scale.
`gate_of_back`: a path back whose picture ends at its first point in `Z` is a gate (`GateBy`). `awl_eq`: the law `awl` in the coordinates of the box. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4ProtectedStroke

variable {g d e : ChordData} {z y : Curve} {s k : ℝ}

theorem rsc_inv (hs : 0 < s) (g : ChordData) : rsc s⁻¹ (rsc s g) = g := by
  show (⟨N61_1.wdil s⁻¹⁻¹ (N61_1.wdil s⁻¹ g.w), (rsc s⁻¹ (rsc s g)).f⟩ : ChordData) = g
  rw [rsc_rsc hs, inv_inv, wdil_inv hs]

/-- **The path back in the scale `s`.** -/
theorem back_rsc (hs : 0 < s) (hg : g.good) (h : Back g z y) : Back (rsc s g) z (y.map (dilation s⁻¹)) := by
  have hi := inv_pos.2 hs
  obtain ⟨g1, g2, g3⟩ := slit_dil (d := g) hs h.stage
  have hsub := dil_sub hi h.sub
  refine ⟨g1, N67_1Fin.simple_map h.simple (cont_dil hi) (dil_injective hi), hsub, ?_, N11_4Gate.good_congr g2 g3 (rsc_good hs h.good)⟩
  rw [N14_4.mapOnTrace_apply hsub]
  refine (map_scale hs hg.2.1.2 h.sub).trans ?_
  rw [← N14_4.mapOnTrace_apply h.sub]
  exact h.img

theorem back_unrsc (hs : 0 < s) (hg : g.good) (h : Back (rsc s g) z y) : Back g z (y.map (dilation s)) := by
  have := back_rsc (inv_pos.2 hs) (rsc_good hs hg) h
  rwa [rsc_inv hs, inv_inv] at this

/-! ### The law of the arrival -/

theorem complete_congr (hk : ordinary k) (hd : d.good) (hw : e.w = d.w) (hf : EqOn e.f d.f (closure half)) (T : Tube) :
    T.complete e k = T.complete d k := by
  have htr := N11_3Fin.ae_trace_half hk hd.1
  have h1 : ∀ᵐ c ∂chordal k d.w, c.map e.f = c.map d.f := htr.mono fun c hc => N17_2Chart.map_congr hc hf
  show ((chordal k e.w).restrict {c | c.finish = pole ∧ T.follows (c.map e.f)}).map (fun c => c.map e.f) = _
  rw [hw]
  have h2 : ({c | c.finish = pole ∧ T.follows (c.map e.f)} : Set Curve) =ᵐ[chordal k d.w] {c | c.finish = pole ∧ T.follows (c.map d.f)} := by
    filter_upwards [h1] with c hc
    exact propext ⟨fun h => ⟨h.1, hc ▸ h.2⟩, fun h => ⟨h.1, hc.symm ▸ h.2⟩⟩
  rw [Measure.restrict_congr_set h2]
  exact Measure.map_congr (ae_restrict_of_ae h1)

/-- The dilation of curves, as an equivalence. -/
def dilE (hs : 0 < s) : Curve ≃ᵐ Curve where
  toFun X := X.map (dilation s)
  invFun X := X.map (dilation s⁻¹)
  left_inv X := N61_1.map_map_dil hs X
  right_inv X := dil_dil_inv hs X
  measurable_toFun := N61_1.measurable_cmap (cont_dil hs)
  measurable_invFun := N61_1.measurable_cmap (cont_dil (inv_pos.2 hs))

theorem dil_pole (s : ℝ) : dilation s pole = pole := rfl

/-- **The law of the arrival does not see the scale.** -/
theorem complete_rsc (hk : ordinary k) (hd : d.good) (hs : 0 < s) (T : Tube) : T.complete (rsc s d) k = T.complete d k := by
  have hi := inv_pos.2 hs
  have ho := hd.1.1
  let E := dilE hi
  have eE : ∀ X : Curve, E X = X.map (dilation s⁻¹) := fun _ => rfl
  have ch : chordal k (rsc s d).w = (chordal k d.w).map E := N61_1.chordal_wdil' hk.1 ho hi
  have htr := N11_3Fin.ae_trace_half hk hd.1
  have h1 : ∀ᵐ c ∂chordal k d.w, (E c).map (rsc s d).f = c.map d.f := htr.mono fun c hc => map_scale hs hd.2.1.2 hc
  have hp : ∀ c : Curve, (E c).finish = pole ↔ c.finish = pole := fun c => by
    rw [eE, N62_6Fin.finish_map' (cont_dil hi).continuousOn]
    exact ⟨fun h => dil_injective hi (h.trans (dil_pole _).symm), fun h => by rw [h]; rfl⟩
  show ((chordal k (rsc s d).w).restrict {c | c.finish = pole ∧ T.follows (c.map (rsc s d).f)}).map (fun c => c.map (rsc s d).f) = _
  have am : AEMeasurable (fun c : Curve => c.map (rsc s d).f) ((chordal k d.w).map E) :=
    ch ▸ N14_1.aemeasurable_map_chordal hk.1 (rsc_good hs hd).1.1 (rsc_good hs hd).2.1.2
  rw [ch, E.measurableEmbedding.restrict_map]
  rw [AEMeasurable.map_map_of_aemeasurable (am.mono_measure (by
    rw [← E.measurableEmbedding.restrict_map]; exact Measure.restrict_le_self)) E.measurable.aemeasurable]
  have h2 : (E ⁻¹' {c | c.finish = pole ∧ T.follows (c.map (rsc s d).f)} : Set Curve) =ᵐ[chordal k d.w]
      {c | c.finish = pole ∧ T.follows (c.map d.f)} := by
    filter_upwards [h1] with c hc
    exact propext ⟨fun h => ⟨(hp c).1 h.1, hc ▸ h.2⟩, fun h => ⟨(hp c).2 h.1, show T.follows ((E c).map (rsc s d).f) from hc.symm ▸ h.2⟩⟩
  rw [Measure.restrict_congr_set h2]
  exact Measure.map_congr (ae_restrict_of_ae h1)

/-- The same after a path back. -/
theorem complete_slit (hk : ordinary k) (hs : 0 < s) (h : Back g z y) (T : Tube) :
    T.complete (slit (rsc s g) (y.map (dilation s⁻¹))) k = T.complete (slit g y) k := by
  obtain ⟨-, g2, g3⟩ := slit_dil (d := g) hs h.stage
  rw [complete_congr hk (rsc_good hs h.good) g2 g3, complete_rsc hk h.good hs]

/-! ### The gate -/

theorem gate_of_back (hg : g.good) (h : Back g z y) {Z : Set Sph} (hf : z.finish ∈ Z) (h1 : z.trace ∩ Z ⊆ {z.finish}) : GateBy g Z z y := by
  obtain ⟨c, t, hc, hm, ht, hsw, ey⟩ := h.stage
  obtain ⟨U, hU, hch⟩ := segChart_chord hc ht
  rw [← ey] at hch
  have ez : y.map g.f = z := by rw [← N14_4.mapOnTrace_apply h.sub]; exact h.img
  refine ⟨h.good, fun N B hb => ?_, h.stage, h.img, h.sub, ?_, congrArg g.f hch.2.2, hf, h1⟩
  · have h1 := N11_3Fin.after_lengths hg.1.1 hb hc hm t
    intro r
    have h2 := h1 r
    rw [N11_3Fin.after_word hg.1.1 hc hm, ← hsw] at h2
    exact h2
  · show g.f (segChart y (pt 0)) = z.finish
    rw [hch.2.1, ← ez, N62_6Fin.finish_map' (hg.2.1.2.mono h.sub)]

theorem zoom_inv (e : End) (h : ℝ) (c : ChordData) : zoomData e h (zoomData e (-h) c) = c := by
  show (⟨c.w, dilation (Real.exp (-(e.sign * h))) ∘ (dilation (Real.exp (-(e.sign * -h))) ∘ c.f)⟩ : ChordData) = c
  have : dilation (Real.exp (-(e.sign * h))) ∘ (dilation (Real.exp (-(e.sign * -h))) ∘ c.f) = c.f := by
    funext q
    show dilation _ (dilation _ (c.f q)) = _
    rw [dil_dil, ← Real.exp_add, show -(e.sign * h) + -(e.sign * -h) = 0 by ring, Real.exp_zero, dil_one]
  rw [this]

/-- The law `awl` in the coordinates of the box. -/
theorem awl_eq (J₁ : Junction) (D₁ : ℝ) (d : ChordData) (y : Curve) (k : ℝ) :
    awl J₁ D₁ d y k = (box₁ J₁).outer.complete (slit (zoomData J₁.e (h₁ J₁ D₁) d) y) k := by
  unfold awl aft
  rw [zoom_inv]

end IGBlueprint.Lib.N11_4Rgd

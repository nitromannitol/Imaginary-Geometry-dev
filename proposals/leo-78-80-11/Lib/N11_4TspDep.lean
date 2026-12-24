import IGBlueprint.Lib.S2_N11_4ProtectedStroke
import IGBlueprint.Lib.S2_N11_4ProtectedDepart
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N17_1FinCut
import IGBlueprint.Lib.N11_3FinMea
import IGBlueprint.Lib.N11_3FinRes
import IGBlueprint.Lib.N15_6Cut
import IGBlueprint.Lib.N3_2

/-!
# Node 11.4: the path of almost every departure is simple

`through_simple`: the first part of a simple curve up to a set which does not hold its start is simple.
`fr_simple`: if the chord `d₀` from `0` charges only simple curves, then for almost every departure `u` the path, in the coordinates of the chords, is simple.
`base_simple`: this holds for the protected chord. (Its path need not be a stub: with a weight below `avoid k` on a free side the chord may meet the real line.)

This file lies below `N11_4PokChord` and `S2_N11_4ProtectedPieces`, so that both can use it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Tsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke

/-- The first part of a simple curve is simple, if it ends in a set which does not hold the start of the curve. -/
theorem through_simple {c : Curve} (hc : c.Simple) {Z : Set Sph} (h0 : c.start ∉ Z) (hf : (c.through Z).finish ∈ Z) : (c.through Z).Simple := by
  obtain ⟨s, hs, e⟩ := N11_3Fin.through_pre c Z
  rw [← e] at hf ⊢
  have r1 : (c.part 0 s).finish = c.run s := by
    show (c.part 0 s).run 1 = _
    rw [N17_1Fin.part_run c hs ⟨zero_le_one, le_rfl⟩, mul_one]
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun h => h0 ?_
    rw [r1, ← h] at hf
    exact hf
  intro a ha b hb hab
  rw [N17_1Fin.part_run c hs ha, N17_1Fin.part_run c hs hb] at hab
  exact mul_left_cancel₀ hs0.ne' (hc ⟨mul_nonneg hs.1 ha.1, by nlinarith [hs.1, hs.2, ha.1, ha.2]⟩
    ⟨mul_nonneg hs.1 hb.1, by nlinarith [hs.1, hs.2, hb.1, hb.2]⟩ hab)

/-- **The path of almost every departure is simple**, for a chord from `0` which charges only simple curves. -/
theorem fr_simple {k : ℝ} (hk : ordinary k) {d₀ : ChordData} (good : d₀.good) (hin : ∀ᵐ c ∂d₀.law k, c.Simple ∧ c.start = pt 0)
    {J₀ : Junction} (ok₀ : J₀.OK) (D₀ : ℝ) : ∀ᵐ u ∂fr k J₀ d₀ D₀, (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).Simple := by
  have hV : N11_4R.boxValid (box₀ J₀) J₀.N J₀.H := (ok₀.models.midBox J₀.i).valid
  have hEb : (box₀ J₀).box.valid := hV.1
  have mW : Measurable (box₀ J₀).box.toW := N11_3Fin.meas_toW hEb
  have mS : MeasurableSet (box₀ J₀).startEvent := (front_arcsR hV).meas.preimage mW
  have h0w : pt 0 ∉ (box₀ J₀).box.w := by
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pt_notMem_half (z := 0) rfl (hEb.2.2 ⟨z, hz, h⟩)
  have e : (dz J₀ d₀ D₀).law k = (d₀.law k).map (zoomEnd J₀.e (h₀ J₀ D₀)) := zoom_law' hk good _ _
  have : IsProbabilityMeasure (d₀.law k) := N11_3Fin.law_prob hk good
  have : IsFiniteMeasure ((dz J₀ d₀ D₀).law k) := by
    rw [e]
    infer_instance
  have hin' : ∀ᵐ c ∂(dz J₀ d₀ D₀).law k, c.Simple ∧ c.start = pt 0 := by
    rw [e]
    refine (zoomEquiv J₀.e (h₀ J₀ D₀)).measurableEmbedding.ae_map_iff.2 (hin.mono fun c hc => ⟨simple_zoom _ _ hc.1, ?_⟩)
    show (zoomEnd J₀.e (h₀ J₀ D₀) c).start = _
    rw [zoom_apply, N62_6Fin.start_map' (cont_zoom _ _).continuousOn, hc.2]
    show pt (((Real.exp (-(J₀.e.sign * h₀ J₀ D₀)) : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  refine AeFactor.ae_map_of_ae mW ?_
  filter_upwards [ae_restrict_of_ae hin', ae_restrict_mem mS] with c h1 h2
  exact simple_zoom _ _ (through_simple h1.1 (h1.2 ▸ h0w) (show (box₀ J₀).front ((box₀ J₀).box.toW c) from h2).2.1)

/-- **The path of almost every departure of the protected chord is simple.** -/
theorem base_simple {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) {J₀ : Junction} (ok₀ : J₀.OK) (D₀ : ℝ) :
    ∀ᵐ u ∂fr k J₀ (base k p) D₀, (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).Simple := by
  obtain ⟨good, hleg, -⟩ := depart_ok hp hk
  refine fr_simple hk good ?_ ok₀ D₀
  rw [base_law]
  exact (N7_4.ae_simple_halfChord_legal hk hleg).mono fun c hc => ⟨hc.1, hc.2.1⟩

/-- The same for the middle chord `xm` of `ChordAt`, with any flanks. -/
theorem xm_simple {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) {J₀ : Junction} (ok₀ : J₀.OK) (c : Side → Curve) (D₀ D₁ : ℝ) :
    ∀ᵐ u ∂fr k J₀ (base k p) D₀, (xm k J₀ (base k p) c D₀ D₁ u).P.Simple := base_simple hp hk ok₀ D₀

/-- **The path of almost every departure stays in the closed half plane**, for a chord which charges only curves in it. -/
theorem fr_half {k : ℝ} (hk : ordinary k) {d₀ : ChordData} (good : d₀.good) (hin : ∀ᵐ c ∂d₀.law k, c.trace ⊆ closure half)
    {J₀ : Junction} (ok₀ : J₀.OK) (D₀ : ℝ) : ∀ᵐ u ∂fr k J₀ d₀ D₀, (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace ⊆ closure half := by
  have hV : N11_4R.boxValid (box₀ J₀) J₀.N J₀.H := (ok₀.models.midBox J₀.i).valid
  have mW : Measurable (box₀ J₀).box.toW := N11_3Fin.meas_toW hV.1
  have zc : ∀ (h : ℝ) {c : Curve}, c.trace ⊆ closure half → (zoomEnd J₀.e h c).trace ⊆ closure half := fun h c hc => by
    rw [zoom_apply, N62_6Fin.trace_map' (cont_zoom _ _).continuousOn]
    exact (image_mono hc).trans (N15_6P.dil_closure (Real.exp_pos _)).image_subset
  have e : (dz J₀ d₀ D₀).law k = (d₀.law k).map (zoomEnd J₀.e (h₀ J₀ D₀)) := zoom_law' hk good _ _
  have : IsProbabilityMeasure (d₀.law k) := N11_3Fin.law_prob hk good
  have : IsFiniteMeasure ((dz J₀ d₀ D₀).law k) := by
    rw [e]
    infer_instance
  have hin' : ∀ᵐ c ∂(dz J₀ d₀ D₀).law k, c.trace ⊆ closure half := by
    rw [e]
    exact (zoomEquiv J₀.e (h₀ J₀ D₀)).measurableEmbedding.ae_map_iff.2 (hin.mono fun c hc => zc _ hc)
  refine AeFactor.ae_map_of_ae mW ?_
  filter_upwards [ae_restrict_of_ae hin'] with c hc
  obtain ⟨s, hs, e⟩ := N11_3Fin.through_pre c (box₀ J₀).box.w
  refine zc _ (Subset.trans ?_ hc)
  show (c.through (box₀ J₀).box.w).trace ⊆ c.trace
  rw [← e]
  rintro _ ⟨r, hr, rfl⟩
  rw [N17_1Fin.part_run c hs hr]
  exact ⟨s * r, ⟨mul_nonneg hs.1 hr.1, by nlinarith [hs.1, hs.2, hr.1, hr.2]⟩, rfl⟩

/-- The path of almost every middle chord `xm` of the protected chord stays in the closed half plane. -/
theorem xm_half {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) {J₀ : Junction} (ok₀ : J₀.OK) (c : Side → Curve) (D₀ D₁ : ℝ) :
    ∀ᵐ u ∂fr k J₀ (base k p) D₀, (xm k J₀ (base k p) c D₀ D₁ u).P.trace ⊆ closure half := by
  obtain ⟨good, hleg, -⟩ := depart_ok hp hk
  refine fr_half hk good ?_ ok₀ D₀
  rw [base_law]
  exact N3_2.ae_trace hk.1 hleg.1

end IGBlueprint.Lib.N11_4Tsp

end

import IGBlueprint.Lib.N7_4FinYCG
import IGBlueprint.Lib.N7_4FinL
import IGBlueprint.Lib.N7_4FinN

/-!
# Node 7.4: the first line given the second one, after a cut of the second one

`Ker`: the law of the first line given the second one, in the region beyond the stage `a`. `ker_cut`: this law
is the image, in the chart of the cut, of the law for the rest of the second line. `path_cut`: the same for the
second line itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Emb Fit Facts realPt_inj realPt_mem)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_2Fin (Pre Cuts)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {v : Word} {a d : Stage} {T : ℝ≥0}

/-- The law of the first line in the region beyond the stage `a` of the second one. -/
def Ker (k : ℝ) (s : Side) (w : Word) (e : ℝ) (a : Stage) (K : Measure Curve) : Prop :=
  (¬ Fit s (oword k s w e) a → K = 0) ∧
    (Fit s (oword k s w e) a → ∃ o, s.sign * o ≤ 0 ∧ rch s a (realPt o) = realPt (-e) ∧
      (wdOf k (hout k s (oword k s w e) a) o).ready ∧
      K = ((chordal k (wdOf k (hout k s (oword k s w e) a) o)).restrict (Gd s)).map
        fun m => m.map (aff 1 e ∘ rch s a ∘ aff 1 o))

theorem compactH : IsCompact (closure half) := isClosed_closure.isCompact

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem meas_sub : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
  (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet

end

/-- Images of curves under two charts, for laws. -/
theorem law_map {μ : Measure Curve} {φ ψ : SphereMap} (hμ : ∀ᵐ c ∂μ, c.trace ⊆ closure half)
    (hφ : ContinuousOn φ (closure half)) (hm : MapsTo φ (closure half) (closure half))
    (hψ : ContinuousOn ψ (closure half)) :
    (∀ᵐ c ∂μ.map (fun c => c.map φ), c.trace ⊆ closure half) ∧
      (μ.map fun c => c.map φ).map (fun c => c.map ψ) = μ.map fun c => c.map (ψ ∘ φ) := by
  have h1 := N17_2Chart.aemeasurable_map compactH hφ hμ
  have h2 : ∀ᵐ c ∂μ.map (fun c => c.map φ), c.trace ⊆ closure half := by
    refine (ae_map_iff h1 meas_sub).2 ?_
    filter_upwards [hμ] with c hc
    rw [(N7_3Fin.map_facts hc hφ).2.2]
    exact (hm.mono_left hc).image_subset
  refine ⟨h2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (N17_2Chart.aemeasurable_map compactH hψ h2) h1]
  refine Measure.map_congr ?_
  filter_upwards [hμ] with c hc
  exact N17_2Chart.map_map compactH compactH hc hφ hm hψ

/-- The chart after the cut, read from the start of the rest of the second line. -/
theorem yC_undo (p : Sph) : yC s e a T (aff 1 (yE s e a T) p) = aff 1 e (a.zipChart T p) := by
  unfold yC
  rw [Function.comp_apply, Function.comp_apply, aff_undo2]

theorem yC_cont (hc : Cuts a T d) : ContinuousOn (yC s e a T) (closure half) :=
  (Emb.aff one_pos _).cont.comp (hc.cont.comp (Emb.aff one_pos _).cont (Emb.aff one_pos _).maps)
    (hc.maps.comp (Emb.aff one_pos _).maps)

/-- **The second line, after the cut.** -/
theorem path_cut (hc : Cuts a T d) : a.path.map (aff 1 e) =
    ((a.segment T).map (aff 1 e)).join ((d.path.map (aff 1 (yE s e a T))).map (yC s e a T)) := by
  obtain ⟨hj, -⟩ := cut_trace hc
  have h1 : (d.path.map (a.zipChart T)).trace ⊆ closure half := by
    rw [(N7_3Fin.map_facts hc.tail.1 hc.cont).2.2]
    exact (hc.maps.mono_left hc.tail.1).image_subset
  have hE : ∀ y : ℝ, Emb (aff 1 y) := Emb.aff one_pos
  rw [hc.path, N8_2Fin.map_join' hj hc.seg.1 h1 (hE e).cont,
    N17_2Chart.map_map compactH compactH hc.tail.1 hc.cont hc.maps (hE e).cont,
    N17_2Chart.map_map compactH compactH hc.tail.1 (hE _).cont (hE _).maps (yC_cont hc)]
  congr 2
  funext p
  exact (yC_undo p).symm

/-- **The first line given the second one, after a cut of the second one.** -/
theorem ker_cut (hk : ordinary k) (he : 0 ≤ s.sign * e) (hr : N42_1Fin.Reg (oword k s w e) a) (ha : Pre a)
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) < a.life) (hc : Cuts a T d)
    (hrw : a.reword (oword k s w e) T = N7_3Fin.pushed (oword k s w e) a.toDrive.realDriver T)
    (hord : (a.reword (oword k s w e) T).ordered) (hoff : Disjoint (a.segment T).trace s.opp.physicalRay)
    (hLa : Line a.path) (hLd : Line d.path)
    (hfa : Disjoint a.path.trace s.opp.physicalRay → Fit s (oword k s w e) a)
    (hfd : Disjoint d.path.trace s.opp.physicalRay → Fit s (oword k s (yW k s w e a T) (yE s e a T)) d)
    {K K' : Measure Curve} (hK : Ker k s w e a K) (hK' : Ker k s (yW k s w e a T) (yE s e a T) d K') :
    K = K'.map fun c => c.map (yC s e a T) := by
  have hiff := off_cut hr ha hT hTl hc s.opp hoff
  by_cases hF : Fit s (oword k s w e) a
  swap
  · rw [hK.1 hF, hK'.1 fun h => hF (hfa (hiff.2 h.off)), Measure.map_zero]
  have hF' := hfd (hiff.1 hF.off)
  obtain ⟨o, -, ho, hrdy, rfl⟩ := hK.2 hF
  obtain ⟨o', -, ho', hrdy', rfl⟩ := hK'.2 hF'
  obtain ⟨y₁, J, hB⟩ := reg_all hk.1 hF
  obtain ⟨y₁', J', hB'⟩ := reg_all hk.1 hF'
  obtain ⟨A, hA⟩ := op_iso hr hT hTl.le hoff
  obtain ⟨δ, hδ, hZ, hH⟩ := cut_region hk.1 he hr ha hT hTl hc hrw hord hF hF' hA hLa hLd hB.data.emb ho ho'
  have hH' : Aeq (hout k s (oword k s (yW k s w e a T) (yE s e a T)) d)
      fun y => hout k s (oword k s w e) a (δ * y + (o - δ * o')) := by
    obtain ⟨S, hS, h1⟩ := hH
    refine ⟨S, hS, fun y hy => ?_⟩
    have h2 := h1 y hy
    unfold hout
    rw [h2]
  have hS1 : Stp (hout k s (oword k s w e) a) := hB.stp.add _
  have hS2 : Stp (hout k s (oword k s (yW k s w e a T) (yE s e a T)) d) := hB'.stp.add _
  rw [(wdOf_dil hk.1 hS1 hS2 hδ hH' (show δ * o' + (o - δ * o') = o by ring)).1]
  set P := chordal k (wdOf k (hout k s (oword k s (yW k s w e a T) (yE s e a T)) d) o') with hP
  have hL : ∀ᵐ c ∂P, Line c := ae_line' hk hrdy'
  have hD := emb_dil hδ
  have hDm : Measurable fun c : Curve => c.map (dilation δ) :=
    N61_1.measurable_cmap (by rw [N17_2Chart.dilation_eq]; exact N17_2Chart.continuous_aff hδ 0)
  have hsub : ∀ᵐ c ∂P.restrict (Gd s), c.trace ⊆ closure half :=
    ae_restrict_of_ae (hL.mono fun c hc => hc.sub)
  have h1 : (P.map fun c => c.map (dilation δ)).restrict (Gd s) =
      (P.restrict (Gd s)).map fun c => c.map (dilation δ) := by
    rw [Measure.restrict_map hDm (measurableSet_gd s)]
    congr 1
    refine Measure.restrict_congr_set ?_
    filter_upwards [hL] with c hc
    exact propext (gd_dil hδ hc)
  have hE1 : Emb (aff 1 e ∘ rch s a ∘ aff 1 o) :=
    (Emb.aff one_pos _).comp (hB.data.emb.comp (Emb.aff one_pos _))
  have hE2 : Emb (aff 1 (yE s e a T) ∘ rch s d ∘ aff 1 o') :=
    (Emb.aff one_pos _).comp (hB'.data.emb.comp (Emb.aff one_pos _))
  rw [h1, (law_map hsub hD.cont hD.maps hE1.cont).2, (law_map hsub hE2.cont hE2.maps (yC_cont hc)).2]
  refine Measure.map_congr ?_
  filter_upwards [hsub] with c hcs
  refine N17_2Chart.map_congr hcs fun p hp => ?_
  have h2 := hZ hp
  simp only [Function.comp_apply] at h2 ⊢
  rw [yC_undo, h2]

end IGBlueprint.Lib.N7_4Fin

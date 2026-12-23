import IGBlueprint.Lib.N51_3FinStp
import IGBlueprint.Lib.N36_2FinPhy

/-!
# Node 51.3: the clauses in a bounded domain

`physStep`: the argument of 36.2 (as `N44_2Fin.physStep`), from the clauses of `FillingGraph`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (Grows transportStep clockStep readStep chartStep nonempty_of_chart ae_map_of_leftInv)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans)
open IGBlueprint.Lib.N36_2Fin (Once Phy.ae_once Phy.grows_of Phy.closure_map Phy.ae_map_inv Phy.projects_map)

/-- **The step `PhysStep`.** -/
theorem physStep : PhysStep := by
  intro _ K w G _ _ hF U x y f hb hf
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K _
  have hc : ContinuousOn f (closure half) := hf.1.1.2
  have hU : f '' half = onSphere U := hf.1.1.1.2.2.1.image_eq
  have hne := nonempty_of_chart hf
  obtain ⟨z, hz, -⟩ := N44_1Fin.list_through (v := Complex.I) (by show 0 < Complex.I.im; simp)
  have htr : ∀ᵐ h ∂w.field K, (G h).trace = closure half := hF.2.2.1.mono fun h hh => hh.2.2.2.1
  have hon : ∀ v ∈ H, ∀ᵐ h ∂w.field K, Once (G h) v := fun v hv => by
    obtain ⟨z, hz, m, rfl⟩ := N44_1Fin.list_through hv
    exact (hF.2.2.2.2 z hz).mono fun h hh => hh.1 m
  have hgr : ∀ᵐ h ∂w.field K, Grows U ((G h).map f) := by
    filter_upwards [htr, Phy.ae_once hF.1 hon, hF.2.2.2.2 z hz] with h h1 h2 h3
    exact transportStep U x y f hf _ h1.subset (Phy.grows_of h1 h2 hz h3)
  have hcl : ∀ᵐ h ∂w.field K, ((G h).map f).trace = closure (onSphere U) := htr.mono fun h h1 => by
    rw [N19_2.trace_map_eq h1.subset hc, h1, ← hU, Phy.closure_map hc Subset.rfl]
  obtain ⟨⟨g, hgm, hg⟩, h7⟩ := chartStep K U x y f hf
  have hYm : AEMeasurable (fun h => (G h).map f) (w.field K) := by
    have h8 := N17_2Chart.aemeasurable_map (P := (w.field K).map G) (g := f) (K := closure half) isClosed_closure.isCompact
      hc ?_
    · exact h8.comp_measurable hF.1
    · have hm : MeasurableSet {c : Curve | c.trace ⊆ closure half} := N12_1Fin.measurableSet_sub
      exact (ae_map_iff hF.1.aemeasurable hm).2 (htr.mono fun h h1 => h1.subset)
  have hYG : Recovers (w.field K) (fun h => (G h).map f) G := ⟨hYm, g, hgm, htr.mono fun h h1 => hg _ h1.subset⟩
  have hYi : Recovers (w.field K) (fun h => (G h).map f) id := Recovers.trans hYG hF.2.1
  have hiY : Recovers (w.field K) id fun h => (G h).map f := by
    obtain ⟨F, hF, hFe⟩ := hYm
    exact ⟨aemeasurable_id, F, hF, hFe.mono fun h hh => hh.symm⟩
  refine ⟨?_, ?_, hYi, fun a ha => ?_, fun v hv => ?_⟩
  · refine AEMeasurable.comp_aemeasurable (readStep U hb hne _ ?_) hYm
    obtain ⟨-, g', hg', hge⟩ := hYi
    exact Phy.ae_map_inv hYm hg' hge (p := fun c => onSphere U ⊆ c.trace ∧ Grows U c) (by
      filter_upwards [hcl, hgr] with h h1 h2 using ⟨h1.symm ▸ subset_closure, h2⟩)
  · filter_upwards [hcl, hgr] with h h1 h2
    exact ⟨h1, clockStep U hb hne _ (h1.symm ▸ subset_closure) h2, h2.1⟩
  · obtain ⟨hAm, B, hBm, hB⟩ := h7 a ha
    have h9 : Recovers (w.field K) id (fieldIn U f a K) := ⟨aemeasurable_id, _, hAm, ae_of_all _ fun _ => rfl⟩
    have h10 : Recovers (w.field K) (fieldIn U f a K) id := ⟨hAm.aemeasurable, B, hBm, ae_of_all _ fun x => hB x⟩
    exact ⟨Recovers.trans hYi h9, Recovers.trans h10 hiY⟩
  · filter_upwards [hF.2.2.2.1 v hv, htr] with h h1 h2
    rw [← hU]
    exact Phy.projects_map hc hf.2 h2.subset h1

end IGBlueprint.Lib.N51_3Fin

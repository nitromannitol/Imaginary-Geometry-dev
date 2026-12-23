import IGBlueprint.Lib.N44_2FinDefs
import IGBlueprint.Lib.N44_1Fin
import IGBlueprint.Lib.N33_1Fin
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 44.2 from the steps

`one`: the clauses for one word. `of_steps`: the node, conditional on 43.3, 43.4, 43.5 and 35.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (flip)

/-- The steps. -/
structure All : Prop where
  edge : EdgeStep
  finish : EndStep
  target : TargetStep
  last : LastStep
  phys : PhysStep

variable {K : ℝ} {w : Word}

theorem good_fill (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (hK : 8 ≤ K) (hw : w.twoEnded K) :
    Good K w (highFill K w) := by
  obtain ⟨h1, h2⟩ := N44_1Fin.highFill_spec N44_1Fin.steps h43 h44 hK hw
  exact ⟨h1.1, h2⟩

/-- The coupled law is the law of the graph. -/
theorem paired_eq (hK : 0 < K) (hw : w.legal) {G : HGraph} (h : FieldGraph K w G) :
    paired K w = (w.field K).map fun h => (G h, h) := by
  have h1 : Measurable fun h => (G h, h) := h.1.prodMk measurable_id
  rw [← N37_3.paired_snd hK hw.1, Measure.map_map h1 measurable_snd]
  refine Eq.trans Measure.map_id.symm (Measure.map_congr ?_)
  exact h.2.mono fun p hp => Prod.ext hp.symm rfl

/-- **The projections for one word.** -/
theorem one (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (h45 : N43_5Fin.Statement) (h35 : Open35_3)
    (hK : 8 ≤ K) (hw : w.twoEnded K) {U : Window} {a b : Sph} {f : SphereMap} (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) : highProjections K w U f ∧ highConclusion K w U f := by
  have hc : highConclusion K w U f := N44_1Fin.n44_1 K w U a b f hK hw hb hf
  have hG := good_fill h43 h44 hK hw
  obtain ⟨z₀, hz₀, -⟩ := N44_1Fin.list_through (v := Complex.I) (show 0 < Complex.I.im by simp)
  have h1 := hG.2 z₀ hz₀
  have hp : ∀ᵐ h ∂w.field K, (highFill K w h).times pole = {1} := h1.mono fun h g => S.finish _ _ _ g.1 g.2
  have ht := S.target h35 K w _ hK hw hG (S.edge h43 h44 h45 K w _ hK hw hG)
  refine ⟨⟨S.phys K w _ U a b f hb hf hG hc.1.2.1 ht, hp, ht, fun hfil => ?_⟩, hc⟩
  have hft : filledTargets K w := (N33_1Fin.n33_1 K w hK hfil U a b f hb hf).1
  refine ⟨?_, hft⟩
  have h2 : ∀ᵐ h ∂w.field K, (graphPath K w h).noHoles ∧ (graphPath K w h).times pole = {1} := by
    have h3 := hft.2.1
    rw [paired_eq (by linarith) hfil.1 hft.1] at h3
    exact ae_of_ae_map (hft.1.1.prodMk measurable_id).aemeasurable h3
  have h5 := ht pole N1_1.pole_mem_closure_half
  filter_upwards [h1, hp, h2, h5] with h a1 a2 a3 a4
  have e : targetBranch K w pole h = graphPath K w h := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl]
  rw [e] at a4
  exact S.last _ _ _ _ a1.1 a1.2 a2 a3.1 a4

/-- **Node 44.2 from the steps**, 43.3, 43.4, 43.5 and 35.3. -/
theorem of_steps (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) (h45 : N43_5Fin.Statement)
    (h35 : Open35_3) : Statement := by
  intro K w U a b f hK hw hb hf
  obtain ⟨h1, h2⟩ := one S h43 h44 h45 h35 hK hw hb hf
  have hj : (w.complement K).twoEnded K := (h43 K w U a b f Complex.I ∅ hK hw (show 0 < Complex.I.im by simp) hb hf).1
  have hf' : StripChart (f ∘ exchange) (onSphere U) b a := DefectA03.stripChart_exchange hf
  exact ⟨h1, h2, (one S h43 h44 h45 h35 hK hj hb hf').1⟩

end IGBlueprint.Lib.N44_2Fin

import IGBlueprint.Lib.N38_5FinDefs
import IGBlueprint.Lib.N17_1FinData

/-!
# Node 38.5: the past given its arm, and an independent future

`lawStep`: `LawStep`, from the cut of 17.1 (`cut_law`, `past_split`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin hiding glue
open IGBlueprint.Lib.N17_1Fin

/-- **The past given its arm, and an independent future.** -/
theorem lawStep : LawStep := by
  intro K hK
  obtain ⟨θ, t1, t2, t3, t4⟩ := past_split hK
  change _ = pastLaw K at t2
  have pA := lawA hK
  have hpast := past_prob hK
  have hfut := fut_prob hK
  set J := chordal (dual K) (outgoing (dual K)) ⊗ₘ θ with hJ
  obtain ⟨α, hα, hα'⟩ := exists_inverse (J := J) (p := PastOk) t4 fun a a' c h h' =>
    esc_inj h.1 h'.1 (by rw [front_unique h.2.2 h'.2.2])
  have hαp : ∀ᵐ p ∂pastLaw K, PastOk (α p) p := by
    rw [← t2]
    refine AeFactor.ae_map_of_ae measurable_snd ?_
    filter_upwards [t4, hα'] with z h1 h2
    rw [← h2]; exact h1
  have p1 := past_ends hK
  rw [← t2] at p1
  obtain ⟨c1, c2⟩ := cut_law hK hα hαp
  refine ⟨θ, t1, t3, ?_, c1, ?_⟩
  · exact Filter.Eventually.and t4 (ae_of_ae_map measurable_snd.aemeasurable p1)
  · have e : (pastLaw K).prod (futLaw K) = (J.prod (futLaw K)).map (Prod.map Prod.snd id) := by
      rw [← t2, ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
    have hg : Measurable fun z : Curve × Curve => (z.1, glue (α z.1, z.2)) :=
      measurable_fst.prodMk (measurable_glue.comp ((hα.comp measurable_fst).prodMk measurable_snd))
    rw [c2, e, Measure.map_map hg (measurable_snd.prodMap measurable_id)]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hα'] with z hz
    show (z.1.2, glue (α z.1.2, z.2)) = (z.1.2, glue (z.1.1, z.2))
    rw [← hz]

end IGBlueprint.Lib.N38_5Fin

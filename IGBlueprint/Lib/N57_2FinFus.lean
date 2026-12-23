import IGBlueprint.Lib.N57_2FinInD
import IGBlueprint.Lib.N51_1Fin

/-!
# Node 57.2, `FuseStep`: the unsigned field given the code of the fusion

`fuseStep`: the past of the fusion determines its code (`CodeStep` of 51.1), and given the past the unsigned field has the law of its side
(`LawStep` with `KernStep` of 51.1). The kernel of the past is moved to the code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin (given_code)

/-- **The step `FuseStep`.** -/
theorem fuseStep : FuseStep := by
  intro h35 K w hK hw u hu R hR hin
  have hP : IsProbabilityMeasure (w.field K) := N15_8Fin.isProb_field K w
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  obtain ⟨hB, f, hf, hfe⟩ := N51_1Fin.codeStep h35 K w hK hw u hu
  set B : HField → Curve := fun g => Fusion.past (fusedAt K w g u)
  let X : ℕ → HField → HField := fun _ g => Fusion.unsigned (fusedAt K w g u)
  let s : ℕ → Curve → Side := fun _ t => (f t).2.2.1
  have hs : ∀ᵐ g ∂w.field K, s 0 (B g) = Fusion.side (fusedAt K w g u) := hfe.mono fun g hg => by
    show (f (B g)).2.2.1 = _
    rw [hg]; rfl
  obtain ⟨Z, m1, m2, ζ, σ, D, hσ, G, hD, hd⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
  obtain ⟨κ, hG, hk⟩ := N51_1Fin.kernStep (w.field K) B X s (fun s => s.rootLaw K) (fun _ _ _ => True) hB (fun _ => G.2.1)
    (fun _ => hf.snd.snd.fst) (fun s => inferInstance) (fun _ _ => ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => Iff.rfl⟩)
    (fun _ => ⟨Z, m1, m2, ζ, σ, D ∩ {g | s 0 (B g) = Fusion.side (fusedAt K w g u)}, hσ, G, by filter_upwards [hD, hs] with g h1 h2 using ⟨h1, h2⟩, by
      rintro x ⟨hx, hx'⟩
      have hx' : s 0 (B x) = Fusion.side (fusedAt K w x u) := hx'
      refine ⟨(hd x hx).1.trans hx'.symm, ?_⟩
      rintro y ⟨hy, -⟩ he
      exact ⟨((hd x hx).2 y hy he).1, fun _ h => absurd trivial h⟩⟩)
    (fun t g => Fusion.side (fusedAt K w g u) = s 0 t ∧ inRoot (fusedAt K w g u) ∧ R (s 0 t) (Fusion.unsigned (fusedAt K w g u)))
    (by
      filter_upwards [hs, hin, avg_ae h35 hK hw hu hR] with g h1 h2 h3
      exact ⟨h1.symm, h2, by rw [h1]; exact h3⟩)
  have hC : AEMeasurable (Fusion.code ∘ fun g => fusedAt K w g u) (w.field K) := (hf.comp_aemeasurable hB).congr hfe
  refine ⟨fun z => κ z.1, given_code hG hC hf measurable_fst (hfe.mono fun g h => h.symm) (ae_of_all _ fun g => rfl), ?_⟩
  have hm : ((w.field K).map (Fusion.code ∘ fun g => fusedAt K w g u)).map Prod.fst = (w.field K).map B := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hC]; rfl
  rw [← hm] at hk
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hk] with z hz
  exact ⟨_, hz.2.1 0, hz.1⟩

end IGBlueprint.Lib.N57_2Fin

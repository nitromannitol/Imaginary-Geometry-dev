import IGBlueprint.Lib.N78_MirCov
import IGBlueprint.Lib.N78_MirMea
import IGBlueprint.Lib.N78_MshTop

/-!
# Node 78.1: `InnerStep`

`inner_ae`: the continuation runs along disc rays at the points of the half-plane off the seed line, for each legal word for which it is simple. `innerStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mir

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc

variable {q : ℝ} {w : Word} {z : ℂ}

/-- **The continuation runs along disc rays off the seed line.** -/
theorem inner_ae (hq : flowing q) (hw : w.legal) (hz : z ∈ H) (hs : ∀ᵐ h ∂w.field q, Goes (arr q w z h) → (contLine q w z h).Simple) :
    ∀ᵐ h ∂w.field q, Goes (arr q w z h) → Inr q h (contLine q w z h) (arr q w z h).stem := by
  have hstem : AEMeasurable (fun h => (arr q w z h).stem) (w.field q) :=
    (N62_5Fin.meas_crv (θ := 0) hq (N7_1H.stepsOf_valid q w) hz).aemeasurable.congr (ae_stem hq hz)
  have h1 := null_inner hq (aem_contLine hq hw hz) hstem
  have h2 : NullMeasurableSet {h | Goes (arr q w z h) → Inr q h (contLine q w z h) (arr q w z h).stem} (w.field q) :=
    (congrArg (fun S => NullMeasurableSet S (w.field q)) (Set.ext fun h => imp_iff_not_or.symm)).mp ((null_goes hq hz).compl.union h1)
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine N43_5Fin.ae_of_fib (d := cod q w z) h2 ?_
  filter_upwards [fibres (w := w) hq hz, CondKernelAe.ae_ae_condExpKernel (m := observed (cod q w z)) hs] with h₀ F a
  by_cases hG : Goes (arr q w z h₀)
  · filter_upwards [inner_fib hq hw F hG, a] with h b c hGh
    exact b (c hGh)
  · filter_upwards [F.same] with h b h' using absurd (b.2.2.1 h') hG

/-- **`InnerStep`.** -/
theorem innerStep : N78_Mom.InnerStep := by
  intro p hp j z hz
  have hl := moving_legal hp j
  have h1 : ∀ᵐ h ∂(movingWord p j).field p.q, Goes (arr p.q (movingWord p j) z h) → (contLine p.q (movingWord p j) z h).Simple :=
    (N78_Msh.shapeStep p hp j z hz).mono fun h a hG => (a hG).1
  have h2 := inner_ae (w := movingWord p j) hp.1 hl hz h1
  have h3 := N78_Msh.stem_seed (w := movingWord p j) hp.1 hz
  filter_upwards [h3, h2] with h a b hG
  have c := b hG
  rw [a] at c
  exact c

end IGBlueprint.Lib.N78_Mir

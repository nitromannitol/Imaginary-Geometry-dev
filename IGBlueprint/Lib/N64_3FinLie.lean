import IGBlueprint.Lib.N64_3FinRoot
import IGBlueprint.Lib.N64_3FinCha
import IGBlueprint.Lib.N64_3FinFib
import IGBlueprint.Lib.N64_3FinMea

/-!
# Node 64.3: the root ray against the cut and the parent ray (`liesStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

theorem cell_half (d : Fusion) : Fusion.cell d ⊆ half := (connectedComponentIn_subset _ _).trans sdiff_subset

/-- **The two clauses.** -/
theorem liesStep : LiesStep := by
  intro R h35 h60 K w θ hK hw u hu
  obtain ⟨hk, -⟩ := flow_of hK
  have h6 : ∀ᵐ g ∂w.field K, exposedShore (fusedAt K w g u) (radialComparisons K w u) :=
    (h60 K w (fun _ => u) hK hw (by rintro _ ⟨_, rfl⟩; exact hu)).mono fun g hg => hg 0
  refine fibreStep h35 K w hK hw u hu (fun g => Good (dual K) (θ - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) ∧
    exposedShore (fusedAt K w g u) (radialComparisons K w u) ∧
      N51_1Fin.Tre.Ck u (Fusion.r (fusedAt K w g u)).W (Fusion.time (fusedAt K w g u))) _ ?_ (measStep h35 K w θ hK hw u hu) ?_
  · filter_upwards [parent_ae w θ hK hu, h6, N51_1Fin.Krn.tgt_ae h35 hK hw hu] with g a1 a2 a3 using ⟨a1, a2, a3.ck⟩
  rintro g₀ ⟨-, b2, b3⟩
  obtain ⟨c1, c2, -, c4, c5, c6, c7, c8, -⟩ := chartStep (fusedAt K w g₀ u) b3
  have hA := shoreStep (fusedAt K w g₀ u) _ (cell_half _) b2
  set s := Fusion.side (fusedAt K w g₀ u)
  set f := outChart (fusedAt K w g₀ u) with hf
  have hb := const_valid (s.rootHeight K + -(π * chi (dual K)))
  have e1 := root_ae hk.1 s (-(π * chi (dual K))) (localStep (dual K) (θ - π) _ (w.outerSteps K) Complex.I (-u⁻¹) f
    (outLift (fusedAt K w g₀ u)) hk hb I_H (neg_inv_H hu) c4 c5 c6 c7 c8)
  have e2 := root_ae hk.1 s (-(π * chi (dual K))) (ae_good (θ := θ - π) hk hb I_H)
  filter_upwards [e1, e2, landStep R K s θ hK _ hA] with U a1 a2 ⟨a3, a4, a5, a6⟩ g ⟨hpar, _, _⟩ hs hU
  obtain ⟨-, s2, s3, s4, s5, s6⟩ := hs
  -- the root ray of `g`
  have hr : rootRay (fusedAt K w g u) θ = rootArr K s θ U := by
    show rootArr K (Fusion.side (fusedAt K w g u)) θ (Fusion.unsigned (fusedAt K w g u)) = _
    rw [hU, ← s4]
  have hst : (rootArr K s θ U).stem = halfPath (dual K) (θ - π) (StepConstant (s.rootHeight K + -(π * chi (dual K)))) Complex.I
      (shift U (-(π * chi (dual K)))) := by
    refine angleStep (dual K) θ (θ - π) _ _ Complex.I _ _ hk I_H a6 a2 ?_
    show shift (shift U (-period (dual K))) _ = _
    rw [N25_2Pin.shift_shift, N25_2Pin.shift_shift]
    congr 1; unfold period; ring
  have hfin : ((rootArr K s θ U).stem.map (Fusion.chart (fusedAt K w g₀ u))).finish =
      Fusion.chart (fusedAt K w g₀ u) (realPt (rootArr K s θ U).x) := by
    rw [N6_4Fin.finish_map_on a5 c1, a3.1.2.2]
  have hin : Fusion.chart (fusedAt K w g₀ u) (realPt (rootArr K s θ U).x) ∈ half \ {(Fusion.past (fusedAt K w g₀ u)).finish} := not_not.1 a4
  obtain ⟨-, -, -, -, -, -, -, -, d9⟩ := chartStep (fusedAt K w g u) s2
  have hfield : shift U (-(π * chi (dual K))) =
      coordField hWin (localCoord f) (outLift (fusedAt K w g₀ u)) (chi (dual K)) (centeredOut (dual K) g) := by
    have h1 : outChart (fusedAt K w g u) = f := by rw [hf]; unfold outChart; rw [s5]
    rw [h1, ← s6, hU] at d9
    exact d9
  show _ ∈ half \ {_} ∧ ∃ i, _
  rw [hr, ← s5, ← s3]
  refine ⟨by rw [hfin]; exact hin, ?_⟩
  have hex : ((rootArr K s θ U).stem.map (Fusion.chart (fusedAt K w g₀ u))).map exchange = (rootArr K s θ U).stem.map f :=
    N17_2Chart.map_map (K := closure half) (L := univ) isClosed_closure.isCompact isCompact_univ a5 c1 (mapsTo_univ _ _)
      N17_2Rev.continuous_exchange.continuousOn
  rw [hex, hst]
  refine a1 _ hfield hpar ?_
  rw [← hst, a3.1.2.2]
  exact N17_2Raw.mapsTo_exchange_half hin.1

end IGBlueprint.Lib.N64_3Fin

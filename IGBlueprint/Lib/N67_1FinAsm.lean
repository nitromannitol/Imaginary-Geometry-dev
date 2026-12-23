import IGBlueprint.Lib.N67_1FinLaw
import IGBlueprint.Lib.N67_1FinOut
import IGBlueprint.Lib.N66_3FinUsdShp
import IGBlueprint.Lib.N60_1FinAsm

/-!
# Node 67.1: the assembly

`sheet_ae`: almost surely the geometric banks of a two-ended word have all properties of the record `Sheet`. `main`: 67.1 from the inputs.
The same field is seen in the two planes: the first plane has the word `w` and the field `g`, the second plane the word `w.complement K` and the field `exchangeSigned K g`
(43.3), and the rays are exchanged (`exch_paths`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Loaded exists_loaded)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N56_9Fin (Ban ban_of twoEnded_of)

export IGBlueprint.Lib.N56_9Fin (properShape fullLift)

variable {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {u : ℂ}

/-- **The banks of a two-ended word** have the properties of `Sheet`. -/
theorem sheet_ae (hi : N66_3Fin.Inp) (hS : N65_4Fin.StemStep) (hR : N65_4Fin.RideStep) (hL : LapRule') (h25 : N43_2Fin.R25.Repaired25_6)
    (hC : Carrier (dual K) C) (hK : narrow K) (hw : w.twoEnded K) (hu : u ∈ H) (hz : denseList hWin z) :
    ∀ᵐ g ∂w.field K, ∀ s : Side, Ban u (geometricBanks K w u g s) ∧ Sheet C K w z u g s (geometricBanks K w u g s) := by
  have hb := N51_3Fin.two_branching hK.1 hw
  filter_upwards [hi.banks_ae hK hb hu, hS K w u hK hb hu, hR K w u hK hb hu z hz, hL K hK C hC w hb u hu, rays_ae h25 hK hw hz,
    lift_miss hi.h35 hK hw hu] with g ⟨g1, g2⟩ g3 g4 g5 g6 g7 s
  have e : geometricBanks K w u g s = N65_4Fin.joined (fusedAt K w g u) s := congrFun g2 s
  have eX : (geometricBanks K w u g s).map (coverOut u) = N65_4Fin.parentArm (fusedAt K w g u) s := by rw [e]; rfl
  have b := ban_of g1 hu s
  have enc := g1.2.2.2.2.1
  have ord := enc.1
  have onX : (geometricBanks K w u g s).trace ⊆ (fullLift K w u g).trace := (N47_2Fin.pre_of_ordered ord).back s |>.1
  refine ⟨b, hu, (ord.1 s).1, b.start, b.finish, (N47_2Fin.walk_closed s).trans enc.2.2.1, ex_cont.comp_continuousOn b.cont, g6, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eX]; exact g4 s
  · rw [e]; exact fun t ht => (g5 s t ht).1
  · exact fun t ht => g7 _ (onX (run_trace _ ht))
  · rw [eX, e]; exact fun t ht t' ht' hp y hy => (g5 s t ht).2 t' ht' hp y hy
  · rw [eX, g3 s]
    show halfPath (dual K) (s.θ + π - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) = _
    rw [add_sub_cancel_right]

theorem compl_stopped (hw : w.twoEnded K) : (w.complement K).stoppedProfile K := by
  have h := N43_3Fin.compl_twoEnded hw
  exact ⟨h.1, fun e r hr => ⟨h.1.2 e r hr, h.2 e r hr⟩⟩

/-- **67.1 from its inputs.** -/
theorem main (hi : N66_3Fin.Inp) (hS : N65_4Fin.StemStep) (hR : N65_4Fin.RideStep) (hL : LapRule') (h25 : N43_2Fin.R25.Repaired25_6) : Statement := by
  intro K w u hK hw hu
  have hK0 : 0 < K := by linarith [hK.1]
  have hw2 := twoEnded_of hw
  have hw2' := N43_3Fin.compl_twoEnded hw2
  have hlaw := N43_3Fin.exchanged_law hK0 hw.1.1
  have hmeas : Measurable (exchangeSigned K) :=
    N18_1Fin.meas_neg.comp ((N43_3Fin.meas_exch (dual K)).comp N18_1Fin.meas_neg)
  refine ⟨compl_stopped hw2, ⟨hmeas.aemeasurable, hlaw⟩, ?_⟩
  obtain ⟨C, hC, G, Q, E, hCE⟩ := exists_loaded (N47_2Fin.dual_flowing hK.1).1
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  have hu' := inv_uh hu
  have h2 := sheet_ae hi hS hR hL h25 hC hK hw2' hu' (N56_9Fin.inv_dense hz)
  rw [← hlaw] at h2
  filter_upwards [sheet_ae hi hS hR hL h25 hC hK hw2 hu hz, ae_of_ae_map hmeas.aemeasurable h2, exch_paths hK.1 hw.1.1 fun i => hz.1 (mem_range_self i),
    exch_paths hK.1 hw.1.1 (z := fun _ => -u⁻¹) fun _ => hu'] with g g1 g2 g3 g4
  refine both_of_two hCE (fun s => (g1 s).1) (fun s => (g2 s).1) fun s => ⟨hK, hw.1.1, (g1 s).2, (g2 s.opp).2, fun i => g3 i s, ?_⟩
  have := g4 0 s
  unfold zex at this
  rwa [neg_inv_inv_c] at this

end IGBlueprint.Lib.N67_1Fin

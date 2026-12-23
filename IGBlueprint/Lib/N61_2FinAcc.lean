import IGBlueprint.Lib.N61_2FinAsm
import IGBlueprint.Lib.N61_2FinCha
import IGBlueprint.Lib.N51_1FinCel
import IGBlueprint.Lib.N51_1FinTreCod
import IGBlueprint.Lib.N60_1FinEnd

/-!
# Node 61.2: `AccessStep`

At the full fusion no original point is left on the boundary of the cell. So a landing on the original boundary is not a first visit
(`N60_1Fin.endStep`), and it is a landing at the access of a point which was visited before.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run toH)
open IGBlueprint.Lib.N47_2Fin (Whole clk Seen exists_seen)
open IGBlueprint.Lib.N35_2Fin (Good)

variable {K : ℝ} {w : Word} {u : ℂ} {r : Radial}

/-- The trace of the path in the half-plane. -/
theorem half_trace (hR : Whole r) (hu : u ∈ H) (t : ℝ≥0) : ((r.arc t).map (diskToHalf u)).trace = toH u '' r.trace t := by
  obtain ⟨σ, hσ⟩ := exists_seen (c := r.arc t) (Φ := diskToHalf u) (N59_2Fin.continuous_diskToHalf u hu).continuousOn (by
    rw [hR.arc_trace]
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
    rw [N51_1Fin.Tre.toH_inj hu h])
  rw [hσ.trace, hR.arc_trace, image_image]; rfl

/-- The path before its end. -/
theorem half_run (hR : Whole r) (hu : u ∈ H) {T : ℝ≥0} (hT : 0 < T) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃ v < T, ((r.arc T).map (diskToHalf u)).run s = toH u (r.tip v) := by
  obtain ⟨σ, hσ⟩ := exists_seen (c := r.arc T) (Φ := diskToHalf u) (N59_2Fin.continuous_diskToHalf u hu).continuousOn (by
    rw [hR.arc_trace]
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
    rw [N51_1Fin.Tre.toH_inj hu h])
  have hs' : s ∈ unitInterval := ⟨hs.1, hs.2.le⟩
  obtain ⟨x, hx, rfl⟩ := hσ.surj hs'
  have h0 : clk r T 0 = 0 := by
    unfold clk
    rw [projIcc_of_mem _ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ unitInterval)]
    exact congrArg Subtype.val (N4_3Rep.Phi_zero _ (hR.arc_ne hT))
  obtain ⟨y, hy, rfl⟩ : x ∈ clk r T '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one (N47_2Fin.continuous_clk T).continuousOn ?_
    rw [h0, hR.clk_one hT]; exact hx
  have hT' : (0 : ℝ) < T := hT
  have hy1 : y < 1 := by
    refine lt_of_le_of_ne hy.2 fun h => ?_
    have := hs.2
    rw [h, hR.clk_one hT, hσ.one] at this
    exact lt_irrefl _ this
  obtain ⟨v, hve⟩ : ∃ v : ℝ≥0, (v : ℝ) = y * T := ⟨⟨y * T, mul_nonneg hy.1 hT'.le⟩, rfl⟩
  have hv : v < T := by
    rw [← NNReal.coe_lt_coe, hve]
    nlinarith
  refine ⟨v, hv, ?_⟩
  rw [hσ.run _ hx]
  have h1 := hR.arc_run hT hv.le
  rw [hve, mul_div_cancel_right₀ _ hT'.ne'] at h1
  rw [h1]; rfl

/-- **`AccessStep`.** -/
theorem accessStep : AccessStep := by
  intro h35 K w u hK hw hu
  obtain ⟨ε, hε, hgood⟩ := good_ae h35 hK hw hu
  filter_upwards [hgood, N51_1Fin.Tre.cut_ae h35 hK hw hu] with g ⟨hR, hV, _, hG⟩ ⟨_, _, hC⟩
  set r := N33_1Rep.radialTarget K w u g with hr
  set T := r.firstFull (w.circular K u) with hTd
  have hT0 : 0 < T := hV.1
  have hW : Whole r := hR.whole
  refine ⟨fun hfr => ?_, fun t ht hf hh => ?_⟩
  · by_cases hp : toH u (r.tip T) = pole
    · exact ⟨0, hT0, fun t _ _ => Or.inl hp⟩
    obtain ⟨x, hx⟩ : ∃ x : ℝ, toH u (r.tip T) = realPt x := by
      rcases N17_2Far.frontier_half_cases hfr with h | ⟨x, h⟩
      · exact absurd h hp
      · exact ⟨x, h⟩
    have hvis : ∃ s < T, r.tip s = r.tip T := by
      by_contra hno
      push Not at hno
      set P := Fusion.past (fusedAt K w g u) with hPd
      have hP : P.trace ⊆ closure half := (N49_3Fin.cut_side hR.whole hR.gen hu T).2
      have hPf : P.finish = realPt x := by
        show (((r.arc T).map (diskToHalf u))).finish = _
        rw [show ((r.arc T).map (diskToHalf u)).finish = diskToHalf u (r.arc T).finish from
          N6_3Fin.map_finish_of (N59_2Fin.continuous_diskToHalf u hu) _, hW.arc_finish, ← hx]; rfl
      have hcell : P.atPoint u = toH u '' r.dom T := N51_1Fin.cell_eq (N51_1Fin.Good.tame hG) hR.gen hW hu T
      refine hC.no (N60_1Fin.endStep P x (P.atPoint u) hC.side hP ⟨pt u, N51_1Fin.Tre.atPoint_sub hC.mem, rfl⟩ ?_ hPf fun s hs h => ?_)
      · rw [hcell, ← hx]
        have h1 : r.tip T ∈ closure (r.dom T) := by
          have := hW.inv_mem_closure T (N47_2Fin.cis_mem (r.W T))
          rw [← hW.dom_eq, show r.inv T '' D = radialInv r.W T '' D from rfl, (hW.gen T).2.2.1.image_eq] at this
          exact this
        exact image_closure_subset_closure_image (N49_3Fin.continuous_toH hu) (mem_image_of_mem _ h1)
      · obtain ⟨v, hv, he⟩ := half_run hW hu hT0 hs
        refine hno v hv (N51_1Fin.Tre.toH_inj hu ?_)
        rw [hx, ← h]; exact he.symm
    obtain ⟨s, hs, he⟩ := hvis
    refine ⟨s, hs, fun t hst _ => Or.inr ⟨hfr, ?_⟩⟩
    rw [half_trace hW hu, ← he]
    exact mem_image_of_mem _ ⟨s, ⟨zero_le, hst.le⟩, rfl⟩
  · have hW' : Whole (r.rest t) := whole_rest hW hR.gen t
    rw [hW'.arc_finish] at hf ⊢
    obtain ⟨z, hz, he⟩ := hf
    obtain ⟨θ, rfl⟩ := N49_3Fin.exists_cis (mem_sphere_zero_iff_norm.1 hz)
    have h1 : r.tip T = r.inv t ((r.rest t).tip (T - t)) := by
      have h2 := RadSew.radialTip_add hR.gen.cont (s := t) (r := T - t) (hW.gen t).1 (hW'.gen (T - t)).1
      rw [add_tsub_cancel_of_le ht.le] at h2
      exact h2
    rw [← OnePoint.coe_injective he] at h1
    refine ⟨θ, he.symm, ?_⟩
    rw [← h1]; exact hh

end IGBlueprint.Lib.N61_2Fin

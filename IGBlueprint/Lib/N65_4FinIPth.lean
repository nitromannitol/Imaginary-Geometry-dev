import IGBlueprint.Lib.N65_4FinIJnt
import IGBlueprint.Lib.N57_2FinInD

/-!
# Node 65.4, `RideStep`: the bank and the radial path

`pathStep_of`: `PathStep`. Each point of the bank is a point of the path (the bank is below the lift of the path), it is not the target, and the path after the fusion is the
path of the next level in the chart of the cell (57.2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_3Fin (outChart)
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N57_2Fin (chart_root tip_rest rI fused_rest)

variable {d : Fusion}

theorem out_cts {u : ℂ} (hu : u ∈ H) : Continuous (toOut u) := N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u hu)

theorem tipOut_cts (hu : d.u ∈ H) (h : Whole (Fusion.r d)) : Continuous (tipOut d) :=
  (out_cts hu).comp (OnePoint.continuous_coe.comp h.tip_cont)

theorem tipOut_lim (hu : d.u ∈ H) (h : Whole (Fusion.r d)) : Tendsto (tipOut d) atTop (𝓝 (pt (-d.u⁻¹))) := by
  have h1 : toOut d.u (pt 0) = pt (-d.u⁻¹) := by
    rw [← out_seed hu]
    show toOut d.u (pt 0) = toOut d.u (coverDisk d.u (pt 0))
    rw [N57_2Fin.cov_zero]
  rw [← h1]
  exact ((out_cts hu).tendsto _).comp ((OnePoint.continuous_coe.tendsto (0 : ℂ)).comp h.lim)

/-- **The points of the bank are points of the path.** -/
theorem Facts.vis (h : Facts d) (hr : Whole (Fusion.r d)) (s : Side) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    (∃ t, tipOut d t = (parentArm d s).run T) ∧ (parentArm d s).run T ≠ pt (-d.u⁻¹) := by
  obtain ⟨φ, hφ, hφs⟩ := h.clock s
  have hk := pic_trk hφ hφs le_rfl one_pos le_rfl
  rw [hφ.zero, hφ.one] at hk
  obtain ⟨t, ht, rfl⟩ := hk.surjO hT
  obtain ⟨-, -, -, -, hsub⟩ := joined_bank h.pos h.glue h.rooted s
  have h0 := bank_ne h.pos h.glue h.rooted s t ⟨ht.1, ht.2.le⟩
  have hrun : (parentArm d s).run (φ t) = coverOut d.u ((joined d s).run t) := hφ.run t (Ioo_subset_Icc_self ht)
  obtain ⟨-, -, -, -, hc, he⟩ := h.glue.2.2.2.2.2.1
  have h1 : coverDisk d.u ((joined d s).run t) ∈ (Fusion.r d).path.trace := by
    rw [← he, N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl hc]
    exact ⟨_, hsub ⟨t, Ioo_subset_Icc_self ht, rfl⟩, rfl⟩
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked hr.cont_path
  rw [path_def, show (Curve.ofFun (pathF (Fusion.r d))).trace = _ from hκ.trace] at h1
  obtain ⟨x, -, e⟩ := h1
  have hne := N57_2Fin.cov_ne d.u h0
  rw [hrun]
  have key : ∃ v, pt ((Fusion.r d).tip v) = coverDisk d.u ((joined d s).run t) := by
    unfold pathF at e
    split_ifs at e with hx
    · exact ⟨_, e⟩
    · exact absurd e.symm hne
  obtain ⟨v, hv⟩ := key
  refine ⟨⟨v, congrArg (toOut d.u) hv⟩, fun e' => hne ?_⟩
  rw [← out_seed h.pos] at e'
  have h2 := N64_6Fin.out_injective h.pos (show toOut d.u (coverDisk d.u _) = toOut d.u (coverDisk d.u _) from e')
  rw [h2, N57_2Fin.cov_zero]

/-- **`PathStep`.** -/
theorem pathStep_of (hi : N66_3Fin.Inp) : PathStep := by
  intro K w u hK hw hu
  filter_upwards [facts_ae hi hK hw hu, fused_rest hi.h35 hK hw hu, N49_3Fin.runStep (N51_1Fin.diskLaw hi.h35) K w hK hw u hu] with g ⟨h, _⟩ ⟨F, h1⟩ hR
  set d := fusedAt K w g u
  have hW : Whole (Fusion.r d) := hR.whole
  refine ⟨tipOut_cts hu hW, tipOut_lim hu hW, fun s T hT => (h.vis hW s hT).1, fun s T hT => (h.vis hW s hT).2, fun t => ?_, fun s T hT hin => h.loc s hT hin⟩
  have e1 := tip_rest (d := d) hR F.cW F.gen h1 t
  have e2 := chart_root (d := d) (z := (rI K (Fusion.side d) (Fusion.unsigned d)).tip t) (N23_1Fin.tip_mem_closure F.cW (F.gen _))
  show exchange (diskToHalf d.u (pt ((Fusion.r d).tip (Fusion.time d + t)))) = exchange (Fusion.chart d (toOut Complex.I (pt ((Fusion.r (low d)).tip t))))
  rw [← e1, ← e2]
  congr 2
  show translate _ (exchange _) = exchange _
  exact congrFun (N42_1Fin.translate_zero) _

end IGBlueprint.Lib.N65_4Fin

import IGBlueprint.Lib.N49_1FinMov
import IGBlueprint.Lib.N36_2FinRadRd
import IGBlueprint.Lib.N35_2FinCls
import IGBlueprint.Lib.N36_2FinAsm

/-!
# Node 49.1: the law of the branch

From 35.3: `pair_law` (the branch with the disk field has the law of the word `cw (arg v) K`), hence `radial_law`,
`wholeStep` and `fineStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N36_2Fin.Rad (cw rcw circ_eq legal_cw live_cw sum_cw tc tc_eq)
open IGBlueprint.Lib.N35_2Fin (Good Cls exists_cls ae_good)

variable {K : ℝ} {v : ℂ}

theorem arg_mem' (hv : v ∈ H) : v.arg ∈ Ioo 0 π := N49_1Fin.arg_mem hv

theorem pair_law (h35 : Open35_3) (hK : 4 < K) (hv : v ∈ H) :
    HasLawOn (J K) (fun g => (RT K v g, diskTargetField K v g)) (diskK K 0 (tc K v.arg) (cw v.arg K)) := by
  have h := ((h35 K .bare hK (N36_2Fin.bare_branching hK) half (pt 0) pole id N17_2Close.stripChart_id).2.1 v hv).1.2.2.2.2.1
  rwa [circ_eq, tc_eq hv] at h

theorem measurable_RT (hK : 0 < K) (hv : v ∈ H) : Measurable (RT K v) :=
  (jointDisk_spec (b := 0) hK).1.comp (measurable_const.prodMk (N33_1Fin.measurable_diskTargetField K hv))

/-- What holds for almost every pair of the kernel holds for the branch with its field. -/
theorem of_pair (h35 : Open35_3) (hK : 4 < K) (hv : v ∈ H) {p : DiskPair → Prop}
    (h : ∀ᵐ x ∂diskK K 0 (tc K v.arg) (cw v.arg K), p x) : ∀ᵐ g ∂J K, p (RT K v g, diskTargetField K v g) := by
  have hl := pair_law h35 hK hv
  rw [← hl.2] at h
  exact ae_of_ae_map hl.1 h

theorem fst_law (hK : 4 < K) {α : ℝ} (hα : α ∈ Ioo 0 π) (C : ℝ) :
    (diskK K 0 C (cw α K)).map Prod.fst = radial K (0 / Real.sqrt K) (cw α K) :=
  ((N35_2Fin.diskK_spec K 0 C (by linarith)).2 _ (legal_cw hK hα).1).1.1

theorem radial_law (h35 : Open35_3) (hK : 4 < K) (hv : v ∈ H) :
    (J K).map (RT K v) = radial K (0 / Real.sqrt K) (cw v.arg K) := by
  have hl := pair_law h35 hK hv
  rw [← fst_law hK (arg_mem' hv) (tc K v.arg), ← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hl.1]
  rfl

/-- What holds for almost every radial path holds for the branch. -/
theorem of_radial (h35 : Open35_3) (hK : 4 < K) (hv : v ∈ H) {p : Radial → Prop}
    (h : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (cw v.arg K), p r) : ∀ᵐ g ∂J K, p (RT K v g) := by
  rw [← radial_law h35 hK hv] at h
  exact ae_of_ae_map (measurable_RT (by linarith) hv).aemeasurable h

/-- The branch solves the equations. -/
theorem good_ae (h35 : Open35_3) (hK : 4 < K) (hv : v ∈ H) : ∃ ε, 0 < ε ∧
    ∀ᵐ g ∂J K, Good (cw v.arg K) ε K (0 / Real.sqrt K) (RT K v g) ∧ (RT K v g).atCut (cw v.arg K) 0 = cw v.arg K := by
  obtain ⟨ε, h0, hc⟩ := exists_cls (legal_cw hK (arg_mem' hv))
  exact ⟨ε, h0, of_radial h35 hK hv (ae_good (by linarith) h0 hc)⟩

/-- The middle mark of the word. -/
def i1 (α K : ℝ) : (cw α K).Idx := ⟨1, by simp [cw]⟩

theorem gap_i1 (r : Radial) (α K : ℝ) : r.gap (cw α K) (i1 α K) = gp r := by
  funext t
  show r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = r.V 1 t - r.W t
  push_cast; ring

theorem fine_of_good {α ε μ : ℝ} {r : Radial} (hα : α = v.arg) (h : Good (cw α K) ε K μ r) (h0 : r.atCut (cw α K) 0 = cw α K) : Fine v r := by
  obtain ⟨B, hB, -, hr, hW⟩ := h.run
  have e0 : r.W 0 = 2 * α := congrArg CircleWord.w h0
  have e1 : r.V 1 0 = 2 * π := by
    have h1 := congrArg (fun a : CircleWord => (a.data.getD 1 (0, 0, 0)).1) h0
    rw [N36_2Fin.Rad.atCut_cw] at h1
    exact h1
  refine ⟨h.life, h.valid, h.contW, h.contV, by rw [e0, hα], fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [← gap_i1 r α K]; exact hr.mem _ t
  · rw [← gap_i1 r α K]; exact hr.nc _ t
  · have h1 := hr.eq (i1 α K) t
    have h2 := hW t
    have h3 : ∑ j, (cw α K).ρ j / 2 * cotInt (r.gap (cw α K) j) t = (∑ i, (cw α K).ρ i * cotInt (r.gap (cw α K) i) t) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3, gap_i1] at h1
    unfold gp at h1 ⊢
    linarith

theorem fineStep (h35 : Open35_3) : FineStep := fun K hK v hv => by
  obtain ⟨ε, -, h⟩ := good_ae h35 hK.1 hv
  exact h.mono fun g hg => fine_of_good rfl hg.1 hg.2

theorem wholeStep (h35 : Open35_3) : WholeStep := fun K hK v hv => by
  refine ⟨measurable_RT (by linarith [hK.1]) hv, ?_⟩
  filter_upwards [fineStep h35 K hK v hv, N36_2Fin.conv_ae h35 hK.1 hv] with g h1 h2
  exact ⟨h1.life, h1.valid, h2.2.2, h1.cW⟩

end IGBlueprint.Lib.N49_1Fin

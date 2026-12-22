import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_1_CarryTurn
import IGBlueprint.Lib.N25_1Positive

/-!
The report domain lies outside the record, and the traces of the two cut rays do not meet the
outside domain.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items

theorem report_geometry {U U' : Window} {z : Fin 2 → ℂ} {c : CutCode} {y : Fin 2 → Ray}
    {M : Fld U} {a : ℂ} {ρ : ℝ} (hUU : U' ≤ U)
    (hreg : ∀ i, Transfer.regular U (z i) (y i))
    (hn : ∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around U (z i)) (y i) (c i).2)
    (ht : cutReport U z c y M ∈ TipReports z c U' a) :
    reportDomain z c U' a ρ (cutReport U z c y M) ⊆
        points (Schedule.outside U z y (cuts U z c y)) ∧
      ∀ i, ∀ p ∈ (y i (c i).2).trace ((c i).1 : ℝ),
        p + z i ∉ points (Schedule.outside U z y (cuts U z c y)) := by
  set P : Fin 2 → Passage := fun i => Passage.ray U (z i) (y i) 0 0 with hP
  have hI : ∀ i, Iic ((c i).1 : ℝ) ⊆ (P i).I := fun i t htc => time_mem hreg hn i 0 0 htc
  have hseen : ∀ i, (cuts U z c y i).seen U z y
      = insert (z i) ((P i).pos '' Iic ((c i).1 : ℝ)) := by
    intro i
    have h0 : (cuts U z c y i).seen U z y
        = (Ray.front U (z i) (y i) ((c i).1 : ℝ)).finiteTrace := by
      show (Ray.front U (z i) (y i) (min ((c i).1 : ℝ)
        (Ray.endTime (around U (z i)) (y i) (c i).2))).finiteTrace = _
      rw [min_eq_left (hn i)]
    obtain ⟨hFc, hF⟩ := Transfer.front_read (hreg i) (k := 0) (θ := 0) (hI i self_mem_Iic)
    rw [h0, hF]
    unfold Curve.finiteTrace
    rw [N30_2Trace.trace_ofFun hFc]
    ext w
    constructor
    · rintro ⟨s, hs, he⟩
      dsimp only at he
      split_ifs at he with h
      · exact Or.inl (OnePoint.coe_injective he).symm
      · refine Or.inr ⟨_, ?_, OnePoint.coe_injective he⟩
        have := Real.log_nonpos hs.1 hs.2
        show _ + Real.log s ≤ _
        linarith
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨0, unitInterval.zero_mem, by simp⟩
      · refine ⟨Real.exp (r - ((c i).1 : ℝ)), ⟨(Real.exp_pos _).le, ?_⟩, ?_⟩
        · exact Real.exp_le_one_iff.2 (by have : r ≤ ((c i).1 : ℝ) := hr; linarith)
        · dsimp only
          rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]
  have hpast : ∀ i, past z c i (cutReport U z c y M) = (P i).earlier ((c i).1 : ℝ) := fun i =>
    past_cutReport hreg hn i 0 0
  have hsub : ∀ i, (cuts U z c y i).seen U z y ⊆ past z c i (cutReport U z c y M) := by
    intro i
    rw [hseen i, hpast i]
    rintro w (rfl | ⟨r, hr, rfl⟩)
    · exact anchor_mem_earlier hreg hn i 0 0 le_rfl
    · exact subset_closure (mem_image_of_mem _ ⟨hI i hr, hr⟩)
  constructor
  · have hclosed : ∀ i, IsClosed (past z c i (cutReport U z c y M)) := fun i => by
      rw [hpast i]; exact isClosed_closure
    have hX : closure (⋃ i, (cuts U z c y i).seen U z y)
        ⊆ past z c 0 (cutReport U z c y M) ∪ past z c 1 (cutReport U z c y M) := by
      refine closure_minimal (iUnion_subset fun i => ?_) ((hclosed 0).union (hclosed 1))
      fin_cases i
      · exact (hsub 0).trans subset_union_left
      · exact (hsub 1).trans subset_union_right
    intro w hw
    unfold reportDomain at hw
    rw [if_pos ht.1] at hw
    have hw' := connectedComponentIn_subset _ _ hw
    show w ∈ interior (points U \ Schedule.union U z y (cuts U z c y))
    refine mem_interior.2 ⟨points U \ closure (⋃ i, (cuts U z c y i).seen U z y),
      fun v hv => ⟨hv.1, fun h => hv.2 h.2⟩, U.isOpen.sdiff isClosed_closure, ?_, ?_⟩
    · exact hUU hw'.1
    · exact fun h => hw'.2 (hX h)
  · intro i p hp hA
    have hmem : p + z i ∈ (cuts U z c y i).seen U z y := by
      rw [hseen i]
      rcases hp with rfl | ⟨r, hr, rfl⟩
      · exact Or.inl (zero_add _)
      · exact Or.inr ⟨r, hr, pos_eq_eta hreg hn i 0 0 hr⟩
    exact N25_1.notMem_outside_of_seen (N25_1.outside_subset _ _ _ _ hA).1 hmem hA

end IGBlueprint.Lib.N27_3

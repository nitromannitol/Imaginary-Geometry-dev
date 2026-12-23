import IGBlueprint.Lib.N72_2FinWrd
import IGBlueprint.Lib.N47_2FinSpa

/-!
# Node 72.2: the arc between the two marks at the opening

`spanStep`: **`SpanStep`**. The argument of 47.2, for the marked word and with an angular drift: the drift is common to all
forces, so it does not enter their distances.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N35_2Fin IGBlueprint.Lib.N47_2Fin

/-- **`SpanStep`.** -/
theorem spanStep : SpanStep := by
  intro p hp hc
  have hpi := Real.pi_pos
  have hK0 : 0 < p.K := by linarith [hp.1]
  have hleg := marked_legal hp hc
  obtain ⟨ε, hε, hcl⟩ := exists_cls hleg
  refine ae_of_radial (Q := fun r => ∀ t, r.beforeFusion (markedWord p) t → r.untouched (markedWord p) t) hp ?_
  filter_upwards [ae_good (μ := drift p) hK0 hε hcl, N21_1Pair.ae_radialValidityEvent (μ := drift p) hK0 hleg.1] with r hr hv t ht
  have hA : N23_1Fin.AllGen r.W := N40_2Cor.allGen_of_event hr.1.life ⟨hr.1.contW, hr.1.contV⟩ hv
  obtain ⟨B, hB0, hBc, hrun, hWB⟩ := hr.1.run
  have hF := run_force hrun hWB
  set P := r.gap (markedWord p) (first p) with hPdef
  set Q := r.gap (markedWord p) (last p) with hQdef
  have hP0 : P 0 = 0 := (gap_start hr.2 hcl.sib _).trans gap_first
  have hQ0 : Q 0 = 2 * π := (gap_start hr.2 hcl.sib _).trans gap_last
  have hV0 : ∀ t, r.V 0 t = r.W t + P t := fun t => by
    show _ = r.W t + (r.V 0 t + (markedWord p).offset (first p) - r.W t)
    rw [offset_first]; ring
  have hVm : ∀ t, r.V ((markedWord p).data.length - 1) t = r.W t + Q t := fun t => by
    show _ = r.W t + (r.V (last p).val t + (markedWord p).offset (last p) - r.W t)
    have h2 : (markedWord p).data.length - 1 = (last p).val := by
      show (markedWord p).data.length - 1 = p.circular.data.length + 1
      rw [marked_len]; rfl
    rw [offset_last, show r.V ((markedWord p).data.length - 1) t = r.V (last p).val t from congrFun (congrArg r.V h2) t]; ring
  have hle : ∀ t, P t ≤ Q t := fun t => hrun.mono _ _ t (first_le _)
  have hanti : ∀ s t, s ≤ t → Q t - P t ≤ Q s - P s := fun s t hst => hrun.diff_anti (first_le _) hst
  -- the two forces stay apart
  have hlt : ∀ s ≤ t, P s < Q s := by
    by_contra! hno
    let S := {s : ℝ≥0 | s ≤ t ∧ Q s ≤ P s}
    have hSc : IsClosed S := isClosed_Iic.inter (isClosed_le (hF _).cont (hF _).cont)
    have hSn : S.Nonempty := by obtain ⟨s, h1, h2⟩ := hno; exact ⟨s, h1, h2⟩
    have hs := hSc.csInf_mem hSn (OrderBot.bddBelow S)
    set s := sInf S
    have he : P s = Q s := le_antisymm (hle s) hs.2
    have hs0 : s ≠ 0 := fun h => by
      rw [h, hP0, hQ0] at he; linarith
    have hall : ∀ i, r.gap (markedWord p) i s = P s := fun i =>
      le_antisymm ((hrun.mono i _ s (le_last i)).trans he.ge) (hrun.mono _ i s (first_le i))
    refine apart (hF _) (hF _) hle hanti (fun v hv => ?_) hs0 he ?_ ?_
    · by_contra! h
      exact absurd (csInf_le (OrderBot.bddBelow S) ⟨hv.le.trans hs.1, h⟩) (not_le_of_gt hv)
    · refine lt_of_le_of_ne ((hF _).mem s).1 fun h => ht s hs.1 (Or.inl fun i => ?_)
      exact (hall i).trans h.symm
    · refine lt_of_le_of_ne ((hF _).mem s).2 fun h => ht s hs.1 (Or.inr fun i => ?_)
      exact (hall i).trans h
  have hspan : r.spanAt (markedWord p) t = Ioo (r.W t + P t) (r.W t + Q t) := by unfold Radial.spanAt; rw [hV0, hVm]
  obtain ⟨h1, h2⟩ := span_ext hA (hF (first p)) (hF (last p)) t
  refine ⟨?_, fun ht0 => ?_, ?_, ?_⟩
  · rw [hspan]; exact nonempty_Ioo.2 (by linarith [hlt t le_rfl])
  · have h3 := hrun.decay (last p) (first p) (zero_le : 0 ≤ t)
    rw [hVm, hV0]
    change |Q t - P t| ≤ _ * |Q 0 - P 0| at h3
    rw [hP0, hQ0, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), NNReal.coe_zero, sub_zero] at h3
    have h4 : Real.exp (-(t : ℝ) / 2) < 1 := Real.exp_lt_one_iff.2 (by have : (0 : ℝ) < t := ht0; linarith)
    have h5 := le_abs_self (Q t - P t)
    show _ < 2 * π
    nlinarith
  · rw [hspan]; exact h1
  · rw [hspan]; exact h2

end IGBlueprint.Lib.N72_2Fin

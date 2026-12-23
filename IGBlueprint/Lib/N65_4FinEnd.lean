import IGBlueprint.Lib.N65_4FinDefs
import IGBlueprint.Lib.N65_3FinFit
import IGBlueprint.Lib.N63_7FinCur

/-!
# Node 65.4: the two ends of the banks (`EndStep`)

`joined_bank`: the bank in the cover starts at `0`, ends at the pole and lies in the closed half-plane. `out_joined`: the cover map is continuous on it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_3Fin (new_trk fits orient_orient upp_zero root_arm liftX rest)

variable {d : Fusion}

theorem out_pole {u : ℂ} (hu : u ∈ H) : coverOut u pole = pole := by
  show exchange (coverIn u pole) = _
  rw [N56_9Fin.coverIn_pole hu]; exact N17_2Ends.exchange_pt_zero

theorem out_seed {u : ℂ} (hu : u ∈ H) : coverOut u (pt 0) = pt (-u⁻¹) := by
  have h0 : u ≠ 0 := fun e => by rw [e] at hu; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hu)
  show exchange (diskToHalf u (coverDisk u (pt 0))) = _
  have h1 : coverDisk u (pt 0) = pt 0 := ite_eq_left rfl
  have h2 : diskToHalf u (pt 0) = pt u := by simp [diskToHalf, pt]
  rw [h1, h2, N33_1Fin.exchange_pt h0]

theorem joined_eq (d : Fusion) (s : Side) : joined d s = (newPart d ((Fusion.side d).orient s)).join (rest d ((Fusion.side d).orient s)) := rfl

/-- **The bank in the cover.** -/
theorem joined_bank (hu : d.u ∈ H) (h : glue d) (hR : Rooted d) (s : Side) : (joined d s).Simple ∧ (joined d s).start = pt 0 ∧
    (joined d s).finish = pole ∧ (joined d s).trace ⊆ closure half ∧ (joined d s).trace ⊆ (liftX d).trace := by
  obtain ⟨-, -, -, -, -, hL, -, hB, hC, -⟩ := id h
  have hf := fits hu h hR ((Fusion.side d).orient s)
  obtain ⟨χ, hχ, -⟩ := new_trk h hR ((Fusion.side d).orient s)
  refine ⟨(hB.1 s).1, ?_, (hB.1 s).2.2.trans hL.2.1, (N47_2Fin.walk_closed s).trans hC, ?_⟩
  · obtain ⟨θ, -, e, -⟩ := N60_4Fin.join_split (hf.fin.trans hf.start.symm)
    have h1 := N60_4Fin.part_start ((newPart d ((Fusion.side d).orient s)).join (rest d ((Fusion.side d).orient s))) 0 θ
    rw [e] at h1
    refine h1.symm.trans ?_
    rw [show (newPart d ((Fusion.side d).orient s)).start = _ from hχ.runL, show (rootedArm d _).run 0 = pt 0 from (root_arm hR _).2.1,
      upp_zero h]
  · refine Subset.trans ?_ hB.2.1
    cases s
    exacts [subset_union_left, subset_union_right]

theorem out_joined (hu : d.u ∈ H) (h : glue d) (hR : Rooted d) (s : Side) : ContinuousOn (coverOut d.u) (joined d s).trace := by
  have h1 : ContinuousOn (coverDisk d.u) (liftX d).trace := h.2.2.2.2.2.1.2.2.2.2.1
  exact (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf d.u hu)).comp_continuousOn (h1.mono (joined_bank hu h hR s).2.2.2.2)

/-- **The two ends of the banks.** -/
theorem endStep : EndStep := by
  intro d hu h hR s
  obtain ⟨-, h2, h3, h4, -⟩ := joined_bank hu h hR s
  obtain ⟨m1, m2, m3⟩ := N7_4Fin.map_facts' (out_joined hu h hR s)
  refine ⟨m1.trans ?_, m2.trans ?_, ?_⟩
  · rw [show (joined d s).run 0 = pt 0 from h2]; exact out_seed hu
  · rw [show (joined d s).run 1 = pole from h3]; exact out_pole hu
  · show ((joined d s).map (coverOut d.u)).trace ⊆ _
    rw [m3]
    rintro _ ⟨x, hx, rfl⟩
    exact N63_7Fin.cover_out hu (h4 hx)

end IGBlueprint.Lib.N65_4Fin

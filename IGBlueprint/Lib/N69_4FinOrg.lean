import IGBlueprint.Lib.N69_4FinSea
import IGBlueprint.Lib.N69_4FinGlu
import IGBlueprint.Lib.N47_4FinTog
import IGBlueprint.Lib.N68_1FinPul
import IGBlueprint.Lib.N57_2FinStm
import IGBlueprint.Lib.N57_2FinOcc

/-!
# Node 69.4: the banks start as the paths of the two extreme angles

`bank_origin`: the bank `s`, seen in the disk, starts as `origin (.extreme s)`. From the stem clause of 66.3 (`N56_9Fin.Used66_3`).
Also two facts on pending lists: `pend_suffix`, `pend_head`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (arcF arcF_trace arcF_ends arcF_map arcF_congr arc_clock run_arcF)
open IGBlueprint.Lib.N60_4Fin (run_cont)

local notation "I" => unitInterval

theorem pend_suffix {D : HitBook} (l : List (ℝ × HitName)) : ∀ B : Curve, pendingTests D l B <:+ l := by
  induction l with
  | nil => exact fun _ => List.suffix_rfl
  | cons i l ih =>
    intro B
    show (if B.run (B.firstTime (pt '' D.tests i.2)) ∈ pt '' D.tests i.2 then pendingTests D l (B.part (B.firstTime (pt '' D.tests i.2)) 1) else i::l) <:+ i::l
    split_ifs
    · exact (ih _).trans (List.suffix_cons i l)
    · exact List.suffix_rfl

/-- The first pending test does not contain the end. -/
theorem pend_head {D : HitBook} (l : List (ℝ × HitName)) : ∀ B : Curve, ∀ i l', pendingTests D l B = i::l' → B.finish ∉ pt '' D.tests i.2 := by
  induction l with
  | nil => intro B i l' h; cases h
  | cons j l ih =>
    intro B i l' h
    change (if B.run (B.firstTime (pt '' D.tests j.2)) ∈ pt '' D.tests j.2 then pendingTests D l (B.part (B.firstTime (pt '' D.tests j.2)) 1) else j::l) = i::l' at h
    split_ifs at h with h1
    · have h2 := ih _ i l' h
      rwa [N1_1J.part_finish] at h2
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact fun h2 => h1 (N47_4Fin.run_firstTime_mem (N47_4Fin.isClosed_test D j.2) ⟨zero_le_one, le_rfl⟩ h2).1

theorem bank_origin {B : Curve} {u : ℂ} (hu : u ∈ H) (h0 : B.start = pt 0) (hB : B.trace ⊆ closure half) (hs : B.Simple)
    (hc : ContinuousOn (coverDisk u) B.trace) {S : Curve} (hS : (B.map (coverOut u)).through (frontier half) = S) :
    (B.map (coverDisk u)).initialAgreement (S.map (roundOut u)) := by
  have hco : ContinuousOn (coverOut u) B.trace :=
    (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u hu)).comp_continuousOn hc
  have hm : ∀ t ∈ I, B.run t ∈ B.trace := fun t ht => ⟨t, ht, rfl⟩
  have g1 : ContinuousOn (coverOut u ∘ B.run) (Icc 0 1) := hco.comp (run_cont B).continuousOn hm
  have g2 : ContinuousOn (coverDisk u ∘ B.run) (Icc 0 1) := hc.comp (run_cont B).continuousOn hm
  have e1 : ∀ Φ : SphereMap, B.map Φ = arcF (Φ ∘ B.run) 0 1 := fun Φ => by unfold Curve.map arcF; congr 1; funext s; simp
  -- the time of the end of the stem, in the time of the bank
  set C := B.map (coverOut u) with hC
  set t := C.firstTime (frontier half) with ht
  have htI : t ∈ I := N4_1.firstTime_mem _ _
  obtain ⟨ρ, hρ⟩ := N62_7Fin.exists_clocked (F := coverOut u ∘ B.run) g1
  have hrun : ∀ s ∈ I, C.run (ρ s) = coverOut u (B.run s) := hρ.run
  obtain ⟨a, ha, hat⟩ := hρ.surj htI
  have ha0 : 0 < a := by
    refine ha.1.lt_of_ne fun h => ?_
    rw [← h, hρ.zero] at hat
    have h1 : C.run 0 = coverOut u (B.run 0) := by have := hrun 0 ⟨le_rfl, zero_le_one⟩; rwa [hρ.zero] at this
    have h2 : C.run 0 ∈ half := by rw [h1, show B.run 0 = pt 0 from h0]; exact N57_2Fin.out_zero_half hu
    by_cases h3 : ∃ s ∈ I, C.run s ∈ frontier half
    · obtain ⟨s, hs1, hs2⟩ := h3
      have h4 := (N47_4Fin.run_firstTime_mem isClosed_frontier hs1 hs2).1
      rw [← ht, ← hat] at h4
      rw [N1_1.isOpen_half.frontier_eq] at h4; exact h4.2 h2
    · have h4 : C.firstTime (frontier half) = 1 := by
        unfold Curve.firstTime
        rw [show {t ∈ I | C.run t ∈ frontier half} = ∅ from eq_empty_of_forall_notMem fun s hs => h3 ⟨s, hs.1, hs.2⟩]
        simp
      rw [← ht, ← hat] at h4; exact zero_ne_one h4
  have hSe : S = arcF (coverOut u ∘ B.run) 0 a := by
    rw [← hS]
    show C.part 0 t = _
    have h1 := N69_1Fin.arcF_part (G := coverOut u ∘ B.run) (a := 0) (c := 1) (κ := ρ) (by simpa [Function.comp_def] using hρ) le_rfl ha0.le ha.2
    rw [hρ.zero, hat, ← e1] at h1
    simpa using h1
  have hsub : Icc 0 a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ha.2
  have hSm : S.map (roundOut u) = arcF (coverDisk u ∘ B.run) 0 a := by
    have hE : EqOn (coverDisk u ∘ B.run) (roundOut u ∘ (coverOut u ∘ B.run)) (Icc 0 a) := fun s hs =>
      (N47_4Fin.out_back hu (N68_1Fin.dcl u (hB (hm s (hsub hs))))).symm
    rw [hSe, arcF_map ha0.le (g1.mono hsub) ((g2.mono hsub).congr hE.symm), arcF_congr ha0.le hE]
  refine ⟨S.map (roundOut u), ?_, ?_, ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩⟩
  · rw [hSm]
    refine ⟨coverDisk u (B.run 0), ?_, coverDisk u (B.run a), ?_, ?_⟩
    · rw [arcF_trace ha0.le (g2.mono hsub)]; exact ⟨0, ⟨le_rfl, ha0.le⟩, rfl⟩
    · rw [arcF_trace ha0.le (g2.mono hsub)]; exact ⟨a, ⟨ha0.le, le_rfl⟩, rfl⟩
    · rw [show B.run 0 = pt 0 from h0, N57_2Fin.cov_zero]
      refine (N57_2Fin.cov_ne u fun h => ?_).symm
      exact ha0.ne (hs ⟨le_rfl, zero_le_one⟩ ha ((show B.run 0 = pt 0 from h0).trans h.symm))
  · obtain ⟨μ, m0, m1, m2, -⟩ := arc_clock (G := coverDisk u ∘ B.run) zero_lt_one g2
    have h1 := m2 0 a le_rfl ha0.le ha.2
    have h2 := (m2 a 1 ha0.le ha.2 le_rfl).1
    rw [m0] at h1; rw [m1] at h2
    exact ⟨μ a, ⟨h1.1, h2⟩, by rw [e1, h1.2, hSm]⟩

end IGBlueprint.Lib.N69_4Fin

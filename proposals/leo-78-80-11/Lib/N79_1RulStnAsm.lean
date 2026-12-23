import IGBlueprint.Lib.N79_1RulStnMet
import IGBlueprint.Lib.N79_1RulStyAsm
import IGBlueprint.Lib.N79_1CovHlf

/-!
# Step 1b of 79.1: `StayStep` from the local calibration `CalNear`

The proof of `N79_1RulStyAsm`, with the rule at contacts from `meet_run`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulStn

open IGBlueprint IGBlueprint.Lib N79_1Rul N79_1RulOrd N79_1RulSty
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1Cross (ext value_pt pt_ne pt_value)
open IGBlueprint.Lib.N79_1RulBas (EdgeNear Fine)
open IGBlueprint.Lib.N79_1Pos (turn)

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window}

/-- **`StayStep`** from the local calibration of the lines and the lines of the edge in small windows. -/
theorem stayStep_of_run (hC : CalRun) (hCov : N79_1Cov.CoverHalf) (hMeet : N79_1RulHld.CopyMeetStep) (hBase : N79_1RulHld.CopyBaseStep) :
    N79_1RulMov.StayStep := by
  intro p hp hL I hI hs hm second
  have hM : 0 < I.modulus := hI.2.2.2.1
  set Q : Set ℝ := range fun x : ℤ × Bool => (if x.2 then I.force else I.driver) + fullTurn * x.1 with hQd
  have hQ : Q.Countable := countable_range _
  have hd := hp.2.1
  have hr := hp.2.2
  have hs1 : I.driver < I.force := by linarith [hs.1]
  have hs2 : I.force < I.driver + fullTurn := by linarith [hs.2]
  filter_upwards [N79_1RulHld.held_graph hI (hL I hI hs) (receiveStep I hI _), ae_restrict_of_ae (lines_long hI (hL I hI hs)),
    ae_restrict_of_ae (ae_all_iff.2 fun j : ℤ => ae_all_iff.2 fun s : Bool => meet_run hC j s (!s) p hp hL I hI hs),
    ae_restrict_of_ae (N79_1RulBas.ae_fine hp hI), ae_restrict_of_ae (N79_1RulBas.nearEdges_of hCov p hp hL I hI hs),
    ae_restrict_of_ae (ae_all_iff.2 fun s : Bool => N79_1Clo.ae_edges hCov hp hI s), ae_restrict_of_ae (N79_1RulMrk.markStep p hp hL I hI hs),
    ae_restrict_of_ae (ae_all_iff.2 fun s : Bool => line_off hp hI s hQ), ae_restrict_of_ae (hMeet p hp hL I hI hs), ae_restrict_of_ae (hBase p hp hL I hI hs)]
    with h gA hlong hmeet hfine hnear hedge hmark hoff h9 h10 L hL'
  obtain ⟨n, B, hn, hB, hf, h1, T, hT, e⟩ := hlong second L hL'
  have gB : Strand p I h second B := ⟨hB, _, hn, strand_of hM hB hn hf h1⟩
  obtain ⟨m, -, GB⟩ := gB.2
  set A := held second (I.experiment p h) with hA
  have GA := graph_of hM gA
  obtain ⟨m1, -, m3⟩ := hmark _ _ gA
  have mB : ∀ (i : ℤ) (e : Bool), pt (deck i (value (I.start e))) ∉ B.openTrace := by
    rintro i e ⟨t, ht, e1⟩
    exact hoff second B hB.1 hB.2.2.2.2 t ht _ ⟨(i, e), rfl⟩ (e1.trans (N79_1RulMrk.mark_eq I i e))
  have nB : EdgeNear p I h second B := fun t ht hst N hN =>
    N79_1Clo.near_base hM (hedge second) hB.1 hB.2.1 hB.2.2.2.1 hB.2.2.2.2 ht hst hN
  have hss : (!(!second)) = second := by cases second <;> rfl
  have G : ∀ (j : ℤ) (e : Side), 0 < -e.sign * ((deck j (value (I.start second))).im - (deck 0 (value (I.start (!second)))).im) →
      0 < e.sign * ((-turn p second - j * p.r) - -turn p (!second)) →
      ∀ t ≤ 1, deck j (ext B t) ∉ far e (deck 0 ∘ ext A) := fun j e a1 a2 t ht =>
    (guest_of hI gA gB (fun u hu v hv => by
      have := hmeet j (!second) A B (Or.inl gA) (by rw [hss]; exact Or.inr gB) u hu v hv
      rwa [hss] at this) hfine (hnear _ _ gA) nB m1 mB m3 a1 a2).closed ht
  have cp := N79_1RulHld.copy_pair hp hM gA (h9 _ _ gA) (h10 _ _ gA) m1 m3
  have hd0 : ∀ f : ℝ → ℂ, deck 0 ∘ f = f := fun f => funext fun t => deck_zero _
  -- the two sides
  have key : ∀ t ∈ Icc (0:ℝ) 1, ext B t ∈ closure (I.gap A second) := by
    intro t ht
    cases second
    · -- the held line is the second one
      have k1 := G 0 .right (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith) t ht.2
      have k2 := G 1 .left (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith) t ht.2
      rw [hd0] at k1 k2
      rw [deck_zero] at k1
      rw [show (1:ℤ) = -(-1) by norm_num, far_deck] at k2
      obtain ⟨c1, c2⟩ := cp.shift (j := -1) (X := (I.extendedLine A).translate (-1)) (Y := I.extendedLine A)
        (funext fun t => by show deck (-1) _ = deck (-1) (deck 0 _); rw [deck_zero]; rfl)
        (funext fun t => by show _ = deck (-1) (deck 1 _); rw [deck_deck, add_neg_cancel, deck_zero]; rfl)
      exact mem_gap (deck_proper GA.proper (j := -1) rfl) GA.proper rfl rfl c1 c2 k2 k1
    · have k1 := G 0 .left (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith) t ht.2
      have k2 := G (-1) .right (by rw [deck_im, deck_im, start_value, start_value]; simp [Side.sign]; linarith)
        (by simp [Side.sign, turn]; linarith) t ht.2
      rw [hd0] at k1 k2
      rw [deck_zero] at k1
      rw [far_deck] at k2
      obtain ⟨c1, c2⟩ := cp.shift (j := 0) (X := I.extendedLine A) (Y := (I.extendedLine A).translate 1)
        (funext fun t => by show _ = deck 0 (deck 0 _); rw [deck_zero, deck_zero]; rfl)
        (funext fun t => by show _ = deck 0 (deck 1 _); rw [deck_zero]; rfl)
      exact mem_gap GA.proper (deck_proper GA.proper (j := 1) rfl) rfl rfl c1 c2 k1 k2
  -- the traces
  intro x hx
  refine ⟨?_, (hL'.2.2.2.1 hx).symm.symm⟩
  rw [← e, N15_1.trace_part B le_rfl hT.1 hT.2] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hT.2⟩
  rw [← GB.pt_ext ht']
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, key t ht', rfl⟩

/-- **`StayStep` from the local calibration.** -/
theorem stayStep_of_near (h : N79_1RulCal.CalNear) : N79_1RulMov.StayStep :=
  stayStep_of_run (calRun_of_near h) N79_1Cov.coverHalf (copyMeetStep_of_near h) (N79_1RulBas.copyBaseStep_of N79_1Cov.coverHalf)

end IGBlueprint.Lib.N79_1RulStn

import IGBlueprint.Lib.N79_1RulWllGeo
import IGBlueprint.Lib.N79_1RulMovAsm

/-!
# Step 1b of 79.1, `WallStep` and `EnterPinch`: the assembly

`agreeStep_of : StopStep → TrackStep → PastStep → AgreeStep`: in each disk the rest of the moving line and the chord are initial pieces of each other.
From this follow `WallStep` and `EnterPinch`, and in the same way `EnterFirst`, `EnterStep`, `InnerStep` and `BankStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWll

open IGBlueprint N79_1Rul N79_1RulMov
open IGBlueprint.Lib.N79_1Pos (Common Further)

attribute [local instance] N22_1Fin.fldStd

/-- **One disk.** The rest of the line and the chord are simple and initial pieces of each other. -/
def AgreeStep : Prop := InDisks fun _ _ L G => L.Simple ∧ G.Simple ∧ Agree L G

/-- The lines of one field: one for each high level, and all are initial pieces of each other. -/
def Lines (p : PairParameters) (I : AnnularCut) (second : Bool) (h : Fld I.window) : Prop :=
  (∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ L, I.lineBefore p h second L ∧ ∃ w, L.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
  ∀ L M, I.lineBefore p h second L → I.lineBefore p h second M → L.Prefix M ∨ M.Prefix L

theorem lines_ae {p : PairParameters} (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) {I : AnnularCut} (hI : I.marked)
    (hs : I.separated) (second : Bool) : ∀ᵐ h ∂onHeld p I second, Lines p I second h := by
  obtain ⟨-, l2, -, l4, -, -⟩ := hL I hI hs
  have l2' : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ L, I.lineBefore p h second L ∧
      ∃ w, L.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1 / ((n : ℝ) + 1) < I.modulus
    · filter_upwards [l2 second n hn] with h ⟨L, h1, h2, _⟩ _
      exact ⟨L, h1, h2⟩
    · exact .of_forall fun h h' => absurd h' hn
  filter_upwards [ae_restrict_of_ae l2', ae_restrict_of_ae l4] with h h2 h4
  exact ⟨h2, h4 second⟩

/-- **Agreement in each disk.** -/
theorem agreeStep_of (hS : StopStep) (hT : TrackStep) (hP : PastStep) : AgreeStep := by
  intro p hp hL I hI hs hm second K hK
  have hprob : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin' : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have t1 := push (T := fun A => ∀ᵐ h ∂K A, Lines p I second h) hK.1
    (N8_1Fin.given_ae hK (p := fun z => Lines p I second z.2) (lines_ae hL hI hs second))
  filter_upwards [t1, hT p hp hL I hI hs hm second K hK, hP p hp hL I hI hs hm second K hK] with A a1 a2 a3 D hD a w g1 g2 g3
  have hQ : IsProbabilityMeasure (K A) := by
    have h1 : IsProbabilityMeasure ((K A).map (readDisk p I second D a)) := by
      rw [g3.2]; exact N7_1F.isProb_word p.q w
    exact Measure.isProbabilityMeasure_of_map g3.1
  have hdm : D.marked := (hD.elim (fun h => h.1) fun h => h.1).2.1
  have key : ∀ᵐ h ∂K A, ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ (X : HalfPath) (c : ℝ≥0∞), Tracks p I second D n h X c ∧
      (0 < c → ∃ u ∈ Ioc (0 : ℝ) 1, (c = ⊤ → u = 1) ∧ upTo X c = (graphPath p.q w (readDisk p I second D a h)).part 0 u) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1 / ((n : ℝ) + 1) < I.modulus
    · obtain ⟨X, c, h1, h2⟩ := a2 D hD a w g1 g2 g3 n hn
      obtain ⟨X', c', 𝒢, B, τ, W, k1, k2, k3⟩ := a3 D hD a w g1 g2 g3 n hn X c h1 h2
      have safe : ∀ᵐ h ∂K A, 0 < c' h → ∀ (s : Side) (r : ℝ), 0 ≤ r → realPt (s.sign * r) ∈ (upTo (X' h) (c' h)).trace → -2 < w.cum s r := by
        filter_upwards [h2, k2] with h b1 ⟨_, b2, b3⟩ hc s r hr hr'
        rw [b3] at hr'
        exact safe_of_tracks hp hI hD g2 (h1 h).1 b1 (pos_iff_ne_zero.2 fun h0 => hc.ne' (b2.1 h0)) s hr hr'
      filter_upwards [h2, k2, hS (K A) p.q w _ 𝒢 B τ X' c' W hp.1 g2.1 g3 k1 k3 safe] with h b1 ⟨b2, b3, b4⟩ b5 _
      refine ⟨X h, c h, b1, fun hc => ?_⟩
      obtain ⟨u, hu, e1, e2⟩ := b5 (pos_iff_ne_zero.2 fun h0 => hc.ne' (b3.2 h0))
      exact ⟨u, hu, fun h0 => e1 (b2.1 h0), by rw [← b4]; exact e2⟩
    · exact .of_forall fun h h' => absurd h' hn
  filter_upwards [a1, key, chord_facts hp hD g2 g3] with h b1 b2 b3 L hL1 hL2 hL3
  refine ⟨?_, b3.2.1, agree_field hI hdm b3.1 b1.1 b1.2 b2 hL1 hL2 hL3⟩
  have hf : D.first L ∈ Icc (0 : ℝ) 1 := N15_3G1Cut.firstTime_mem L {D.enter}
  have hlt : D.first L < 1 := lt_of_le_of_ne hf.2 fun h7 => hL3 (by
    have h8 := (N17_2Step.firstTime_spec hL2).2
    rw [← h8]; show L.run 1 = L.run (D.first L); rw [h7])
  exact N4_5B.simple_part hL1.1 hf.1 hlt le_rfl

/-- What holds in each disk for the pair of the line and the chord may be replaced by what follows from it. -/
theorem inDisks_mono {Q R : AnnularCut → Chamber → Curve → Curve → Prop} (h : InDisks Q) (hQR : ∀ I D L G, Q I D L G → R I D L G) : InDisks R := by
  intro p hp hL I hI hs hm second K hK
  filter_upwards [h p hp hL I hI hs hm second K hK] with A a1 D hD a w g1 g2 g3
  filter_upwards [a1 D hD a w g1 g2 g3] with h b1 L h1 h2 h3
  exact hQR _ _ _ _ (b1 L h1 h2 h3)

section
variable (h : AgreeStep)
include h

/-- **`WallStep` from the agreement.** -/
theorem wallStep_of_agree : WallStep := inDisks_mono h fun _ _ _ _ k _ _ _ _ hc _ _ => further_of_agree k.1 k.2.1 k.2.2 hc

theorem enterStep_of_agree : EnterStep := inDisks_mono h fun _ _ _ _ k => further_zero k.2.2

theorem innerStep_of_agree : InnerStep := inDisks_mono h fun _ _ _ _ k _ _ _ _ hc _ => further_of_agree k.1 k.2.1 k.2.2 hc

theorem bankStep_of_agree : BankStep := inDisks_mono h fun _ _ _ _ k _ _ _ _ hc _ => further_of_agree k.1 k.2.1 k.2.2 hc

theorem enterAt_of_agree (E : AnnularCut → Bool → Chamber → Prop) : InDisksAt E fun _ _ L G => Further L G 0 0 := by
  intro p hp hL I hI hs hm second K hK
  filter_upwards [enterStep_of_agree h p hp hL I hI hs hm second K hK] with A a1 D hD _ using a1 D hD

/-- **`EnterPinch` from the agreement.** -/
theorem enterPinch_of_agree : EnterPinch := enterAt_of_agree h _

theorem enterFirst_of_agree : EnterFirst := enterAt_of_agree h _

end

/-- **`WallStep` from its parts.** -/
theorem wallStep_of (hS : StopStep) (hT : TrackStep) (hP : PastStep) : WallStep := wallStep_of_agree (agreeStep_of hS hT hP)

/-- **`EnterPinch` from its parts.** -/
theorem enterPinch_of (hS : StopStep) (hT : TrackStep) (hP : PastStep) : EnterPinch := enterPinch_of_agree (agreeStep_of hS hT hP)

/-- **`MoveStep` with the parts in the disks put in.** The four steps in one disk all follow from the three parts. -/
theorem moveStep_of_track (hHold : HoldStep) (hS : StopStep) (hT : TrackStep) (hP : PastStep) (hStay : StayStep) (hPass : PassStep) : MoveStep :=
  let h := agreeStep_of hS hT hP
  moveStep_of hHold (enterStep_of_agree h) (innerStep_of_agree h) (wallStep_of_agree h) (bankStep_of_agree h) hStay hPass

end IGBlueprint.Lib.N79_1RulWll

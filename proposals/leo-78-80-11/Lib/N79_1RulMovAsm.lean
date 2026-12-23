import IGBlueprint.Lib.N79_1RulMovOne
import IGBlueprint.Lib.N79_1RulMovPst
import IGBlueprint.Lib.N79_1RulBay
import IGBlueprint.Lib.N79_1RulGau
import IGBlueprint.Lib.N8_1FinMart

/-!
# Step 1b of 79.1: `MoveStep` from its parts

`moveStep_of : HoldStep → EnterStep → InnerStep → WallStep → BankStep → StayStep → PassStep → MoveStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulMov

open IGBlueprint N79_1Rul
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)

attribute [local instance] N22_1Fin.fldStd

/-- The events for the field alone, with the held line `A`. -/
def Tame (p : PairParameters) (I : AnnularCut) (second : Bool) (z : Curve × Fld I.window) : Prop :=
  (∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ L, I.lineBefore p z.2 second L ∧ ∃ w, L.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
  (∀ L M, I.lineBefore p z.2 second L → I.lineBefore p z.2 second M → L.Prefix M ∨ M.Prefix L) ∧
  (∀ B C, I.graphAt p z.2 second B → I.graphAt p z.2 second C → B = C) ∧
  I.lineOrConst p z.2 second (moved second (I.experiment p z.2)) ∧
  ∀ L, I.lineBefore p z.2 second L → L.trace ⊆ lane I z.1 second

theorem tame_ae (hS : StayStep) {p : PairParameters} (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    {I : AnnularCut} (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) (second : Bool) :
    ∀ᵐ h ∂onHeld p I second, Tame p I second (held second (I.experiment p h), h) := by
  obtain ⟨⟨-, l1⟩, l2, -, l4, l5, -⟩ := hL I hI hs
  have l2' : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ L, I.lineBefore p h second L ∧
      ∃ w, L.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1 / ((n : ℝ) + 1) < I.modulus
    · filter_upwards [l2 second n hn] with h ⟨L, h1, h2, _⟩ _
      exact ⟨L, h1, h2⟩
    · exact .of_forall fun h h' => absurd h' hn
  filter_upwards [ae_restrict_of_ae l1, ae_restrict_of_ae l2', ae_restrict_of_ae l4, ae_restrict_of_ae l5, hS p hp hL I hI hs hm second]
    with h h1 h2 h4 h5 h6
  refine ⟨h2, h4 second, h5 second, ?_, h6⟩
  cases second
  · exact h1.1
  · exact h1.2

/-- **`MoveStep` from its parts.** -/
theorem moveStep_of (hHold : HoldStep) (hE : EnterStep) (hN : InnerStep) (hW : WallStep) (hB : BankStep) (hS : StayStep) (hP : PassStep) :
    MoveStep := by
  intro p hp hL I hI hs hm second K hK
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hprob : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin' : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have t1 := push (T := fun A => ∀ᵐ h ∂K A, Tame p I second (A, h)) hK.1
    (N8_1Fin.given_ae hK (p := Tame p I second) (tame_ae hS hp hL hI hs hm second))
  have t2 := push (T := fun A => (complete I A second).Countable) hK.1 ((hHold p hp hL I hI hs hm second).mono fun h h1 => h1.1)
  have t3 := push (T := fun A => ∀ D₀, IsLast I A second D₀ → pole ∉ closure D₀.U ∧ D₀.enter ∉ I.oneEdge ∧
    (∃ ρ < I.modulus, ∀ L, Walk I A second L → (∃ z : ℂ, L.finish = pt z ∧ ρ < z.re) →
      D₀.enter ∈ L.trace ∧
      (∀ D ∈ complete I A second, D.enter ∈ L.trace ∧ D.leave ∈ L.trace ∧ D.first L < D.last L ∧ D.last L ≤ D₀.first L) ∧
      ∀ D ∈ complete I A second, ∀ C ∈ complete I A second, D ≠ C → D.prior C L ∨ C.prior D L) ∧
    ∀ L M, Walk I A second L → Walk I A second M → L.finish = D₀.enter → M.finish = D₀.enter →
      (∀ D ∈ complete I A second, D.piece L = D.piece M) → L = M) hK.1 (hP p hp hL I hI hs hm second)
  filter_upwards [t1, t2, t3, hE p hp hL I hI hs hm second K hK, hN p hp hL I hI hs hm second K hK, hW p hp hL I hI hs hm second K hK,
    hB p hp hL I hI hs hm second K hK] with A a1 a2 a3 e1 e2 e3 e4 a w hw D₀ hD₀
  obtain ⟨b1, b2, ⟨ρ, hρ, b3⟩, b4⟩ := a3 D₀ hD₀
  have hcell : ∀ D, D ∈ complete I A second ∨ D = D₀ → D ∈ I.disks A second ∧ (D ∈ complete I A second ∨ IsLast I A second D) := fun D hD =>
    hD.elim (fun h1 => ⟨h1.1, Or.inl h1⟩) fun h1 => ⟨h1 ▸ hD₀.1, Or.inr (h1 ▸ hD₀)⟩
  have hcount : {D | D ∈ complete I A second ∨ D = D₀}.Countable := a2.union (countable_singleton D₀)
  have c1 : ∀ᵐ h ∂K A, ∀ D ∈ {D | D ∈ complete I A second ∨ D = D₀},
      ((graphPath p.q (w D) (readDisk p I second D (a D) h)).trace ⊆ closure half ∧ (chordIn p I second D (a D) (w D) h).Simple ∧
      (chordIn p I second D (a D) (w D) h).start = D.enter ∧ (chordIn p I second D (a D) (w D) h).trace ⊆ closure D.U ∧
      (D ∈ complete I A second → (chordIn p I second D (a D) (w D) h).finish = D.leave) ∧
      (IsLast I A second D → (chordIn p I second D (a D) (w D) h).finish ∈ I.oneEdge)) ∧
      ∀ L, I.lineBefore p h second L → D.enter ∈ L.trace → L.finish ≠ D.enter → Agree (onward D L) (chordIn p I second D (a D) (w D) h) := by
    refine (ae_ball_iff hcount).2 fun D hD => ?_
    obtain ⟨d1, d2⟩ := hcell D hD
    obtain ⟨g1, g2, g3⟩ := hw D d1
    filter_upwards [chord_facts hp d2 g2 g3, e1 D d2 _ _ g1 g2 g3, e2 D d2 _ _ g1 g2 g3, e3 D d2 _ _ g1 g2 g3, e4 D d2 _ _ g1 g2 g3]
      with h k0 k1 k2 k3 k4
    refine ⟨k0, fun L hL1 hL2 hL3 => agree_of k0.2.1 ?_ (k1 L hL1 hL2 hL3) (k2 L hL1 hL2 hL3) (k3 L hL1 hL2 hL3) (k4 L hL1 hL2 hL3)⟩
    have hf : D.first L ∈ Icc (0 : ℝ) 1 := N15_3G1Cut.firstTime_mem L {D.enter}
    unfold onward
    rw [N60_4Fin.part_tr L hf.1 hf.2 le_rfl]
    exact (image_mono (Icc_subset_Icc_left hf.1)).trans hL1.2.2.2.1
  have key : ∀ᵐ h ∂K A, ∃ B, moved second (I.experiment p h) = B ∧ I.graphAt p h second B ∧
      (∀ D ∈ complete I A second, ∀ C ∈ complete I A second, D ≠ C → D.prior C B ∨ C.prior D B) ∧
      (∀ D ∈ complete I A second, D.piece B = chordIn p I second D (a D) (w D) h) ∧
      B.after (B.through {D₀.enter}) = (chordIn p I second D₀ (a D₀) (w D₀) h).through I.oneEdge ∧
      (D₀.enter ≠ I.start second → Walk I A second (B.through {D₀.enter}) ∧ (B.through {D₀.enter}).finish = D₀.enter ∧
        ∀ D ∈ complete I A second, D.piece (B.through {D₀.enter}) = chordIn p I second D (a D) (w D) h) := by
    filter_upwards [a1, c1] with h ⟨h1, h2, h3, h4, h5⟩ h6
    have g : Good p I A second h D₀ fun D => chordIn p I second D (a D) (w D) h :=
      { lines := h1, nested := h2, stay := h5, agree := fun D hD => (h6 D hD).2, simple := fun D hD => (h6 D hD).1.2.1
        exit := fun D hD => (h6 D (Or.inl hD)).1.2.2.2.2.1 hD, start := (h6 D₀ (Or.inr rfl)).1.2.2.1
        trace := (h6 D₀ (Or.inr rfl)).1.2.2.2.1, finish := (h6 D₀ (Or.inr rfl)).1.2.2.2.2.2 hD₀ }
    obtain ⟨B, k1, k2⟩ := one hM hD₀ b1 b2 hρ b3 g
    refine ⟨B, ?_, k1, k2⟩
    rcases h4 with h4 | ⟨-, h4⟩
    · exact h3 _ _ h4 k1
    · exact absurd k1 (h4 B)
  refine ⟨key.mono fun h ⟨B, k0, k1, k2, k3, k4, _⟩ => ?_, ?_⟩
  · show (moved second (I.experiment p h)).finish ∈ I.oneEdge ∧ _
    rw [k0]
    exact ⟨k1.2.2.1, k2, k3, k4⟩
  have hc : Countable (complete I A second) := a2.to_subtype
  have hX : ∀ D : complete I A second, AEMeasurable (fun h => readDisk p I second D.1 (a D.1) h) (K A) := fun D => (hw D.1 D.2.1).2.2.1
  by_cases hst : D₀.enter = I.start second
  · refine ⟨aemeasurable_pi_iff.2 hX, fun _ => Curve.const D₀.enter, measurable_const, ?_⟩
    filter_upwards [key] with h ⟨B, k0, k1, _⟩
    rw [k0]
    have h1 : B.run 0 = D₀.enter := k1.2.1.trans hst.symm
    have h2 : B.firstTime {D₀.enter} = 0 := h1 ▸ first_eq k1.1 i0
    show _ = B.part 0 (B.firstTime {D₀.enter})
    rw [h2]
    refine N1_2.ofFun_congr fun s _ => ?_
    rw [sub_self, zero_mul, add_zero, h1]
  · refine recover (fun D : complete I A second => D.1) (measurable_walks hM A second D₀.enter)
      (fun L hL1 M hM1 h1 => b4 L M hL1.1 hM1.1 hL1.2 hM1.2 fun D hD => h1 ⟨D, hD⟩) hX
      (g := fun D f => mapK D.1.chart (graphPath p.q (w D.1) f)) (fun D => ?_) ?_ fun D => ?_
    · exact (measurable_mapK (chart_cont D.2.1.2.1)).comp (N15_6.fieldGraph_graphPath hp.1.1 (hw D.1 D.2.1).2.1.1.1).1
    · filter_upwards [key] with h ⟨B, k0, _, _, _, _, k5⟩
      rw [k0]; exact ⟨(k5 hst).1, (k5 hst).2.1⟩
    · filter_upwards [key, c1] with h ⟨B, k0, _, _, _, _, k5⟩ h6
      rw [k0, (k5 hst).2.2 D.1 D.2, mapK_of (h6 D.1 (Or.inl D.2)).1.1]; rfl

end IGBlueprint.Lib.N79_1RulMov

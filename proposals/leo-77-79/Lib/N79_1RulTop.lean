import IGBlueprint.Lib.N79_1RulFre
import IGBlueprint.Lib.N79_1RulBay
import IGBlueprint.Lib.N77_3FinSecond

/-!
# Node 79.1, step 1b: `crossing_rules` from its parts

`seen_of`: the big parts give `Seen` for almost every held line. `crossing_rules_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

attribute [local instance] N22_1Fin.fldStd

/-- The big parts give `Seen` for almost every held line. -/
theorem seen_of (hHo : HoldStep) (hLa : LawStep) (hLe : LevelStep) (hMo : MoveStep) (hOr : OrderStep) {p : PairParameters}
    (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) {I : AnnularCut} (hI : I.marked)
    (hs : I.separated) (hm : I.outer.matched p) (hP : IsProbabilityMeasure (I.gaussian p)) (second : Bool)
    {K : Curve → Measure (Fld I.window)} (hK : Version p I second K) :
    ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)), ∃ D₀ X w,
      Seen p I second A (K A) (fun h => moved second (I.experiment p h)) D₀ X w := by
  have hE : AEMeasurable (I.experiment p) (I.gaussian p) := (hL I hI hs).1.1
  have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hNe : Nonempty (Fld I.window) := ⟨0⟩
  have hEh : ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
      ∀ᵐ h ∂K A, held second (I.experiment p h) = A := by
    have h1 := N8_1Fin.given_ae hK (p := fun z => held second (I.experiment p z.2) = z.1) (.of_forall fun _ => rfl)
    exact push (T := fun A => ∀ᵐ h ∂K A, held second (I.experiment p h) = A) hK.1 h1
  have hEm : ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
      AEMeasurable (fun h => moved second (I.experiment p h)) (K A) := by
    have h1 := N8_1Fin.given_ae hK (p := fun z => hE.mk _ z.2 = I.experiment p z.2) (ae_restrict_of_ae (hE.ae_eq_mk.mono fun h h2 => h2.symm))
    have h2 := push (T := fun A => ∀ᵐ h ∂K A, hE.mk _ h = I.experiment p h) hK.1 h1
    filter_upwards [h2] with A h3
    exact ((measurable_moved second).comp hE.measurable_mk).aemeasurable.congr (h3.mono fun h h4 => by
      show moved second _ = _; rw [h4])
  have hOr' : ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)), ∀ᵐ h ∂K A,
      (moved second (I.experiment p h)).finish ∈ I.oneEdge → I.ordered (I.experiment p h) := by
    have h1 := N8_1Fin.given_ae hK (p := fun z => (moved second (I.experiment p z.2)).finish ∈ I.oneEdge → I.ordered (I.experiment p z.2))
      (hOr p hp hL I hI hs hm second)
    exact push (T := fun A => ∀ᵐ h ∂K A, (moved second (I.experiment p h)).finish ∈ I.oneEdge → I.ordered (I.experiment p h)) hK.1 h1
  have hHo' : ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)), (complete I A second).Countable ∧
      ∃ D, IsLast I A second D ∧ pole ∉ closure D.U ∧ D.enter ∉ I.oneEdge :=
    push (T := fun A => (complete I A second).Countable ∧ ∃ D, IsLast I A second D ∧ pole ∉ closure D.U ∧ D.enter ∉ I.oneEdge) hK.1
      (hHo p hp hL I hI hs hm second)
  filter_upwards [hEh, hEm, hOr', hHo', hLa p hp hL I hI hs hm second K hK, hLe p hp hL I hI hs hm second K hK,
    hMo p hp hL I hI hs hm second K hK, hK.2.2.2.1] with A a1 a2 a3 a4 a5 a6 a7 a8
  obtain ⟨b1, D₀, b2, b3, b4⟩ := a4
  -- a first choice of the arguments, then the right number of turns
  have c1 : ∀ D, ∃ a : ℂ → ℝ, D ∈ I.disks A second → Lift H (localCoord D.chart) a := fun D => by
    by_cases hD : D ∈ I.disks A second
    · obtain ⟨a, ha⟩ := exists_arg hD
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hD⟩
  choose a ha using c1
  obtain ⟨m, d1, -⟩ := a5 a ha
  have c2 : ∀ D, ∃ (k : ℤ) (w : Word), D ∈ I.disks A second → rightWord p I A second D w ∧
      Lift H (localCoord D.chart) (fun z => a D z + fullTurn*k) ∧
      HasLawOn (K A) (readDisk p I second D (fun z => a D z + fullTurn*k)) (w.field p.q) := fun D => by
    by_cases hD : D ∈ I.disks A second
    · obtain ⟨k, w, h1⟩ := a6 D hD (a D) (m D) (ha D hD) (d1 D hD).1 (d1 D hD).2
      exact ⟨k, w, fun _ => h1⟩
    · exact ⟨0, .bare, fun h => absurd h hD⟩
  choose k w hw using c2
  obtain ⟨-, -, d2⟩ := a5 (fun D z => a D z + fullTurn*k D) fun D hD => (hw D hD).2.1
  obtain ⟨e1, e2⟩ := a7 (fun D z => a D z + fullTurn*k D) w (fun D hD => ⟨(hw D hD).2.1, (hw D hD).1, (hw D hD).2.2⟩) D₀ b2
  refine ⟨D₀, fun D => readDisk p I second D (fun z => a D z + fullTurn*k D), w, ?_⟩
  exact
    { q := hp.1, marked := hI, prob := a8, meas := a2, count := b1, last := b2, bounded := b3, off := b4
      word := fun D hD => (hw D hD).1
      law := fun D hD => (hw D hD).2.2
      ind := d2 D₀ b2
      prior := e1.mono fun h h1 => h1.2.1
      piece := e1.mono fun h h1 => h1.2.2.1
      rest := e1.mono fun h h1 => h1.2.2.2
      past := e2
      order := by
        filter_upwards [a1, a3, e1] with h h1 h2 h3
        rw [← h1, pair_eq]; exact h2 h3.1 }

/-- **`crossing_rules` from its parts.** -/
theorem crossing_rules_of (hPos : PosStep) (hHo : HoldStep) (hLa : LawStep) (hLe : LevelStep) (hMo : MoveStep) (hOr : OrderStep)
    (hMa : MatchStep) (hAt : AtomStep) (hRe : ReceiveStep) (hGa : GaussStep) : type_of% @IGBlueprint.crossing_rules := by
  intro p hp hL I hI hs hm
  have hP := hGa p I hp hI
  have hE : AEMeasurable (I.experiment p) (I.gaussian p) := (hL I hI hs).1.1
  have key : ∀ second : Bool, IsProbabilityMeasure (I.selected p) ∧ (∀ᵐ x ∂I.selected p, I.crossing x) ∧
      Conditional (I.selected p) (held second) (moved second) (fun A => I.crossingKernel p A second) := fun second => by
    have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
    have hNe : Nonempty (Fld I.window) := ⟨0⟩
    have hEh : AEMeasurable (fun h => held second (I.experiment p h)) (onHeld p I second) :=
      (measurable_held second).comp_aemeasurable hE.restrict
    have hK := N77_3Fin.Sup.given_dist hEh (aemeasurable_id (μ := onHeld p I second))
    refine rules_side hRe hI second hP hE (hPos p hp hL I hI hs hm) hK (hOr p hp hL I hI hs hm second) ?_
    filter_upwards [seen_of hHo hLa hLe hMo hOr hp hL hI hs hm hP second hK] with A ⟨D₀, X, w, h1⟩
    exact h1.free hAt hMa
  obtain ⟨h1, h2, h3⟩ := key true
  exact ⟨h1, h2, h3, (key false).2.2⟩

end IGBlueprint.Lib.N79_1Rul

import IGBlueprint.Lib.N79_1RulAptCor
import IGBlueprint.Lib.N79_1RulFin
import IGBlueprint.Lib.N77_3FinSecond

/-!
# Step 1b of 79.1: `ApartStep`

`apartStep_of (hLa : LawStep) (hLe : LevelStep) (hMo : MoveStep) : ApartStep`. `MoveStep` speaks of words and laws in the disks. That these exist
is the content of `LawStep` and `LevelStep`, so they are needed too. `apartStep_of_launch` takes `LaunchStep` in place of the two.

For almost every held line there is a last disk with its exit inside the edge. The moving line lands at a point of the chord there. The landing points
of the held line and of its copies are the two corners of this disk, and the chord misses them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulApt

open IGBlueprint N79_1Rul N79_1RulOrd

attribute [local instance] N22_1Fin.fldStd

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool}

/-- What is known of almost every held line. -/
structure Ready (I : AnnularCut) (second : Bool) (A : Curve) : Prop where
  arm : N79_1RulHld.Arm A (if !second then I.force else I.driver) I.modulus (value A.finish).im
  tame : N79_1RulHld.Tame I A second
  lands : A.finish ∈ I.receive (!second)
  last : ∃ D, IsLast I A second D ∧ pole ∉ closure D.U ∧ D.enter ∉ I.oneEdge
  walls : ∀ D ∈ I.disks A second, ∀ a : ℂ → ℝ, Lift H (localCoord D.chart) a →
    ∃ (k : ℤ) (T : ℂ → ℂ → ℝ), Fits I A second D T (fun z => a z + fullTurn*k) ∧ N79_1Rul.Walls I A second D (fun z => a z + fullTurn*k)

theorem held_ae {p : PairParameters} (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) {I : AnnularCut} (hI : I.marked)
    (hs : I.separated) (hm : I.outer.matched p) (second : Bool) :
    ∀ᵐ h ∂onHeld p I second, Ready I second (held second (I.experiment p h)) := by
  have hE : NullMeasurableSet {h | (held second (I.experiment p h)).finish ∈ I.receive (!second)} (I.gaussian p) :=
    ((measurable_held second).comp_aemeasurable (hL I hI hs).1.1).nullMeasurableSet_preimage (N1_1.measurable_finish (receiveStep I hI (!second)))
  filter_upwards [ae_restrict_mem₀ hE, N79_1RulHld.held_graph hI (hL I hI hs) (receiveStep I hI _), N79_1.holdStep p hp hL I hI hs hm second,
    N79_1.levelWall p hp hL I hI hs hm second, N79_1RulNul.copyStep_of_meet N79_1.copyMeetStep p hp hL I hI hs hm second,
    N79_1RulHld.skipStep_of N79_1RulMrk.markStep N79_1RulMrk.skipSecondStep p hp hL I hI hs hm second] with h h1 h2 h3 h4 h5 h6
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h2
  exact ⟨N79_1RulHld.arm_of hI.2.2.2.1 a1 a2 a3 a4 a5, ⟨h5, h6⟩, h1, h3.2, h4⟩

/-- A last disk whose two corners are missed by the chord of every word of the rule. -/
theorem good_disk (hp : p.good) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) (R : Ready I second A) :
    ∃ D, IsLast I A second D ∧ pole ∉ closure D.U ∧ ∀ w, AnnularCut.terminalWord p second I A D w →
      ∀ᵐ L ∂chordal p.q w, L.trace ⊆ closure half → ∀ u ∈ L.trace, ∀ j : ℤ, D.chart u ≠ atInfinity (deck j) A.finish := by
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S, hY, hY'⟩ := exists_ends hs R.arm R.tame
  obtain ⟨D₀, hD₀, -, -⟩ := R.last
  obtain ⟨D, hD, hDm, y, hy, hl⟩ := exists_inner S hD₀ hD₀.1.2.1
  have hpole := (S.last_spec hD).2.1
  obtain ⟨a, ha⟩ := exists_arg hD.1
  obtain ⟨k, T, -, hW⟩ := R.walls D hD.1 a ha
  choose r hr hpl hbe using corner_at R.arm S hD hDm hy hl hW
  refine ⟨D, hD, hpole, fun w hw => ?_⟩
  have key : ∀ s : Side, ∀ᵐ L ∂chordal p.q w, realPt (s.sign * r s) ∉ L.trace := fun s =>
    N77_3Fin.Sup.ae_miss ⟨hp.1.1, hp.1.2.le⟩ hw.1 (hr s)
      (corner_crit hp hI hm R.lands hDm hpole hw (hr s) (hpl s) fun x hx => hbe s x hx.le)
  filter_upwards [key .left, key .right] with L h1 h2 hL u hu j hj
  have hj' : D.chart u = pt ((I.modulus : ℂ) + (((value A.finish).im + fullTurn * j : ℝ) : ℂ) * Complex.I) := by
    have h3 : atInfinity (deck j) A.finish = pt (deck j ((I.modulus : ℂ) + ((value A.finish).im : ℂ) * Complex.I)) :=
      congrArg (atInfinity (deck j)) R.arm.finish
    rw [hj, h3]
    refine congrArg pt ?_
    simp only [deck]
    push_cast
    ring
  obtain ⟨s, rfl⟩ := catch_corner S hY hY' hD hDm (r := r) (fun s => ⟨hpl s, hbe s _ le_rfl⟩) (hL hu) hj'
  cases s
  · exact h1 hu
  · exact h2 hu

/-- The end of the rest of a simple curve. -/
theorem rest_finish {B : Curve} (hB : B.Simple) (x : Set Sph) : (B.after (B.through x)).finish = B.finish := by
  rw [N14_1.after_through_simple hB, N1_1J.part_finish]; rfl

/-- The end of a curve read in a chart and stopped. -/
theorem stopped_finish {f : SphereMap} (hf : ContinuousOn f (closure half)) {L : Curve} (hL : L.trace ⊆ closure half) (E : Set Sph) :
    ∃ u ∈ L.trace, ((L.map f).through E).finish = f u := by
  have h1 : ((L.map f).through E).finish ∈ (L.map f).trace :=
    by
    rw [N77_3Fin.Sup.through_fin]
    exact ⟨_, N15_3G1Cut.firstTime_mem _ _, rfl⟩
  rw [N61_3Fin.map_trace (hf.mono hL)] at h1
  obtain ⟨u, hu, h2⟩ := h1
  exact ⟨u, hu, h2.symm⟩

/-- **For one held line** the moving line does not land at a copy of its end. -/
theorem apart_kernel (hLa : LawStep) (hLe : LevelStep) (hMo : MoveStep) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) (hP : IsProbabilityMeasure (I.gaussian p)) (second : Bool)
    {K : Curve → Measure (Fld I.window)} (hK : Version p I second K) :
    ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)), ∀ᵐ h ∂K A, ∀ j : ℤ,
      (moved second (I.experiment p h)).finish ≠ atInfinity (deck j) A.finish := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hNe : Nonempty (Fld I.window) := ⟨0⟩
  have hsim : ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)), ∀ᵐ h ∂K A,
      (moved second (I.experiment p h)).finish ∈ I.oneEdge → (moved second (I.experiment p h)).Simple := by
    have h0 : ∀ᵐ h ∂onHeld p I second, (moved second (I.experiment p h)).finish ∈ I.oneEdge → (moved second (I.experiment p h)).Simple := by
      filter_upwards [ae_restrict_of_ae (hL I hI hs).1.2] with h h1 h2
      cases second
      · exact (graph_of_land hM h1.1 h2).1
      · exact (graph_of_land hM h1.2 h2).1
    have h1 := N8_1Fin.given_ae hK
      (p := fun z => (moved second (I.experiment p z.2)).finish ∈ I.oneEdge → (moved second (I.experiment p z.2)).Simple) h0
    exact push (T := fun A => ∀ᵐ h ∂K A, (moved second (I.experiment p h)).finish ∈ I.oneEdge → (moved second (I.experiment p h)).Simple) hK.1 h1
  filter_upwards [push (T := Ready I second) hK.1 (held_ae hp hL hI hs hm second), hsim, hLa p hp hL I hI hs hm second K hK,
    hLe p hp hL I hI hs hm second K hK, hMo p hp hL I hI hs hm second K hK] with A R a3 a5 a6 a7
  obtain ⟨D₀, hD₀, hpole, hcor⟩ := good_disk hp hI hs hm R
  -- the arguments, with the right number of turns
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
  obtain ⟨e1, -⟩ := a7 (fun D z => a D z + fullTurn*k D) w (fun D hD => ⟨(hw D hD).2.1, (hw D hD).1, (hw D hD).2.2⟩) D₀ hD₀
  obtain ⟨g1, -, g3⟩ := hw D₀ hD₀.1
  have ho := g1.1.1
  have hq := hp.1.1
  -- the law of the chord in the last disk
  have hlaw : (K A).map (fun h => graphPath p.q (w D₀) (readDisk p I second D₀ (fun z => a D₀ z + fullTurn*k D₀) h)) = chordal p.q (w D₀) := by
    have hG := (N15_6.fieldGraph_graphPath hq ho).1
    rw [← law_graph hq ho, ← g3.2, AEMeasurable.map_map_of_aemeasurable hG.aemeasurable g3.1]
    rfl
  have hmeas : AEMeasurable (fun h => graphPath p.q (w D₀) (readDisk p I second D₀ (fun z => a D₀ z + fullTurn*k D₀) h)) (K A) :=
    (N15_6.fieldGraph_graphPath hq ho).1.comp_aemeasurable g3.1
  have h1 : ∀ᵐ L ∂chordal p.q (w D₀), L.trace ⊆ closure half ∧ ∀ u ∈ L.trace, ∀ j : ℤ, D₀.chart u ≠ atInfinity (deck j) A.finish := by
    filter_upwards [hcor _ (g1.2.2 hD₀), N3_2.ae_trace hq ho] with L h2 h3 using ⟨h3, h2 h3⟩
  rw [← hlaw] at h1
  filter_upwards [ae_of_ae_map hmeas h1, e1, a3] with h h2 h3 h4 j hj
  obtain ⟨u, hu, h5⟩ := stopped_finish (chart_cont hD₀.1.2.1) h2.1 I.oneEdge
  refine h2.2 u hu j ?_
  rw [← h5, ← hj, ← rest_finish (h4 h3.1) {D₀.enter}, h3.2.2.2]

/-- **`ApartStep`**: the moving line does not land where the held one did, also not at a translate. The words and the laws in the disks, which
`MoveStep` takes as given, come from `LawStep` and `LevelStep`. -/
theorem apartStep_of (hLa : LawStep) (hLe : LevelStep) (hMo : MoveStep) : ApartStep := by
  intro p hp hL I hI hs hm second
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hE : AEMeasurable (I.experiment p) (I.gaussian p) := (hL I hI hs).1.1
  have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hNe : Nonempty (Fld I.window) := ⟨0⟩
  have hEh : AEMeasurable (fun h => held second (I.experiment p h)) (onHeld p I second) :=
    (measurable_held second).comp_aemeasurable hE.restrict
  have hEr : AEMeasurable (I.experiment p) (onHeld p I second) := hE.restrict
  have hK : Version p I second _ := N77_3Fin.Sup.given_dist hEh (aemeasurable_id (μ := onHeld p I second))
  have h1 := ae_of_ae_map hEh (apart_kernel hLa hLe hMo hp hL hI hs hm hP second hK)
  have h2 := N8_1Fin.given_ae hK (p := fun z => hEr.mk _ z.2 = I.experiment p z.2) (hEr.ae_eq_mk.mono fun h h2 => h2.symm)
  have hset : MeasurableSet {z : Curve × Fld I.window | ∀ j : ℤ, (moved second (hEr.mk _ z.2)).finish ≠ atInfinity (deck j) z.1.finish} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun j => (measurableSet_eq_fun ?_ ?_).compl
    · exact N1_1.measurable_finish.comp ((measurable_moved second).comp (hEr.measurable_mk.comp measurable_snd))
    · exact (cont_deck j).measurable.comp (N1_1.measurable_finish.comp measurable_fst)
  have h3 := N8_1Fin.ae_of_given hK hset (by
    filter_upwards [h1, h2] with h h4 h5
    filter_upwards [h4, h5] with h' h6 h7 j
    show (moved second (hEr.mk _ h')).finish ≠ _
    rw [h7]; exact h6 j)
  filter_upwards [h3, hEr.ae_eq_mk, held_ae hp hL hI hs hm second] with h h4 h5 R
  intro x hx j hj
  refine h4 j ?_
  show (moved second (hEr.mk _ h)).finish = _
  rw [← h5]
  have e1 : ∀ {z : Sph}, z ∈ I.oneEdge → z = pt (value z) := by rintro _ ⟨z, -, rfl⟩; rfl
  rw [e1 (z := (moved second (I.experiment p h)).finish) hx, show value (moved second (I.experiment p h)).finish = _ from hj]
  show atInfinity (deck j) (pt (value (held second (I.experiment p h)).finish)) = _
  rw [← e1 R.lands.1]

/-- `ApartStep` from the open parts of `crossing_rules`. -/
theorem apartStep_of_launch (hL : N79_1Rul.Rai.LaunchStep) (hMo : MoveStep) : ApartStep :=
  apartStep_of (N79_1.lawStep hL) (N79_1.levelStep hL) hMo

end IGBlueprint.Lib.N79_1RulApt

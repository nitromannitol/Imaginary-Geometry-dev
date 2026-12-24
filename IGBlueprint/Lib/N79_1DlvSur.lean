import IGBlueprint.Lib.N79_1DlvKer
import IGBlueprint.Lib.N79_1RulDone

/-!
# Node 79.1, line 2 of a grown cut: what is known almost surely of one cut

`moves_ae`, `frame_ae`: `MoveStep`, `HoldStep`, `PassStep` for almost every line 1, with chosen arguments and words. `Sure`, `sure_ae`: the lines of almost every field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dlv

open IGBlueprint N79_1Rul
open IGBlueprint.Lib.N79_1RulMov (lane)

attribute [local instance] N22_1Fin.fldStd

variable {p : PairParameters} {I : AnnularCut}

theorem held_meas (hL : I.linesGiven p) : AEMeasurable (fun h => held true (I.experiment p h)) (onHeld p I true) :=
  (measurable_held true).comp_aemeasurable hL.1.1.restrict

theorem version_ex (hp : p.good) (hI : I.marked) (hL : I.linesGiven p) : ∃ K, Version p I true K := by
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin : IsFiniteMeasure (onHeld p I true) := by unfold onHeld; infer_instance
  have hNe : Nonempty (Fld I.window) := ⟨0⟩
  exact ⟨_, N77_3Fin.Sup.given_dist (held_meas hL) (aemeasurable_id (μ := onHeld p I true))⟩

/-- **`MoveStep` with chosen arguments and words.** -/
theorem moves_ae (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p)
    {K : Curve → Measure (Fld I.window)} (hK : Version p I true K) : ∀ᵐ B ∂lineLaw p I, Moves p I B (K B) := by
  have hLa := N79_1.lawStep N79_1Rul.Lau.launchStep
  have hLe := N79_1.levelStep N79_1Rul.Lau.launchStep
  have hMo := N79_1.moveStep N79_1RulWst.stopRun N79_1RulPst.pastRun
  filter_upwards [hLa p hp hL I hI hs hm true K hK, hLe p hp hL I hI hs hm true K hK, hMo p hp hL I hI hs hm true K hK] with A a5 a6 a7
  have c1 : ∀ D, ∃ a : ℂ → ℝ, D ∈ I.disks A true → Lift H (localCoord D.chart) a := fun D => by
    by_cases hD : D ∈ I.disks A true
    · obtain ⟨a, ha⟩ := exists_arg hD
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hD⟩
  choose a ha using c1
  obtain ⟨m, d1, -⟩ := a5 a ha
  have c2 : ∀ D, ∃ (k : ℤ) (w : Word), D ∈ I.disks A true → rightWord p I A true D w ∧
      Lift H (localCoord D.chart) (fun z => a D z + fullTurn*k) ∧
      HasLawOn (K A) (readDisk p I true D (fun z => a D z + fullTurn*k)) (w.field p.q) := fun D => by
    by_cases hD : D ∈ I.disks A true
    · obtain ⟨k, w, h1⟩ := a6 D hD (a D) (m D) (ha D hD) (d1 D hD).1 (d1 D hD).2
      exact ⟨k, w, fun _ => h1⟩
    · exact ⟨0, .bare, fun h => absurd h hD⟩
  choose k w hw using c2
  have h1 : ∀ D ∈ I.disks A true, Lift H (localCoord D.chart) (fun z => a D z + fullTurn*k D) ∧ rightWord p I A true D (w D) ∧
      HasLawOn (K A) (readDisk p I true D (fun z => a D z + fullTurn*k D)) ((w D).field p.q) := fun D hD => ⟨(hw D hD).2.1, (hw D hD).1, (hw D hD).2.2⟩
  refine ⟨fun D z => a D z + fullTurn*k D, w, h1, fun D₀ hD₀ => ?_⟩
  filter_upwards [(a7 _ w h1 D₀ hD₀).1] with h h2
  exact ⟨h2.1, h2.2.2.1, h2.2.2.2⟩

/-- **The disks of almost every line 1.** -/
theorem frame_ae (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    ∀ᵐ C ∂lineLaw p I, Frame I C := by
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin : IsFiniteMeasure (onHeld p I true) := by unfold onHeld; infer_instance
  refine push (T := Frame I) (held_meas (hL I hI hs)) ?_
  filter_upwards [N79_1.holdStep p hp hL I hI hs hm true, N79_1.passStep p hp hL I hI hs hm true] with h h1 h2
  obtain ⟨c, D, hD, -⟩ := h1
  exact ⟨c, D, hD, h2 D hD⟩

theorem received_iff {Q : Fld I.window → Prop} (hI : I.marked) (hL : I.linesGiven p) :
    (∀ᵐ h ∂onHeld p I true, Q h) ↔ ∀ᵐ h ∂I.gaussian p, (I.experiment p h).1.finish ∈ I.receive false → Q h :=
  ae_restrict_iff'₀ (((measurable_held true).comp_aemeasurable hL.1.1).nullMeasurableSet_preimage (N1_1.measurable_finish (receiveStep I hI (!true))))

/-- Line 2 lands where line 1 lands in its receiver. -/
theorem second_lands (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) : ∀ᵐ h ∂onHeld p I true, (I.experiment p h).2.finish ∈ I.oneEdge := by
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin : IsFiniteMeasure (onHeld p I true) := by unfold onHeld; infer_instance
  have hNe : Nonempty (Fld I.window) := ⟨0⟩
  obtain ⟨K, hK⟩ := version_ex hp hI (hL I hI hs)
  have hEr : AEMeasurable (I.experiment p) (onHeld p I true) := (hL I hI hs).1.1.restrict
  have h1 := ae_of_ae_map hK.1 (moves_ae hp hL hI hs hm hK)
  have h1' := ae_of_ae_map hK.1 (frame_ae hp hL hI hs hm)
  have h2 := N8_1Fin.given_ae hK (p := fun z => hEr.mk _ z.2 = I.experiment p z.2) (hEr.ae_eq_mk.mono fun h h2 => h2.symm)
  have he : MeasurableSet I.oneEdge := by
    have h3 := (edge_closed I).measurableSet.diff (measurableSet_singleton pole)
    convert h3 using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨Or.inr ⟨z, hz, rfl⟩, OnePoint.coe_ne_infty z⟩
    · rintro ⟨h4, h5⟩; exact h4.resolve_left h5
  have hset : MeasurableSet {z : Curve × Fld I.window | (hEr.mk _ z.2).2.finish ∈ I.oneEdge} :=
    (N1_1.measurable_finish.comp (measurable_snd.comp (hEr.measurable_mk.comp measurable_snd))) he
  have h3 := N8_1Fin.ae_of_given hK hset (by
    filter_upwards [h1, h1', h2] with h h4 h4' h5
    obtain ⟨-, D₀, hD₀, -⟩ := h4'
    obtain ⟨a, w, -, h6⟩ := h4
    filter_upwards [h6 D₀ hD₀, h5] with h' h7 h8
    show (hEr.mk _ h').2.finish ∈ _
    rw [h8]; exact h7.1)
  filter_upwards [h3, hEr.ae_eq_mk] with h h4 h5
  have h6 : (hEr.mk _ h).2.finish ∈ I.oneEdge := h4
  rwa [← h5] at h6

/-- The lines of one field, where line 1 lands in its receiver. -/
structure Lines (p : PairParameters) (I : AnnularCut) (h : Fld I.window) : Prop where
  one : I.graphAt p h false (I.experiment p h).1
  two : I.graphAt p h true (I.experiment p h).2
  ord : I.ordered (I.experiment p h)
  thin1 : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, (I.experiment p h).1.run r ∉ I.base
  thin2 : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, (I.experiment p h).2.run r ∉ I.base
  stay : ∀ L, I.lineBefore p h true L → L.trace ⊆ lane I (I.experiment p h).1 true
  uniq : ∀ s A B, I.graphAt p h s A → I.graphAt p h s B → A = B
  pre : ∀ s A G, I.lineBefore p h s A → I.graphAt p h s G → A.Prefix G

theorem lines_ae (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) : ∀ᵐ h ∂I.gaussian p, (I.experiment p h).1.finish ∈ I.receive false → Lines p I h := by
  have lI := hL I hI hs
  filter_upwards [lI.1.2, lI.2.2.1, lI.2.2.2.2.1, N79_1.orderedReceived p hp hL I ⟨hI, hs, hm⟩, N79_1RulMrk.markStep p hp hL I hI hs,
    (received_iff hI lI).1 (second_lands hp hL hI hs hm), (received_iff hI lI).1 (N79_1.stayStep p hp hL I hI hs hm true)] with h h1 h2 h3 h4 h5 h6 h7 hr
  have g1 := N79_1RulOrd.graph_of_land hI.2.2.2.1 h1.1 hr.1
  have g2 := N79_1RulOrd.graph_of_land hI.2.2.2.1 h1.2 (h6 hr)
  exact ⟨g1, g2, h4 _ _ g1 g2 (Or.inl hr), (h5 false _ g1).2.2, (h5 true _ g2).2.2, h7 hr, h3, h2⟩

end IGBlueprint.Lib.N79_1Dlv

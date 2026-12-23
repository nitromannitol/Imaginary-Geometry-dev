import IGBlueprint.Lib.N72_4FinFlaWrd
import IGBlueprint.Lib.N77_2FinMea
import IGBlueprint.Lib.N47_2FinWalFix

/-!
# Node 72.4, part 1 of `Merge` (`FlatStep`): almost every start at once

`Jg k h y g`: the line of the field `g` from `y`, seen from `y`, as a jointly measurable function. `Ag C D`: after a common point the two curves have the same rest.
`ae_pt`: for each fixed `y ≠ 0` the line from `y` is a sample in `U` and it agrees with the path from `0`. `fub`: Fubini for an event which is only null
measurable. `ae_all_pt`: almost surely this holds for almost every `y`. The event is null measurable since its complement is a projection of a Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg.Fla

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open IGBlueprint.Lib.N65_1Fin.ArmS (lw)
open IGBlueprint.Lib.N62_6Fin (Agrees Lk run_c)

variable {k h : ℝ}

/-- The line of the field `g` from `y`, seen from `y`. -/
def Jg (k h y : ℝ) (g : HField) : Curve := jointGraph ((k, fw h), moveField hWin (y:ℂ) 0 g)

/-- After a common point the two curves have the same rest. -/
def Ag (C D : Curve) : Prop := ∀ s ∈ Ico (0:ℝ) 1, ∀ r ∈ Ico (0:ℝ) 1, C.run s = D.run r → C.part s 1 = D.part r 1

/-- The line from `y` is a sample in `U`, and it agrees with the path from `0`. -/
def Pt (k h : ℝ) (U : TestFamily) (y : ℝ) (u : Curve × HField) : Prop :=
  (fw h, (Jg k h y u.2, moveField hWin (y:ℂ) 0 u.2)) ∈ U ∧ Ag u.1 ((Jg k h y u.2).map (translate (y:ℂ)))

theorem ag_of {C D : Curve} (hC : C.Simple) (hD : D.Simple) (h1 : C.run 1 = pole) (h2 : D.run 1 = pole) (hA : Agrees C D) : Ag C D := by
  intro s hs r hr e
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key : Lk C.run D.run s r 1 1 := by
    rcases hA s hs r hr e with ⟨t, ht, hL⟩ | ⟨t, ht, hL⟩
    · have : t = 1 := hD ⟨hr.1.trans ht.1, ht.2⟩ i1 (by rw [← hL.top, h1, h2])
      rwa [this] at hL
    · have : t = 1 := hC ⟨hs.1.trans ht.1, ht.2⟩ i1 (by rw [hL.top, h1, h2])
      rwa [this] at hL
  exact N6_5Fin.part_ext hC hD hs.1 hs.2 le_rfl hr.1 hr.2 le_rfl key.image e (h1.trans h2.symm)

/-- **The two rests in the form `Lk`.** -/
theorem Ag.lk {C D : Curve} (h : Ag C D) {s r : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hr : r ∈ Ico (0:ℝ) 1) (e : C.run s = D.run r) : Lk C.run D.run s r 1 1 := by
  have h1 := h s hs r hr e
  refine ⟨hs.2.le, hr.2.le, e, ?_, ?_⟩
  · rw [← N60_4Fin.part_finish C s 1, h1, N60_4Fin.part_finish]
  · rw [← N60_4Fin.part_tr C hs.1 hs.2.le le_rfl, h1, N60_4Fin.part_tr D hr.1 hr.2.le le_rfl]

/-- **One start.** -/
theorem ae_pt (hk : flowing k) (h1 : -2 < h) (h2 : h < 0) {U : TestFamily} (hU : MarkSet k U) {y : ℝ} (hy : y ≠ 0) : ∀ᵐ u ∂paired k (fw h), Pt k h U y u := by
  have hw := fw_legal h1 h2
  obtain ⟨hr, hp⟩ := lw_law hk h1 h2 y
  have hJ := N47_2Fin.Wal.jointGraph_spec
  set E : Set (Word × (Curve × HField)) := {p | p.2.1 = jointGraph ((k, fw h), p.2.2)} with hE
  have mE : MeasurableSet E := measurableSet_eq_fun measurable_snd.fst (hJ.1.comp (measurable_const.prodMk measurable_snd.snd))
  set F : Set (Word × (Curve × HField)) := {p | (fw h, p.2) ∈ U} with hF
  have mF : MeasurableSet F := (measurable_const.prodMk measurable_snd) hU.car.1
  set V : Set (Word × (Curve × HField)) := U ∩ ({p | p.1 ∈ ({lw k (fw h) y} : Set Word)}ᶜ ∪ (E ∩ F)) with hV
  have hVU : V ⊆ U := inter_subset_left
  have hVm : MarkSet k V := by
    refine ⟨⟨hU.car.1.inter ((measurable_fst (Lnd.word_sing _)).compl.union (mE.inter mF)), fun p hp => hU.car.2.1 p (hVU hp), fun w hw => ?_⟩,
      fun p hp => hU.good p (hVU hp), fun p hp q hq => hU.same p (hVU hp) q (hVU hq)⟩
    by_cases e : w = lw k (fw h) y
    · subst e
      have a1 := (hJ.2 k _ hk.1 (fw_legal h1 h2).1).2
      have a2 := hU.car.2.2 _ (N5_2.ready_of_legal (fw_legal h1 h2))
      rw [← hp] at a1 a2
      filter_upwards [hU.car.2.2 _ hw, a1, a2] with z b1 b2 b3 using ⟨b1, .inr ⟨b2.symm, b3⟩⟩
    · filter_upwards [hU.car.2.2 _ hw] with z b1 using ⟨b1, .inl e⟩
  filter_upwards [N65_1Fin.ArmS.ae_tie hk hVm hw (fw_Flat hk.1 hy) (fh_lt hk.1 h1 h2), ae_flatL hk h1 h2] with u ⟨β, a1, T⟩ a2
  obtain ⟨b1, b2⟩ := a1.2.resolve_left fun h => h rfl
  have e : β = Jg k h y u.2 := b1
  subst e
  refine ⟨b2, ag_of T.good.1 T.simple a2.1 ?_ T.agrees⟩
  have h3 := goes_end hk.1 (hU.good _ b2).1
  have h4 := N62_6Fin.start_map' (c := Jg k h y u.2) (F := translate (y:ℂ)) (N5_2.continuous_translate _).continuousOn
  have h5 : ((Jg k h y u.2).map (translate (y:ℂ))).run 1 = translate (y:ℂ) ((Jg k h y u.2).run 1) :=
    (N7_4Fin.map_facts' (c := Jg k h y u.2) (N5_2.continuous_translate _).continuousOn).2.1
  rw [h5, show (Jg k h y u.2).run 1 = pole from h3]; rfl

/-- **Fubini for a null measurable event.** -/
theorem fub {X : Type} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {Q : ℝ → X → Prop}
    (hQ : ∀ n : ℕ, NullMeasurableSet {z : X × ℝ | ¬ Q z.2 z.1} (P.prod (volume.restrict (Ioo (-(n:ℝ)) n)))) (h : ∀ᵐ y : ℝ, ∀ᵐ x ∂P, Q y x) :
    ∀ᵐ x ∂P, ∀ᵐ y : ℝ, Q y x := by
  have key : ∀ n : ℕ, ∀ᵐ x ∂P, ∀ᵐ y ∂volume.restrict (Ioo (-(n:ℝ)) n), Q y x := fun n => by
    obtain ⟨t, ht, htm, hte⟩ := (hQ n).exists_measurable_subset_ae_eq
    have h0 : P.prod (volume.restrict (Ioo (-(n:ℝ)) n)) t = 0 := by
      rw [Measure.prod_apply_symm htm, lintegral_eq_zero_iff (measurable_measure_prodMk_right htm)]
      filter_upwards [ae_restrict_of_ae h] with y hy
      exact measure_mono_null (fun x hx => ht hx) (ae_iff.1 hy)
    have h1 : ∀ᵐ z ∂P.prod (volume.restrict (Ioo (-(n:ℝ)) n)), Q z.2 z.1 := by
      rw [ae_iff, ← measure_congr hte]; exact h0
    exact Measure.ae_ae_of_ae_prod h1
  filter_upwards [ae_all_iff.2 key] with x hx
  have h2 : ∀ᵐ y : ℝ, ∀ n : ℕ, y ∈ Ioo (-(n:ℝ)) n → Q y x := ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_Ioo).1 (hx n)
  filter_upwards [h2] with y hy
  obtain ⟨n, hn⟩ := exists_nat_gt |y|
  exact hy n (abs_lt.1 hn)

theorem rest_meas : MeasurableSet {z : (Curve × Curve) × (ℝ × ℝ) | z.2.1 ∈ Ico (0:ℝ) 1 ∧ z.2.2 ∈ Ico (0:ℝ) 1 ∧ z.1.1.run z.2.1 = z.1.2.run z.2.2 ∧
    ¬ z.1.1.part z.2.1 1 = z.1.2.part z.2.2 1} := by
  have c1 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => z.1.1 := by fun_prop
  have c2 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => z.1.2 := by fun_prop
  have c3 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => z.2.1 := by fun_prop
  have c4 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => z.2.2 := by fun_prop
  refine (c3 measurableSet_Ico).inter ((c4 measurableSet_Ico).inter (MeasurableSet.inter ?_ (MeasurableSet.compl ?_)))
  · exact measurableSet_eq_fun (N77_2Fin.meas_runs.comp (c1.prodMk c3)) (N77_2Fin.meas_runs.comp (c2.prodMk c4))
  · exact measurableSet_eq_fun (CurveMeas.measurable_part.comp (c1.prodMk (c3.prodMk measurable_const)))
      (CurveMeas.measurable_part.comp (c2.prodMk (c4.prodMk measurable_const)))

abbrev Dat : Type := (Curve × HField) × ℝ

theorem ae_move (P : Measure Dat) [IsFiniteMeasure P] : AEMeasurable (fun z : Dat => moveField hWin (z.2:ℂ) 0 z.1.2) P :=
  N42_1Fin.meas_translate (Q := P) (y := fun z : Dat => z.2) (F := fun z : Dat => z.1.2) measurable_snd.aemeasurable measurable_fst.snd.aemeasurable

theorem ae_Jg (P : Measure Dat) [IsFiniteMeasure P] : AEMeasurable (fun z : Dat => Jg k h z.2 z.1.2) P :=
  N47_2Fin.Wal.jointGraph_spec.1.comp_aemeasurable (aemeasurable_const.prodMk (ae_move P))

/-- The translation of a curve, as a function of the pair. -/
def mt (x : ℂ × Curve) : Curve := x.2.map (translate x.1)

theorem mt_meas : Measurable mt := N39_2Fin.measurable_map_tr

theorem mt_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℂ × Curve} (hF : AEMeasurable F P) : AEMeasurable (fun ω => mt (F ω)) P :=
  mt_meas.comp_aemeasurable hF

theorem mt_eq {Ω : Type} {F : Ω → Curve} {y : Ω → ℂ} : (fun ω => mt (y ω, F ω)) = fun ω => (F ω).map (translate (y ω)) := rfl

theorem ae_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Curve} (hF : AEMeasurable F P) {y : Ω → ℂ} (hy : AEMeasurable y P) :
    AEMeasurable (fun ω => (F ω).map (translate (y ω))) P := by
  rw [← mt_eq]; exact mt_ae (F := fun ω => (y ω, F ω)) (hy.prodMk hF)

theorem ae_Dg (P : Measure Dat) [IsFiniteMeasure P] : AEMeasurable (fun z : Dat => (Jg k h z.2 z.1.2).map (translate (z.2:ℂ))) P :=
  ae_shift (F := fun z : Dat => Jg k h z.2 z.1.2) (y := fun z : Dat => (z.2:ℂ)) (ae_Jg P) (Complex.measurable_ofReal.comp measurable_snd).aemeasurable

theorem null_mem {U : TestFamily} (hU : MeasurableSet U) (P : Measure Dat) [IsFiniteMeasure P] :
    NullMeasurableSet {z : Dat | (fw h, (Jg k h z.2 z.1.2, moveField hWin (z.2:ℂ) 0 z.1.2)) ∈ U} P :=
  AEMeasurable.nullMeasurableSet_preimage (f := fun z : Dat => (fw h, (Jg k h z.2 z.1.2, moveField hWin (z.2:ℂ) 0 z.1.2)))
    (aemeasurable_const.prodMk ((ae_Jg P).prodMk (ae_move P))) hU

theorem ag_iff (C D : Curve) : ¬ Ag C D ↔ ∃ y : ℝ × ℝ, ((C, D), y) ∈ {z : (Curve × Curve) × (ℝ × ℝ) | z.2.1 ∈ Ico (0:ℝ) 1 ∧ z.2.2 ∈ Ico (0:ℝ) 1 ∧
    z.1.1.run z.2.1 = z.1.2.run z.2.2 ∧ ¬ z.1.1.part z.2.1 1 = z.1.2.part z.2.2 1} := by
  constructor
  · intro H
    unfold Ag at H
    push Not at H
    obtain ⟨s, hs, r, hr, e, e'⟩ := H
    exact ⟨(s, r), hs, hr, e, e'⟩
  · rintro ⟨⟨s, r⟩, hs, hr, e, e'⟩ H
    exact e' (H s hs r hr e)

theorem null_ag (P : Measure Dat) [IsFiniteMeasure P] : NullMeasurableSet {z : Dat | ¬ Ag z.1.1 ((Jg k h z.2 z.1.2).map (translate (z.2:ℂ)))} P := by
  have a := N65_1Fin.ArmS.pre_null (P := P) (F := fun z : Dat => (z.1.1, (Jg k h z.2 z.1.2).map (translate (z.2:ℂ))))
    (measurable_fst.fst.aemeasurable.prodMk (ae_Dg P)) rest_meas
  have e : {z : Dat | ¬ Ag z.1.1 ((Jg k h z.2 z.1.2).map (translate (z.2:ℂ)))} = _ := Set.ext fun z => ag_iff z.1.1 ((Jg k h z.2 z.1.2).map (translate (z.2:ℂ)))
  rw [e]; exact a

theorem pt_null {U : TestFamily} (hU : MeasurableSet U) (P : Measure Dat) [IsFiniteMeasure P] : NullMeasurableSet {z : Dat | ¬ Pt k h U z.2 z.1} P := by
  have e : {z : Dat | ¬ Pt k h U z.2 z.1} = {z : Dat | (fw h, (Jg k h z.2 z.1.2, moveField hWin (z.2:ℂ) 0 z.1.2)) ∈ U}ᶜ ∪
      {z : Dat | ¬ Ag z.1.1 ((Jg k h z.2 z.1.2).map (translate (z.2:ℂ)))} := Set.ext fun z => not_and_or
  rw [e]; exact (null_mem hU P).compl.union (null_ag P)

/-- **Almost surely for almost every start.** -/
theorem ae_all_pt (hk : flowing k) (h1 : -2 < h) (h2 : h < 0) {U : TestFamily} (hU : MarkSet k U) : ∀ᵐ u ∂paired k (fw h), ∀ᵐ y : ℝ, Pt k h U y u := by
  have hP : IsProbabilityMeasure (paired k (fw h)) := N4_1.isProbabilityMeasure_paired hk.1 (fw_legal h1 h2).1
  refine fub (fun n => pt_null hU.car.1 _) ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with y hy using ae_pt hk h1 h2 hU hy

end IGBlueprint.Lib.N72_4Fin.Mg.Fla

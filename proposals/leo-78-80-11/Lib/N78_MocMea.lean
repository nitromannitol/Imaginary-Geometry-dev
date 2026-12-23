import IGBlueprint.Lib.N78_MocFbs
import IGBlueprint.Lib.N43_5FinInB

/-!
# Node 78.1, the continuation: it is a measurable function of the field

`null_goes`: the event that the seed line is continued. `chord_ae`: the chord of the slit from the corner lies in the closed half-plane and starts at the
origin. `aem_contLine`: the continuation is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (fib)
open IGBlueprint.Lib.N62_5Fin
open IGBlueprint.Lib.N62_7Fin (Slit side trn)

variable {q : ℝ} {w : Word} {z : ℂ}

/-- The seed line lands at a real point which is not a mark. -/
def Hits (q : ℝ) (w : Word) (z : ℂ) : Set HField := {h | (arr q w z h).regularHit}
def GoesSet (q : ℝ) (w : Word) (z : ℂ) : Set HField := {h | Goes (arr q w z h)}

/-- The chord of the slit from the corner. -/
def chd (q : ℝ) (w : Word) (z : ℂ) (h : HField) : Curve := jointGraph ((q, contWord q w z h), contField q w z h)

theorem null_hits (hq : flowing q) (hz : z ∈ H) : NullMeasurableSet (Hits q w z) (w.field q) := by
  have h := null_hit (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
  rwa [N43_2Fin.law_stepsOf w] at h

theorem ae_stem (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, crv q 0 (N7_1H.stepsOf q w) z h = (arr q w z h).stem := by
  have h := ae_crv (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
  rwa [N43_2Fin.law_stepsOf w] at h

/-- **The data of the landing are measurable.** -/
theorem hit_data (hq : flowing q) (hz : z ∈ H) : AEMeasurable (fun h => (arr q w z h).record) ((w.field q).restrict (Hits q w z)) ∧
    AEMeasurable (fun h => (arr q w z h).unzipped) ((w.field q).restrict (Hits q w z)) ∧
    ∀ᵐ h ∂(w.field q).restrict (Hits q w z), Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam := by
  have hb := N7_1H.stepsOf_valid q w
  have hlaw := N43_2Fin.law_stepsOf (k := q) w
  obtain ⟨M, -, -, hC⟩ := ae_core (θ := 0) hq hb hz
  rw [hlaw] at hC
  have h1 : ∀ᵐ h ∂(w.field q).restrict (Hits q w z), crv q 0 (N7_1H.stepsOf q w) z h = (arr q w z h).stem ∧ Core (arr q w z h) (hvalue (M h)) :=
    (ae_restrict_iff'₀ (null_hits hq hz)).2 (by filter_upwards [ae_stem hq hz, hC] with h a b c using ⟨a, b c⟩)
  exact ⟨aem_rec_all hq hb hz (m := fun h => hvalue (M h)) h1, aem_unz hq hb hz (h1.mono fun h a => ⟨a.1, _, _, a.2.hyd⟩), h1.mono fun h a => a.2.slit⟩

/-- The test for a continuation, from the index and the landing point. -/
def tst (p : ℤ × ℝ) : Prop := trn p.1 = 0 ∧ 0 < (side p.1).sign * p.2

theorem meas_tst : MeasurableSet {p : ℤ × ℝ | tst p} := by
  have h0 : Measurable fun m : ℤ => (side m).sign := Measurable.of_discrete
  have h1 : Measurable fun p : ℤ × ℝ => (side p.1).sign * p.2 := (h0.comp measurable_fst).mul measurable_snd
  have h2 : Measurable trn := Measurable.of_discrete
  have h3 : MeasurableSet {p : ℤ × ℝ | trn p.1 = 0} := measurableSet_eq_fun (h2.comp measurable_fst) measurable_const
  exact h3.inter (measurableSet_lt measurable_const h1)

theorem goes_iff (a : Arrival) : Goes a ↔ tst (a.index, a.x) ∧ a.regularHit := by
  obtain ⟨e1, e2⟩ := side_trn (a := a) (m := a.index) rfl
  unfold Goes tst
  rw [e1, e2]; tauto

/-- **The event of a continuation is measurable** up to a null set. -/
theorem null_goes (hq : flowing q) (hz : z ∈ H) : NullMeasurableSet (GoesSet q w z) (w.field q) := by
  obtain ⟨hrec, -, -⟩ := hit_data (w := w) hq hz
  have hidx : AEMeasurable (fun h => (arr q w z h).index) ((w.field q).restrict (Hits q w z)) := (measurable_fst.comp measurable_snd).comp_aemeasurable hrec
  have hs : AEMeasurable (fun h => (arr q w z h).stem) ((w.field q).restrict (Hits q w z)) := measurable_fst.comp_aemeasurable hrec
  have hx : AEMeasurable (fun h => (arr q w z h).x) ((w.field q).restrict (Hits q w z)) :=
    N43_3Fin.measurable_re.comp_aemeasurable (N43_3Fin.measurable_finish.comp_aemeasurable hs)
  have h3 := (nullMeasurableSet_restrict (null_hits (w := w) hq hz)).1 ((hidx.prodMk hx).nullMeasurableSet_preimage meas_tst)
  have e : GoesSet q w z = (fun h => ((arr q w z h).index, (arr q w z h).x)) ⁻¹' {p : ℤ × ℝ | tst p} ∩ Hits q w z := Set.ext fun h => goes_iff _
  rw [e]; exact h3

theorem goes_sub : GoesSet q w z ⊆ Hits q w z := fun _ h => h.1

/-- The chord is measurable on the event of a continuation. -/
theorem goes_data (hq : flowing q) (hz : z ∈ H) : AEMeasurable (fun h => (arr q w z h).record) ((w.field q).restrict (GoesSet q w z)) ∧
    AEMeasurable (cor q w z) ((w.field q).restrict (GoesSet q w z)) ∧ AEMeasurable (chd q w z) ((w.field q).restrict (GoesSet q w z)) ∧
    ∀ᵐ h ∂(w.field q).restrict (GoesSet q w z), Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam := by
  obtain ⟨a1, a2, a3⟩ := hit_data (w := w) hq hz
  have hle : (w.field q).restrict (GoesSet q w z) ≤ (w.field q).restrict (Hits q w z) := Measure.restrict_mono goes_sub le_rfl
  have hS := hle.absolutelyContinuous.ae_le a3
  obtain ⟨b1, b2, b3⟩ := cont_meas (a1.mono_measure hle) (a2.mono_measure hle) hS
  exact ⟨a1.mono_measure hle, b1, N47_2Fin.Wal.jointGraph_spec.1.comp_aemeasurable ((aemeasurable_const.prodMk b2).prodMk b3), hS⟩

/-- **The chord in one fibre.** -/
theorem chord_fib (hq : flowing q) (hw : w.legal) {h₀ : HField} (F : Fibre q w z h₀) (hG : Goes (arr q w z h₀)) :
    ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, chd q w z h = graphPath q (contWord q w z h₀)
        (pullAdd hWin (Uy (arr q w z h₀).stem (cor q w z h₀)) (my q (arr q w z h₀).stem (cor q w z h₀)) h) ∧ Inn (chd q w z h) := by
  obtain ⟨S, hc, hl, hs⟩ := F.goes hG
  obtain ⟨r1, r2⟩ := corner_word hq hw S hG
  have hY := (Uy_conf S (cor q w z h₀)).meas_pull hc
  have h1 := N47_3Fin.graph_joint hq.1 r1.1
  have h2 := ae_inn hq r1 r2
  rw [← hl] at h1 h2
  filter_upwards [hs, ae_of_ae_map hY.aemeasurable h1, ae_of_ae_map hY.aemeasurable h2] with h ⟨_, a1, a2⟩ a3 a4
  have e : chd q w z h = graphPath q (contWord q w z h₀)
      (pullAdd hWin (Uy (arr q w z h₀).stem (cor q w z h₀)) (my q (arr q w z h₀).stem (cor q w z h₀)) h) := by
    unfold chd; rw [a1, a2, a3]
  exact ⟨e, e ▸ a4⟩

/-- **The chord starts at the origin and stays in the closed half-plane.** -/
theorem chord_ae (hq : flowing q) (hw : w.legal) (hz : z ∈ H) :
    ∀ᵐ h ∂w.field q, Goes (arr q w z h) → (chd q w z h).start = pt 0 ∧ (chd q w z h).trace ⊆ closure half := by
  have hQ : MeasurableSet {c : Curve | c.start = pt 0 ∧ c.trace ⊆ closure half} :=
    (N1_1.measurable_run 0 (measurableSet_singleton _)).inter N12_1Fin.measurableSet_sub
  have h1 := (nullMeasurableSet_restrict (null_goes (w := w) hq hz)).1 ((goes_data (w := w) hq hz).2.2.1.nullMeasurableSet_preimage hQ)
  have h2 : NullMeasurableSet {h | Goes (arr q w z h) → (chd q w z h).start = pt 0 ∧ (chd q w z h).trace ⊆ closure half} (w.field q) := by
    refine (congrArg (fun S => NullMeasurableSet S (w.field q)) (Set.ext fun h => ?_)).mp ((null_goes hq hz).compl.union h1)
    constructor
    · rintro (h | h)
      · exact fun h' => absurd h' h
      · exact fun _ => h.1
    · intro h'
      by_cases h3 : Goes (arr q w z h)
      · exact .inr ⟨h' h3, h3⟩
      · exact .inl h3
  refine N43_5Fin.ae_of_fib (d := cod q w z) h2 ?_
  filter_upwards [fibres (w := w) hq hz] with h₀ F
  by_cases hG : Goes (arr q w z h₀)
  · filter_upwards [chord_fib hq hw F hG] with h a _ using ⟨a.2.2.1, a.2.sub⟩
  · filter_upwards [F.same] with h a h' using absurd (a.2.2.1 h') hG

theorem contLine_eq {h : HField} (hG : Goes (arr q w z h)) :
    contLine q w z h = ((chd q w z h).map (translate ((cor q w z h : ℝ) : ℂ))).map (arr q w z h).stem.hydroChart := ite_eq_left hG

theorem contLine_const {h : HField} (hG : ¬ Goes (arr q w z h)) : contLine q w z h = Curve.const (arr q w z h).stem.finish := ite_eq_right hG

/-- **The continuation is measurable.** -/
theorem aem_contLine (hq : flowing q) (hw : w.legal) (hz : z ∈ H) : AEMeasurable (contLine q w z) (w.field q) := by
  have hG := null_goes (w := w) hq hz
  obtain ⟨d1, d2, d3, d4⟩ := goes_data (w := w) hq hz
  have hstem : AEMeasurable (fun h => (arr q w z h).stem) (w.field q) :=
    (meas_crv (θ := 0) hq (N7_1H.stepsOf_valid q w) hz).aemeasurable.congr (ae_stem hq hz)
  rw [← Measure.restrict_univ (μ := w.field q), ← union_compl_self (GoesSet q w z), aemeasurable_union_iff]
  constructor
  · -- the image of the chord
    obtain ⟨-, hpl⟩ := place_meas (k := q) (θ := 0) (b := N7_1H.stepsOf q w) (z := z) (h := fun g => g) d1 d4
    have hidx : AEMeasurable (fun h => (arr q w z h).index) ((w.field q).restrict (GoesSet q w z)) := (measurable_fst.comp measurable_snd).comp_aemeasurable d1
    have hpt : ∀ p ∈ closure half, AEMeasurable (fun h => Fy (arr q w z h).stem (cor q w z h) p) ((w.field q).restrict (GoesSet q w z)) := fun p hp => by
      have hp' : ∀ s : Side, s.toRight p ∈ closure half := fun s => by
        cases s
        · exact N3_2.mapsTo_mirror hp
        · exact hp
      have h1 := fun m : ℤ => hpl (side m) _ (hp' (side m))
      have h2 : ∀ᵐ h ∂(w.field q).restrict (GoesSet q w z), ∀ m : ℤ, _ := ae_all_iff.2 fun m => (h1 m).ae_eq_mk
      refine ⟨fun h => (h1 (hidx.mk _ h)).mk _ h, N62_7Fin.glue hidx.measurable_mk fun m => (h1 m).measurable_mk, ?_⟩
      filter_upwards [h2, hidx.ae_eq_mk] with h a b
      rw [← a (hidx.mk _ h), ← b]
      have e : (arr q w z h).chosen = side (arr q w z h).index := (side_trn rfl).1
      show (arr q w z h).stem.hydroChart (translate ((arr q w z h).port (arr q w z h).chosen : ℂ) p) = (arr q w z h).stem.hydroChart
        (translate ((arr q w z h).port (side (arr q w z h).index) : ℂ) ((side (arr q w z h).index).toRight ((side (arr q w z h).index).toRight p)))
      rw [N1_1.toRight_invol, e]
    have h3 := (ae_restrict_iff'₀ hG).2 (chord_ae hq hw hz)
    refine (N42_1Fin.aemeasurable_mapCurve (F := fun h => Fy (arr q w z h).stem (cor q w z h)) (d4.mono fun h S => Fy_cont S _) hpt d3
      (h3.mono fun h a => a.2)).congr ?_
    filter_upwards [ae_restrict_mem₀ hG, h3, d4] with h a b S
    rw [contLine_eq a, Fy_map S _ b.2]
  · refine ((CurveMeas.measurable_const_curve.comp N43_3Fin.measurable_finish).comp_aemeasurable (hstem.mono_measure Measure.restrict_le_self)).congr ?_
    filter_upwards [ae_restrict_mem₀ hG.compl] with h a
    exact (contLine_const a).symm

end IGBlueprint.Lib.N78_Moc

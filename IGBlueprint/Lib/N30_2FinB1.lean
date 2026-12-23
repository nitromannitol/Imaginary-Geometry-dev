import IGBlueprint.Lib.N30_2FinDefs
import IGBlueprint.Lib.N26_1FinLabel
import IGBlueprint.Lib.N26_1FinPas
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.N27_3K1Sched
import IGBlueprint.Lib.N27_3K1Bank

/-!
# Node 30.2, step B1: the stop of one request

On an exit law from `V` the time `stp o W` of an inner window `W` is a stop (`stp_stop`), one more
turn does not move it, and the index at the smaller of this time and the exit time of a second
inner window is a label (`stp_label`). The separator is passive for every good seed (`passive`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_2FinB1

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N30_2Fin

variable {U V W W₁ : Window} {p : Seed} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

/-- **The separator of an exit law is passive for every good seed.** -/
theorem passive (hp : p.good) (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ x ∂exitJoint p m V U, x.1.passiveTo (x.1.exitTime V) := by
  have hent : IsEntrance p (entrance p) := Classical.epsilon_spec (IGBlueprint.n21_2 p hp).2
  obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
  exact passive_of_existsExit hp hent.1.1 hV hO (N22_1Fin.existsExit p hp U m hU V O hV hO hVO)
    fun J J' h h' => ((N22_1Fin.n22_1_of p U m hp hU).1 V hV).1.unique h h'

/-- The exit time of an inner window is a stop. -/
theorem inner_stop (hJ : ExitPrescription p m V J) (hW : (0 : ℂ) ∈ points W)
    (hWV : points W ⊆ points V) : exitStop V J fun e => e.exitTime W := by
  have hprob := hJ.1.1
  refine ⟨⟨aemeasurable_exitTime (ae_ray hJ) W, fun t => ?_⟩, (ae_adm hJ).mono fun x hx =>
    exitTime_le hW hx.tendsto fun h => hx.leaves.1 (hWV h)⟩
  set C : Set PlaneRay := {e | e ∈ Good ∧ e.exitTime W ≤ t ∧ e.η (e.exitTime W) ∉ points W}
  have hC : MeasurableSet C := by
    have h1 : MeasurableSet {e : Good | e.1.exitTime W ≤ t ∧ e.1.η (e.1.exitTime W) ∉ points W} :=
      ((measurable_exitTime W) measurableSet_Iic).inter
        ((measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) measurable_rayη
          (measurable_exitTime W)) W.isOpen.measurableSet.compl)
    have h2 := measurableSet_good.subtype_image h1
    convert h2 using 1
    ext e
    constructor
    · rintro ⟨a, b⟩; exact ⟨⟨e, a⟩, b, rfl⟩
    · rintro ⟨e, b, rfl⟩; exact ⟨e.2, b⟩
  refine known_iff.2 ⟨C, hC, ae_map_fst (ae_good hJ) ?_⟩
  filter_upwards [ae_adm hJ] with x hx
  have hl := hx.leaves_sub hW hWV
  have hsp := SamePast.absolute x.1 t
  constructor
  · intro (h : x.1.exitTime W ≤ t)
    have h1 := exitTime_congr hsp hl h
    refine ⟨good_absolute hx.good t, by rw [h1]; exact h, ?_⟩
    rw [h1, ← hsp.η (mem_Iic.2 h)]
    exact hl.1
  · rintro ⟨-, h1, h2⟩
    exact (exitTime_le hW hx.tendsto h2).trans (min_le_left _ _)

theorem stp_le (o : Option ℝ) (W : Window) (e : PlaneRay) : stp o W e ≤ e.exitTime W := by
  cases o with
  | none => exact le_rfl
  | some q => exact min_le_right _ _

/-- **The time of one request is a stop.** -/
theorem stp_stop (hJ : ExitPrescription p m V J) (hW : (0 : ℂ) ∈ points W)
    (hWV : points W ⊆ points V) (o : Option ℝ) : exitStop V J (stp o W) := by
  have h := inner_stop hJ hW hWV
  cases o with
  | none => exact h
  | some q =>
    refine ⟨⟨aemeasurable_const.min h.1.1, fun t => ?_⟩, h.2.mono fun x hx => (min_le_right _ _).trans hx⟩
    by_cases hq : q ≤ t
    · have e : {e : PlaneRay | stp (some q) W e ≤ t} = univ :=
        eq_univ_of_forall fun e => (min_le_left _ _).trans hq
      rw [e]
      exact known_iff.2 ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => Iff.rfl⟩
    · have e : {e : PlaneRay | stp (some q) W e ≤ t} = {e | e.exitTime W ≤ t} := by
        ext e
        show min q _ ≤ t ↔ _ ≤ t
        rw [min_le_iff]
        exact or_iff_right hq
      rw [e]
      exact h.1.2 t

/-- One more turn does not move the time. -/
theorem stp_addIndex (o : Option ℝ) (W : Window) (e : PlaneRay) (n : ℤ) :
    stp o W (e.addIndex n) = stp o W e := rfl

/-- The index at the smaller of the time and the exit time of a second window. -/
def lab (o : Option ℝ) (W W₁ : Window) (e : PlaneRay) : ℤ := e.index (min (stp o W e) (e.exitTime W₁))

theorem lab_addIndex (o : Option ℝ) (W W₁ : Window) (e : PlaneRay) (n : ℤ) :
    lab o W W₁ (e.addIndex n) = lab o W W₁ e + n := index_addIndex e n _

/-- **The index of one request is a label.** -/
theorem stp_label (hJ : ExitPrescription p m V J) (hW : (0 : ℂ) ∈ points W)
    (hWV : points W ⊆ points V) (h1 : (0 : ℂ) ∈ points W₁) (h1V : points W₁ ⊆ points V)
    (o : Option ℝ) : Label V J (stp o W) (lab o W W₁) := by
  have hs := stp_stop hJ hW hWV o
  refine ⟨hs, fun n => ae_of_all _ fun _ => rfl,
    aemeasurable_index hJ (hs.1.1.min (aemeasurable_exitTime (ae_ray hJ) W₁)),
    fun n => ae_of_all _ fun x => lab_addIndex o W W₁ x.1 n, {e | Adm p V e}, ae_adm hJ,
    fun e he e' he' n hT hp => ?_⟩
  have key : min (stp o W e') (e'.exitTime W₁) = min (stp o W e) (e.exitTime W₁) := by
    rw [← hT]
    by_cases hc : e.exitTime W₁ ≤ stp o W e
    · rw [exitTime_congr (a := e.addIndex n) hp (he.leaves_sub h1 h1V) hc]; rfl
    · have hc' : ¬ e'.exitTime W₁ ≤ stp o W e := fun h => by
        have h2 := exitTime_congr hp.symm (he'.leaves_sub h1 h1V) h
        exact hc (by rw [show e.exitTime W₁ = e'.exitTime W₁ from h2]; exact h)
      rw [min_eq_left (not_le.1 hc).le, min_eq_left (not_le.1 hc').le]
  show e'.index (min (stp o W e') (e'.exitTime W₁)) = e.index (min (stp o W e) (e.exitTime W₁)) + n
  rw [key, ← index_addIndex]
  exact (index_congr (hp.U (mem_Iic.2 (min_le_left _ _)))).symm

end IGBlueprint.Lib.N30_2FinB1

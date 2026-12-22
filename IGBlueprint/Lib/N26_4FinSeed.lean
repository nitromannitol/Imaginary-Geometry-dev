import IGBlueprint.Lib.N26_4FinCond
import IGBlueprint.Lib.N25_1FinZero
import IGBlueprint.Lib.RMkStop

/-!
# Node 26.4: the seed germ and the extra request

`trivial_germ`: the germ of a zero-boundary field at the deterministic seed is trivial.
`select_zero`: a report which is given exactly on the label zero determines the label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_4Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem points_punctured : points punctured = D \ {0} :=
  (Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq

theorem points_dWin : points dWin = D := Metric.isOpen_ball.interior_eq

theorem wall_punctured : points dWin \ points punctured = {0} := by
  rw [points_punctured, points_dWin]
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨h1, h3⟩
  · rintro rfl
    exact ⟨Metric.mem_ball_self one_pos, fun h => h.2 rfl⟩

/-- **The germ at the deterministic seed is trivial.** -/
theorem trivial_germ {m : ℂ → ℝ} {h : Ω → Fld dWin} (hU : Greenian dWin)
    (hm : Harmonic (points dWin) m) (hh : GFF P h m) :
    TrivialAt P (germ (.proper dWin m) P h (fun _ => ()) fun _ => punctured) := by
  intro S hS
  refine seed_proper hU hm hh (finite_singleton (0 : ℂ)) fun n => ?_
  obtain ⟨S₁, hS₁, hSS⟩ := hS
  have h1 : MeasurableSet[readSigma P fun x => ((), germPatch (.proper dWin m) (h x) punctured n)]
      S₁ := (iInf_le (fun n => readSigma P fun x =>
        ((), germPatch (.proper dWin m) (h x) punctured n)) n) _ hS₁
  obtain ⟨-, B, hB, hSB⟩ := N22_1Fin.mem_readSigma.1 h1
  let O := seedWin dWin {0} n
  let c : Fld O → Unit × Patch := fun g => ((), ⟨O, g⟩)
  have hc : Measurable c := measurable_const.prodMk (N30_2PatchReplay.measurable_patch_mk O)
  refine ⟨(fun x => (Background.proper dWin m).gauge.localize O (h x)) ⁻¹' (c ⁻¹' B),
    ⟨c ⁻¹' B, hc hB, rfl⟩, ?_⟩
  filter_upwards [hSS, hSB] with x h3 h4
  refine (h3.trans h4).trans ?_
  have e : grid dWin ((Background.proper dWin m).wall punctured) n = O := by
    show grid dWin (points dWin \ points punctured) n = O
    rw [wall_punctured, grid_eq]; rfl
  have key : ∀ O' : Window, O' = O → ((((),
      (⟨O', (Background.proper dWin m).gauge.localize O' (h x)⟩ : Patch)) : Unit × Patch) ∈ B ↔
      c ((Background.proper dWin m).gauge.localize O (h x)) ∈ B) := by
    rintro _ rfl; exact Iff.rfl
  exact key _ e

theorem meas_none {α : Type} [MeasurableSpace α] : MeasurableSet {o : Option α | o ≠ none} := by
  have h : MeasurableSet ({none} : Set (Option α)) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  exact h.compl

/-- **The request selects the label zero.** -/
theorem select_zero {C A : Type} [MeasurableSpace C] [MeasurableSpace A] {Z : Ω → C} {N : Ω → ℤ}
    {o : Ω → A} (hZ : AEMeasurable Z P) (hN : AEMeasurable N P) (ho : AEMeasurable o P) :
    Conditional P (fun x => (Z x, if N x = 0 then some (o x) else none)) N
      (fun z μ => z.2 ≠ none → μ = Measure.dirac 0) := by
  set F : Ω → C × Option A := fun x => (Z x, if N x = 0 then some (o x) else none) with hFdef
  have hF : AEMeasurable F P := by
    refine hZ.prodMk ⟨fun x => if hN.mk N x = 0 then some (ho.mk o x) else none, ?_, ?_⟩
    · exact Measurable.ite (hN.measurable_mk (measurableSet_singleton 0))
        (RMk.measurable_some' ho.measurable_mk) measurable_const
    · filter_upwards [hN.ae_eq_mk, ho.ae_eq_mk] with x h1 h2
      rw [← h1, ← h2]
  refine ⟨condDistrib N F P, given_condDistrib hF hN, ?_⟩
  have h1 : ∀ᵐ s ∂P.map fun x => (F x, N x), s.1.2 ≠ none → s.2 = 0 := by
    have hms : MeasurableSet {s : (C × Option A) × ℤ | s.1.2 ≠ none → s.2 = 0} := by
      have h2 : MeasurableSet {s : (C × Option A) × ℤ | s.1.2 ≠ none} :=
        meas_none.preimage (measurable_snd.comp measurable_fst)
      have h3 : MeasurableSet {s : (C × Option A) × ℤ | s.2 = 0} :=
        (measurableSet_singleton 0).preimage measurable_snd
      have h4 : {s : (C × Option A) × ℤ | s.1.2 ≠ none → s.2 = 0} =
          {s | s.1.2 ≠ none}ᶜ ∪ {s | s.2 = 0} := by
        ext s; exact imp_iff_not_or
      rw [h4]; exact h2.compl.union h3
    rw [ae_map_iff (hF.prodMk hN) hms]
    refine ae_of_all _ fun x hx => ?_
    by_contra hn
    exact hx (ite_eq_right hn)
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  rw [← compProd_map_condDistrib hF hN] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with z hz hne
  have h2 : (condDistrib N F P z).map id = (condDistrib N F P z).map fun _ => (0 : ℤ) :=
    Measure.map_congr (hz.mono fun n hn => hn hne)
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at h2
  exact h2

end IGBlueprint.Lib.N26_4Fin

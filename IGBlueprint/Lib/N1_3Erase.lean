import IGBlueprint.Lib.N1_3Target
import IGBlueprint.Lib.N1_3M2
import IGBlueprint.Lib.N1_3

/-! Removing the passive coordinate from a stage while preserving its
driver and its curve. On the exceptional noncontinuous inputs retain the old
coordinate, so the recorded continuity bit is unchanged. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N1_3
open IGBlueprint N1_1

def erasePassive (a : Stage) : Stage where
  W := a.W
  V := if Continuous a.W ∧ ∀ s i, Continuous (a.V s i) then fun _ _ _ => 0 else a.V
  life := a.life
  η := a.η

theorem measurable_erasePassive : Measurable erasePassive := by
  obtain ⟨hw,hv,hl,hη,hbit,hηbit⟩ := stage_meas
  have hgood : MeasurableSet {a : Stage | Continuous a.W ∧ ∀ s i, Continuous (a.V s i)} := by
    simpa only [decide_eq_true_eq] using measurableSet_eq_fun hbit (measurable_const (a := true))
  have hV : Measurable fun a => (erasePassive a).V :=
    Measurable.ite hgood measurable_const hv
  have hd : (fun a => decide (Continuous (erasePassive a).W ∧
      ∀ s i, Continuous ((erasePassive a).V s i))) =
      fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) := by
    funext a
    by_cases h : Continuous a.W ∧ ∀ s i, Continuous (a.V s i)
    · simp only [erasePassive, if_pos h, decide_eq_true h]
      exact decide_eq_true ⟨h.1,fun _ _ => continuous_const⟩
    · simp only [erasePassive,if_neg h]
  have hD : Measurable fun a => (erasePassive a).toDrive := by
    refine StageLaw.measurable_of_comap ?_
    exact hw.prodMk (hV.prodMk (hl.prodMk (hd ▸ hbit)))
  refine StageLaw.measurable_of_comap ?_
  exact hD.prodMk (hη.prodMk hηbit)

theorem isStageLaw_erase {q x : ℝ} {ν : Measure Stage}
    (hν : IsStageLaw q (.one .right x 0) ν) :
    IsStageLaw q .bare (ν.map erasePassive) := by
  obtain ⟨e,X,⟨hXm,⟨F,B,hEv⟩,ha⟩,hx⟩ := hν
  refine ⟨e,erasePassive ∘ X,⟨measurable_erasePassive.comp hXm,⟨F,B,?_⟩,?_⟩,
    (measurable_erasePassive.comp hXm).aemeasurable,?_⟩
  · have he := evolves_bare (w := .one .right x 0) (fun i => i.elim0) (rhoR_right x) hEv
    haveI : IsEmpty (Fin Word.bare.left.length) := Fin.isEmpty'
    haveI : IsEmpty (Fin Word.bare.right.length) := Fin.isEmpty'
    refine ⟨he.1,?_⟩
    convert he.2 using 1 <;> first | rfl | (funext i; exact isEmptyElim i)
  · filter_upwards [ha] with ω hω
    refine ⟨?_, hω.2⟩
    obtain ⟨hw,hv,-,hfr⟩ := hω.1
    have hzero (s : Side) (i : ℕ) : (erasePassive (X ω)).V s i = fun _ => 0 := by
      simp only [erasePassive,if_pos (And.intro hw hv)]
    refine ⟨hw,fun s i => ?_,fun s i _ => hzero s i, fun t ht => ⟨(hfr t ht).1,?_⟩⟩
    · rw [Function.comp_apply,hzero]
      exact continuous_const
    · intro s i
      rw [Function.comp_apply,hzero]
  · rw [← Measure.map_map measurable_erasePassive hXm,hx.2]

theorem target_conclusion {μ : Measure Curve} (hdil : ∀ a, 0 < a → inChart (dilation a) μ = μ)
    (hr : RestartU μ (fun _ _ ν => ν = μ)) :
    ∃ q : ℝ, 0 ≤ q ∧ ∃ ν, IsStageLaw q .bare ν ∧ HasLawOn ν Stage.path μ ∧
      N1_2.QVBody ν q ∧ ∀ᵐ a ∂ν, a.life = ⊤ := by
  obtain ⟨q,hq,-,hb⟩ := passive_body hdil hr
  obtain ⟨ν,hν,hpath,hqv,ha,-⟩ := hb 0 le_rfl
  have hd := isStageLaw_erase hν
  have hm := N61_1.aemeasurable_path_of hd
  refine ⟨q,hq,_,hd,⟨hm,?_⟩,?_,?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable hm measurable_erasePassive.aemeasurable]
    exact hpath.2
  · exact qvBody_map measurable_erasePassive (P := ν) (fun T m u h => hqv T m u h.1 h.2)
  · rw [ae_map_iff measurable_erasePassive.aemeasurable
      (measurableSet_eq_fun stage_meas.2.2.1 measurable_const)]
    exact ha.mono fun _ h => h.1

end IGBlueprint.Lib.N1_3

import IGBlueprint.Lib.N29_4OrdinaryContinue
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N2_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

theorem measurable_driveW : Measurable (Drive.W : Drive → ℝ≥0 → ℝ) :=
  measurable_fst.comp (comap_measurable (m := inferInstance) fun a : Drive =>
    (a.W,a.V,a.life,decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))))

theorem measurable_driveLife : Measurable (Drive.life : Drive → ℝ≥0∞) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (comap_measurable (m := inferInstance) fun a : Drive =>
      (a.W,a.V,a.life,decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))))))

theorem measurableSet_driveContinuous : MeasurableSet {a : Drive | Continuous a.W ∧ ∀ s i, Continuous (a.V s i)} := by
  have hm := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (comap_measurable (m := inferInstance) fun a : Drive =>
      (a.W,a.V,a.life,decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))))))
  have hm' : Measurable (fun a : Drive => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) := hm
  simpa only [decide_eq_true_eq] using measurableSet_eq_fun hm' (measurable_const : Measurable (fun _ : Drive => true))

/-- The unique killed driving law of a legal word has continuous paths
and infinite lifetime. Every local continuation constructed above has
this same law, by the strict driving uniqueness theorem. -/
theorem reference_driving_law {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) :
    ∃ ν : Measure Drive, IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν, a.life = ⊤ ∧ Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) ∧
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
        (X : Ω → Drive) B, Evolves q w P F X B → P.map (fun x => (X x).killed w) = ν := by
  obtain ⟨Ω,mΩ,P,X,hXm,⟨F,B,hEv⟩,hc,hfr⟩ := StageLaw.exists_frozen_drive hq hw.1
  letI : IsProbabilityMeasure P := hEv.1
  let ν := P.map (fun x => (X x).killed w)
  have hXm' := N2_1.aemeasurable_killed hq hEv
  have hν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hae : ∀ᵐ x ∂P, (X x).life = ⊤ := by
    filter_upwards [hEv.2.2.2.2.2] with x hx
    exact N61_1.life_eq_top_of_path hw hx (hc x).1 (hc x).2
  refine ⟨ν,hν,?_,fun Ω' mΩ' P' F' X' B' hEv' => N2_1.law_eq hq hw.1 hEv' hEv⟩
  have hset : MeasurableSet {a : Drive | a.life = ⊤ ∧ Continuous a.W ∧ ∀ s i, Continuous (a.V s i)} :=
    (measurableSet_eq_fun measurable_driveLife measurable_const).inter measurableSet_driveContinuous
  refine (ae_map_iff hXm' hset).2 ?_
  filter_upwards [hae,hfr] with x hx hf
  have hh : (X x).killed w = X x := by
    cases hX : X x with
    | mk W V life =>
      have hl : life = ⊤ := by simpa [hX] using hx
      subst life
      have hW : (fun t : ℝ≥0 => if (t : ℝ≥0∞) < ⊤ then W t else 0) = W := by
        funext t; simp
      have hV : (fun s i (t : ℝ≥0) => if i < (w.atSide s).length ∧ (t : ℝ≥0∞) < ⊤ then V s i t else 0) = V := by
        funext s i t
        by_cases hi : i < (w.atSide s).length
        · simp [hi]
        · have hv := hf.2.2.1 s i (le_of_not_gt hi)
          rw [hX] at hv
          change V s i = (fun _ => 0) at hv
          simp [hi,hv]
      change Drive.mk _ _ _ = Drive.mk W V ⊤
      rw [hW,hV]
  rw [hh]
  exact ⟨hx,(hc x).1,(hc x).2⟩

end IGBlueprint.Lib.N29_4

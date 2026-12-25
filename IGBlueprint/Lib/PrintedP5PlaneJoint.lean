import IGBlueprint.Lib.PrintedP5PlaneMix

/-!
# IG IV 1.7, the whole plane: data of the original field and of the field modulo the period

The original field is kept together with the field modulo the period. The phase is independent
of the field, so the conditional law of the second given the first is the law of the phase.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.PrintedP5

open scoped Classical

open IGBlueprint IGBlueprint.Lib.N21_2

/-- **The conditional character of the field on sets which see the field and the sum.** -/
theorem mix_joint {P0 r : ℝ} (hr : 0 < r) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld ⊤) (ζ : Ω → ℝ)
    (hh : AEMeasurable h P) (hhl : P.map h = (wpField r).map fun y => y.rep)
    (hζ : AEMeasurable ζ P) (hζl : P.map ζ = μ) (hi : IndepFun h ζ P)
    (φ : Test ⊤) {C : Set (Fld ⊤)} (hC : MeasurableSet C) {B : Set (WPField P0)}
    (hB : MeasurableSet B) :
    ∫ x in {x | h x ∈ C ∧ reduceField P0 (shift (h x) (ζ x)) ∈ B}, cis (h x φ) ∂P
      = ∫ y in {y : WPField r | y.rep ∈ C},
          y.character φ * (μ.real {z | reduceField P0 (shift y.rep z) ∈ B} : ℂ) ∂(wpField r) := by
  have hrep : Measurable fun y : WPField r => y.rep := measurable_rep hr
  have hwr : IsWPField (wpField r) := Classical.epsilon_spec (exists_isWPField hr)
  have := hwr.1
  set ν : Measure (Fld ⊤) := (wpField r).map fun y => y.rep with hν
  have hνp : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  set X : Fld ⊤ × ℝ → WPField P0 := fun q => reduceField P0 (shift q.1 q.2) with hX
  have hXm : Measurable X := (measurable_reduce P0).comp measurable_shift_pair
  have hpair : AEMeasurable (fun x => (h x, ζ x)) P := hh.prodMk hζ
  have hjoint : P.map (fun x => (h x, ζ x)) = ν.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hh hζ).1 hi, hhl, hζl]
  have hgm : Measurable fun g : Fld ⊤ => g φ := LQGMetric.GFFInv.measurable_pair φ
  set S : Set (Fld ⊤ × ℝ) := {q | q.1 ∈ C ∧ X q ∈ B} with hS
  have hSm : MeasurableSet S := (measurable_fst hC).inter (hXm hB)
  have hF : Measurable fun q : Fld ⊤ × ℝ => cis (q.1 φ) := by
    unfold cis
    exact Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp (hgm.comp measurable_fst)).mul_const _)
  have h0 : ∫ x in {x | h x ∈ C ∧ reduceField P0 (shift (h x) (ζ x)) ∈ B}, cis (h x φ) ∂P
      = ∫ q in S, cis (q.1 φ) ∂(ν.prod μ) := by
    rw [← hjoint, setIntegral_map hSm hF.aestronglyMeasurable hpair]
    rfl
  have hint : Integrable (S.indicator fun q : Fld ⊤ × ℝ => cis (q.1 φ)) (ν.prod μ) :=
    (integrable_cis (hgm.comp measurable_fst)).indicator hSm
  set κ : Fld ⊤ → ℝ := fun g => μ.real {z | X (g, z) ∈ B} with hκ
  have hκm : Measurable κ := (measurable_measure_prodMk_left (hXm hB)).ennreal_toReal
  set f : Fld ⊤ → ℂ := C.indicator fun g => cis (g φ) * (κ g : ℂ) with hf
  have h1 : ∀ g : Fld ⊤, ∫ z, S.indicator (fun q : Fld ⊤ × ℝ => cis (q.1 φ)) (g, z) ∂μ = f g := by
    intro g
    by_cases hg : g ∈ C
    · have h2 : (fun z => S.indicator (fun q : Fld ⊤ × ℝ => cis (q.1 φ)) (g, z))
          = {z | X (g, z) ∈ B}.indicator fun _ => cis (g φ) := by
        funext z
        by_cases hz : X (g, z) ∈ B
        · rw [indicator_of_mem (show (g, z) ∈ S from ⟨hg, hz⟩),
            indicator_of_mem (show z ∈ {z | X (g, z) ∈ B} from hz)]
        · rw [indicator_of_notMem (show (g, z) ∉ S from fun h => hz h.2),
            indicator_of_notMem (show z ∉ {z | X (g, z) ∈ B} from hz)]
      have h3 : MeasurableSet {z | X (g, z) ∈ B} := measurable_prodMk_left (hXm hB)
      rw [h2, integral_indicator_const _ h3, hf, indicator_of_mem hg, Complex.real_smul,
        mul_comm]
    · have h2 : (fun z => S.indicator (fun q : Fld ⊤ × ℝ => cis (q.1 φ)) (g, z)) = fun _ => 0 := by
        funext z
        exact indicator_of_notMem (fun h => hg h.1) _
      rw [h2, integral_zero, hf, indicator_of_notMem hg]
  have hfm : Measurable f := by
    refine Measurable.indicator ?_ hC
    refine Measurable.mul ?_ (Complex.measurable_ofReal.comp hκm)
    unfold cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hgm).mul_const _)
  have hD : MeasurableSet {y : WPField r | y.rep ∈ C} := hrep hC
  rw [h0, ← integral_indicator hSm, integral_prod _ hint, integral_congr_ae (ae_of_all _ h1), hν,
    integral_map hrep.aemeasurable hfm.aestronglyMeasurable, ← integral_indicator hD]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y.rep ∈ C
  · simp only [hf]
    rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y : WPField r | y.rep ∈ C} from hy)]
    rfl
  · simp only [hf]
    rw [indicator_of_notMem hy,
      indicator_of_notMem (show y ∉ {y : WPField r | y.rep ∈ C} from hy)]

/-- For a test resonant for both periods the character is one of the field modulo the period. -/
theorem character_joint {P0 r : ℝ} (hP0 : 0 < P0) {μ : Measure ℝ} (hμ : HaarPhases P0 r μ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → ℝ) (hζ : AEMeasurable ζ P)
    (hζl : P.map ζ = μ) (h : Ω → Fld ⊤) {φ : Test ⊤} (hr : resonant r φ) (hP : resonant P0 φ) :
    ∀ᵐ x ∂P, cis (h x φ) = (reduceField P0 (shift (h x) (ζ x))).character φ := by
  have h1 : ∀ᵐ x ∂P, ζ x ∈ generatedPhases P0 r := by
    have h2 := hμ.2.1
    rw [← hζl] at h2
    exact ae_of_ae_map hζ h2
  filter_upwards [h1] with x hx
  rw [character_reduce hP0 hP, shift_apply, cis_add, cis_phase hr hP hx, mul_one]

end IGBlueprint.PrintedP5

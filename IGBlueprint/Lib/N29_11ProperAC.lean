import IGBlueprint.Lib.N27_5ReadLaw
import IGBlueprint.Lib.N22_1PlaneLocal
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N22_1CutCore

/-! 29.11, the buffered line: a proper field on a compactly contained
window charges no shift invariant set which the plane field does not
charge, and the image of a set of full measure has full image
measure. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF

/-- A set of values which is almost surely not taken is null for the
image measure. No measurability of the set is needed. -/
theorem image_null {S T : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace T] [MeasurableEq T] (μ : Measure S) [IsFiniteMeasure μ]
    {f : S → T} (hf : Measurable f) {B : Set T} (h : ∀ᵐ x ∂μ, f x ∉ B) :
    (μ.map f) B = 0 := by
  have hg : Measurable fun x => (f x, x) := hf.prodMk measurable_id
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Measure (T × S), ρ = μ.map (fun x => (f x, x)) := ⟨_, rfl⟩
  have : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  have hfst : ρ.fst = μ.map f := by
    rw [hρ]
    exact Measure.fst_map_prodMk hf measurable_id
  obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ p ∂ρ, f p.2 = p.1 ∧ p.2 ∉ M := by
    rw [hρ, ae_map_iff hg.aemeasurable]
    · have : ∀ᵐ x ∂μ, x ∉ M := measure_eq_zero_iff_ae_notMem.1 hM0
      exact this.mono fun x hx => ⟨rfl, hx⟩
    · exact (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst).inter
        (measurable_snd hMm).compl
  rw [← ρ.disintegrate ρ.condKernel] at h1
  have h2 := Measure.ae_ae_of_ae_compProd h1
  rw [hfst] at h2
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h2] with t ht htB
  have hF : ∀ᵐ x ∂ρ.condKernel t, False := ht.mono fun x hx =>
    hx.2 (hM (show ¬ f x ∉ B from not_not.2 (by rw [hx.1]; exact htB)))
  obtain ⟨_, h'⟩ := hF.exists
  exact h'

/-- A set of views of the field which is invariant under the lattice of
constants and null for the plane field is null for every proper field
on a window which contains a neighbourhood of the view. -/
theorem proper_read_ac {r : ℝ} (hr : 0 < r) {V W U : Window} {m : ℂ → ℝ}
    (hU : ZBAdmissible U) (hm : Harmonic (points U) m) (hWU : W ≤ U)
    (hWb : Bornology.IsBounded (points W)) (hWne : (points W).Nonempty)
    (hVW : insideCompactly V W) {S : Set (Fld V)} (hS : MeasurableSet S)
    (hinv : ∀ (g : Fld V) (n : ℤ), shift g ((n : ℝ) * r) ∈ S ↔ g ∈ S)
    (h0 : ((wpField r).map ModField.rep).map (restrictDist V) S = 0) :
    (gffLaw U m).map (restrictDist V) S = 0 := by
  have hVW' : V ≤ W := fun z hz => hVW.2 (subset_closure hz)
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  let _ := hP₀
  have hφ : mass (unitTest ⊤) = 1 := N21_2.mass_unitTest
  have h1 := N22_1.unpinned_eq_model (P := P₀) (h := h₀) hh₀ hr hφ
  have h2 := (N22_1.unpinned_local_equiv hWb hWne hVW (P := P₀) (h := h₀) hh₀).2
  have erep : (ModField.rep : WPField r → Fld ⊤) = N21_2.anchorLift hr hφ := by
    funext g
    obtain ⟨f, rfl⟩ := Quot.exists_rep g
    exact N21_2.rep_reduce hr f
  have hrep : Measurable (ModField.rep : WPField r → Fld ⊤) := by
    rw [erep]; exact N21_2.measurable_anchorLift hr hφ
  have hR : Measurable (restrictDist V : Fld ⊤ → Fld V) := measurable_restrictDist V
  have h00 : (wpField r) (ModField.rep ⁻¹' (restrictDist V ⁻¹' S)) = 0 := by
    rw [← Measure.map_apply hrep (hR hS), ← Measure.map_apply hR hS]
    exact h0
  have hun : (((P₀.prod volume).map (N25_2.model 1 h₀)).map (restrictDist V)) S = 0 := by
    rw [Measure.map_apply hR hS, ← h1, Measure.smul_apply, Measure.sum_apply _ (hR hS)]
    have hterm (n : ℤ) : ((wpField r).map
        (fun g => shift (N21_2.anchorLift hr hφ g) ((n : ℝ) * r)))
          (restrictDist V ⁻¹' S) = 0 := by
      have hsm : Measurable (fun g => shift (N21_2.anchorLift hr hφ g) ((n : ℝ) * r)) :=
        N21_2.measurable_shift_eval.comp
          (measurable_const.prodMk (N21_2.measurable_anchorLift hr hφ))
      rw [Measure.map_apply hsm (hR hS)]
      have e : (fun g => shift (N21_2.anchorLift hr hφ g) ((n : ℝ) * r)) ⁻¹'
          (restrictDist V ⁻¹' S) = ModField.rep ⁻¹' (restrictDist V ⁻¹' S) := by
        ext g
        have e1 : restrictDist V (shift (N21_2.anchorLift hr hφ g) ((n : ℝ) * r))
            = shift (restrictDist V (N21_2.anchorLift hr hφ g)) ((n : ℝ) * r) := by
          rw [← N25_2.restrictField_eq (le_top : V ≤ ⊤),
            ← N25_2.restrictField_eq (le_top : V ≤ ⊤), N21_2.restrict_shift le_top]
        show restrictDist V (shift (N21_2.anchorLift hr hφ g) ((n : ℝ) * r)) ∈ S ↔
          restrictDist V (ModField.rep g) ∈ S
        rw [e1, hinv, erep]
      rw [e]
      exact h00
    simp [hterm]
  have hW0 : (gffLaw W (fun _ => 0)).map (restrictDist V) S = 0 := h2 hun
  have h3 := (N25_2.proper_equiv_ref (V := V) hU hm hWU hVW.1 hVW.2 hWne).1
  have eU : (restrictField V : Fld U → Fld V) = restrictDist V :=
    funext fun T => N25_2.restrictField_eq (hVW'.trans hWU) T
  have eW : (restrictField V : Fld W → Fld V) = restrictDist V :=
    funext fun T => N25_2.restrictField_eq hVW' T
  rw [eU, eW] at h3
  exact h3 hW0

end IGBlueprint.Lib.N29_11

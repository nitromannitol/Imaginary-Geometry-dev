import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N48_2FinPrj
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N79_1LwcPrb

/-!
# Node 79.1, `LawCode`: the character of the code of a Gaussian field, and random windows

The code of the field of a window has Gaussian characters, with mean and variance read from the finitely many blocks which fit in the window. These
are measurable in the window and the mean. A window given by a Borel set of pairs is almost everywhere measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Field
open scoped Topology Real Distributions

namespace IGBlueprint.Lib.N79_1Lwc

/-- A combination of indices of the code. -/
abbrev Comb := Σ s : Finset Index, (s → ℚ)

open scoped Classical in
/-- The blocks which fit in the window. -/
def fit (c : Comb) (V : Window) : c.1 → Bool := fun i => decide ((block i.1.1 : Set ℂ) ⊆ points V)

theorem measurable_fit (c : Comb) : Measurable (fit c) := by
  classical
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have e : (fun V : Window => fit c V i) ⁻¹' {true} = {V : Window | (block i.1.1 : Set ℂ) ⊆ points V} := by
    ext V
    simp [fit]
  rw [e]
  exact measurableSet_subset_window (block i.1.1).isCompact

/-- The combination of the family over the chosen blocks. -/
def comb (c : Comb) (A : c.1 → Bool) (z : ℂ) : ℝ := ∑ i : c.1, if A i then (c.2 i : ℝ) * seq i.1.1 i.1.2 z else 0

theorem measurable_comb (c : Comb) (A : c.1 → Bool) : Measurable (comb c A) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact (seq i.1.1 i.1.2).continuous.measurable.const_mul _
  · exact measurable_const

open scoped Classical in
/-- The combination as a test function of the window. -/
def tst (c : Comb) (V : Window) : Test V := ∑ i : c.1,
  if h : (block i.1.1 : Set ℂ) ⊆ V then (c.2 i : ℝ) • TestFunction.ofSupportedIn h (seq i.1.1 i.1.2) else 0

theorem coe_tst (c : Comb) (V : Window) : (tst c V : ℂ → ℝ) = comb c (fit c V) := by
  classical
  funext z
  unfold tst comb
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (block i.1.1 : Set ℂ) ⊆ V
  · have h' : fit c V i = true := decide_eq_true h
    rw [dite_eq_left h, ite_eq_left h']
    rfl
  · have h' : ¬ fit c V i = true := fun hc => h (of_decide_eq_true hc)
    rw [dite_eq_right h, ite_eq_right h']
    rfl

theorem chr_code (c : Comb) (V : Window) (h : Fld V) : chr c (code V h) = cis (h (tst c V)) := by
  classical
  have e : h (tst c V) = ∑ i : c.1, (c.2 i : ℝ) * code V h i := by
    unfold tst
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (block i.1.1 : Set ℂ) ⊆ V
    · rw [dite_eq_left hi, map_smul, smul_eq_mul]
      unfold code
      rw [dite_eq_left hi]
    · unfold code
      rw [dite_eq_right hi, dite_eq_right hi, map_zero, mul_zero]
  unfold chr cis
  rw [e, mul_comm]

/-- The character of the code of the Gaussian field. -/
theorem char_code {V : Window} (hV : LQGMetric.ZBAdmissible V) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points V))
    (c : Comb) : ∫ x, chr c x ∂((gffLaw V m).map (code V)) =
      charGaussian (∫ z, m z * comb c (fit c V) z) (greenCov (points V) (comb c (fit c V)) (comb c (fit c V))) := by
  rw [integral_map (measurable_code V).aemeasurable (continuous_chr c).aestronglyMeasurable]
  simp only [chr_code]
  have h := N26_1Fin.gff_char hV (N25_2.gff_gffLaw hV hm) (tst c V)
  rw [coe_tst] at h
  exact h

theorem comb_eq_zero (c : Comb) (V : Window) {z : ℂ} (hz : z ∉ points V) : comb c (fit c V) z = 0 := by
  rw [← coe_tst]
  exact image_eq_zero_of_notMem_tsupport fun h => hz ((tst c V).tsupport_subset h)

theorem measurable_green {X : Type} [MeasurableSpace X] {W : X → Window} (hW : Measurable W) (f g : ℂ → ℝ) :
    Measurable fun x => greenCov (points (W x)) f g := by
  have h1 : ∀ x, IsOpen (points (W x)) := fun x => (W x).isOpen
  have h2 : ∀ K : Set ℂ, IsCompact K → MeasurableSet {x | K ⊆ points (W x)} := fun K hK => hW (measurableSet_subset_window hK)
  exact N21_2Fin.measurable_greenCov_open h1 h2 f g

/-- The character is measurable in the window and the mean. -/
theorem measurable_char {X : Type} [MeasurableSpace X] {W : X → Window} (hW : Measurable W) {M : X × ℂ → ℝ} (hM : Measurable M)
    (c : Comb) : Measurable fun x => charGaussian (∫ z, M (x, z) * comb c (fit c (W x)) z)
      (greenCov (points (W x)) (comb c (fit c (W x))) (comb c (fit c (W x)))) := by
  have h1 : Measurable fun q : (c.1 → Bool) × X => ∫ z, M (q.2, z) * comb c q.1 z := by
    refine measurable_from_prod_countable_right fun A => ?_
    have h2 : Measurable fun q : X × ℂ => M q * comb c A q.2 := hM.mul ((measurable_comb c A).comp measurable_snd)
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have h3 : Measurable fun q : (c.1 → Bool) × X => greenCov (points (W q.2)) (comb c q.1) (comb c q.1) := by
    exact measurable_from_prod_countable_right fun A => measurable_green hW (comb c A) (comb c A)
  have h4 : Measurable fun x => (fit c (W x), x) := ((measurable_fit c).comp hW).prodMk measurable_id
  have h5 : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian
    fun_prop
  have h6 := h1.comp h4
  have h7 := h3.comp h4
  exact h5.measurable.comp (h6.prodMk h7)

/-- A window read from a Borel set of pairs is almost everywhere measurable. -/
theorem aemeasurable_window {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {W : X → Window} {B : Set (X × ℂ)} (hB : MeasurableSet B) (h : ∀ᵐ x ∂μ, ∀ z, (x, z) ∈ B ↔ z ∈ points (W x)) :
    AEMeasurable W μ := by
  have := N48_2Fin.Prj.cg_win
  refine NullMeasurable.aemeasurable ?_
  refine measurable_generateFrom (α := NullMeasurableSpace X μ) ?_
  rintro _ ⟨O, hO, rfl⟩
  have h1 : NullMeasurableSet {x | ∃ z, (x, z) ∈ (Prod.snd ⁻¹' O) \ B} μ :=
    N79_1Cross.nm_exists μ ((measurable_snd hO.measurableSet).diff hB)
  refine h1.congr ?_
  filter_upwards [h] with x hx
  refine propext ⟨?_, ?_⟩
  · rintro ⟨z, hz, hzB⟩
    exact ⟨z, hz, fun hc => hzB ((hx z).2 hc)⟩
  · rintro ⟨z, hz, hzB⟩
    exact ⟨z, hz, fun hc => hzB ((hx z).1 hc)⟩

end IGBlueprint.Lib.N79_1Lwc

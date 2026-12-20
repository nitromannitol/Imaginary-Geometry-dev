import IGBlueprint.Lib.N24_4TestSpace

/-! Convert determination of finite positive measures into separation
of real integrable weights, by adding their absolute values. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace IGBlueprint.Lib.N24_4

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {s : Set (Ω → ℂ)}

def determines (s : Set (Ω → ℂ)) : Prop :=
  ∀ (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ u ∈ s, (∫ x, u x ∂μ) = ∫ x, u x ∂ν) → μ = ν

theorem weighted_integral {w : Ω → ℝ} (hw : Integrable w P) (hp : ∀ x, 0 ≤ w x)
    (f : Ω → ℂ) :
    (∫ x, f x ∂P.withDensity fun x => ENNReal.ofReal (w x)) =
      ∫ x, f x * (w x : ℂ) ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),Complex.real_smul,mul_comm]

theorem separates_real (hs : determines s)
    (hm : ∀ u ∈ s, Measurable u ∧ ∀ x, ‖u x‖ ≤ 1)
    {w : Ω → ℝ} (hw : Integrable w P)
    (ht : ∀ u ∈ s, (∫ x, u x * (w x : ℂ) ∂P) = 0)
    {f : Ω → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x, f x * (w x : ℂ) ∂P) = 0 := by
  let μ := P.withDensity fun x => ENNReal.ofReal (w x + |w x|)
  let ν := P.withDensity fun x => ENNReal.ofReal |w x|
  haveI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal (hw.add hw.abs).2
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hw.abs.2
  have key (g : Ω → ℂ) (hg : Measurable g) (h : ∀ x, ‖g x‖ ≤ 1) :
      (∫ x, g x ∂μ) = (∫ x, g x * (w x : ℂ) ∂P) + ∫ x, g x ∂ν := by
    have h0 : ∀ x, 0 ≤ w x + |w x| := fun x => by linarith [neg_le_abs (w x)]
    unfold μ ν
    rw [weighted_integral (w := fun x => w x + |w x|) (hw.add hw.abs) h0,
      weighted_integral (w := fun x => |w x|) hw.abs (fun _ => abs_nonneg _)]
    simp only [Complex.ofReal_add,mul_add]
    exact integral_add (hw.ofReal.bdd_mul hg.aestronglyMeasurable (.of_forall h))
      (hw.abs.ofReal.bdd_mul hg.aestronglyMeasurable (.of_forall h))
  have he : μ = ν := hs μ ν fun g hg => by
    rw [key g (hm g hg).1 (hm g hg).2,ht g hg,zero_add]
  have h := key f hf hb
  rw [he] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

end IGBlueprint.Lib.N24_4

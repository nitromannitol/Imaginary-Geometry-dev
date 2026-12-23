import IGBlueprint.Lib.N11_3FinClsB
import IGBlueprint.Lib.N11_3FinCtgC
import IGBlueprint.Lib.N11_3FinVer

/-! # Node 11.3: two experiments which agree near the gates have close laws of the records

`bounded`: the two laws of a valid comparison are comparable, from node 11.1. `tight`: they are close if the two charts agree
in a long band around the gates. The density `D` of the initial laws is almost one off a small set, which is
small also given the record by `contig`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff
open IGBlueprint.Lib.N11_1FinDefs (Row obs initial)
open IGBlueprint.Lib.N11_1Rep (Law whole)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The density is almost one off a small set. -/
theorem small_set {Z Z' : Measure Y} [IsProbabilityMeasure Z] [IsProbabilityMeasure Z'] {D : Y → ℝ≥0∞} (hD : Pos D)
    (h : Z' = Z.withDensity D) {η θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (ha : 1 - η ≤ af Z Z') :
    Z {y | D y < ENNReal.ofReal (1 - θ)} ≤ ENNReal.ofReal (8 * η / θ ^ 2) := by
  set E := {y | D y < ENNReal.ofReal (1 - θ)} with hE
  have hEm : MeasurableSet E := measurableSet_lt hD.1 measurable_const
  set t : ℝ := 1 - θ / 2 with ht
  have ht0 : 0 < t := by linarith
  classical
  set f : Y → ℝ≥0∞ := fun y => if y ∈ E then ENNReal.ofReal t else 1 with hf
  have hfp : Pos f := by
    refine ⟨Measurable.ite hEm measurable_const measurable_const, fun y => ?_⟩
    simp only [hf]
    split_ifs
    · exact ⟨(ENNReal.ofReal_pos.2 ht0).ne', ENNReal.ofReal_ne_top⟩
    · exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
  have h1 := aff_le (P := Z) (Q := Z') hfp
  have key : ∀ (μ : Measure Y) [IsProbabilityMeasure μ] (a : ℝ≥0∞), ∫⁻ y, (if y ∈ E then a else 1) ∂μ = a * μ E + μ Eᶜ := by
    intro μ _ a
    rw [← lintegral_add_compl _ hEm, setLIntegral_congr_fun hEm (g := fun _ => a) (fun y hy => by simp only; rw [ite_eq_left hy]),
      setLIntegral_congr_fun hEm.compl (g := fun _ => 1) (fun y hy => by simp only; rw [ite_eq_right hy]), setLIntegral_const,
      setLIntegral_const, one_mul]
  have h2 : (fun y => (f y)⁻¹) = fun y => if y ∈ E then (ENNReal.ofReal t)⁻¹ else 1 := by
    funext y; simp only [hf]; split_ifs <;> simp
  rw [key Z, h2, key Z'] at h1
  have h3 : Z' E ≤ ENNReal.ofReal (1 - θ) * Z E := by
    rw [h, withDensity_apply _ hEm, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun y hy => le_of_lt hy
  set z := Z.real E with hz
  set z' := Z'.real E with hz'
  have e1 : Z E = ENNReal.ofReal z := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have e2 : Z' E = ENNReal.ofReal z' := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have e1' : Z Eᶜ = ENNReal.ofReal (1 - z) := by
    rw [← probReal_compl_eq_one_sub hEm]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have e2' : Z' Eᶜ = ENNReal.ofReal (1 - z') := by
    rw [← probReal_compl_eq_one_sub hEm]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have z0 : 0 ≤ z := measureReal_nonneg
  have z0' : 0 ≤ z' := measureReal_nonneg
  have z1 : z ≤ 1 := measureReal_le_one
  have z1' : z' ≤ 1 := measureReal_le_one
  have h4 : z' ≤ (1 - θ) * z := by
    rw [e1, e2, ← ENNReal.ofReal_mul (by linarith)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by apply mul_nonneg <;> linarith)).1 h3
  have hti : 0 ≤ t⁻¹ * z' := by positivity
  rw [e1, e2, e1', e2', ← ENNReal.ofReal_inv_of_pos ht0, ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by linarith), ← ENNReal.ofReal_add hti (by linarith),
    ← ENNReal.ofReal_add (by nlinarith) (by linarith), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_div_of_pos two_pos] at h1
  have h5 : af Z Z' ≤ (t * z + (1 - z) + (t⁻¹ * z' + (1 - z'))) / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by apply div_nonneg <;> nlinarith) h1
  rw [e1]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity)]
  have h6 : (t⁻¹ - 1) * z' ≤ (t⁻¹ - 1) * ((1 - θ) * z) :=
    mul_le_mul_of_nonneg_left h4 (by rw [sub_nonneg]; exact (one_le_inv₀ ht0).2 (by linarith))
  have h7 : (t - 1) + (t⁻¹ - 1) * (1 - θ) ≤ -(θ ^ 2 / 4) := by
    have h8 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne'
    have h9 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 (by linarith)
    have h10 : t⁻¹ - 1 = t⁻¹ * (θ / 2) := by
      have : t⁻¹ * (1 - θ / 2) = 1 := h8
      linarith
    have h11 : (t - 1) + (t⁻¹ - 1) * (1 - θ) = -(θ ^ 2 / 4) * t⁻¹ := by
      rw [h10]
      have : 1 - θ = 2 * t - 1 := by rw [ht]; ring
      rw [this, show θ = 2 * (1 - t) by rw [ht]; ring]
      field_simp
      ring
    rw [h11]
    nlinarith [sq_nonneg θ]
  nlinarith

/-- **One side of the comparison of the records.** -/
theorem one_side {Z Z' : Measure Y} [IsProbabilityMeasure Z] [IsProbabilityMeasure Z'] {D : Y → ℝ≥0∞} (hD : Pos D)
    (h : Z' = Z.withDensity D) {η θ c L K₀ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (ha : 1 - η ≤ af Z Z') (hL : 0 < L)
    (hK : 0 < K₀) (hη : 0 ≤ η) (hc : 0 ≤ c) (hsm : c / L + Real.exp L / K₀ + K₀ * (8 * η / θ ^ 2) ≤ θ) {ρ ρ' : Measure X} [IsFiniteMeasure ρ]
    {K : Kernel X Y} [IsMarkovKernel K] {J J' : Measure (X × Y)} (hJ : J = ρ.compProd K) (hJ' : J' = J.withDensity fun p => D p.2)
    (hρ' : ρ' = J'.map Prod.fst) (hg : ∀ᵐ e ∂ρ, Ctg c Z (K e)) {S : Set X} (hS : MeasurableSet S) :
    ENNReal.ofReal ((1 - θ) ^ 2) * ρ S ≤ ρ' S := by
  set E := {y | D y < ENNReal.ofReal (1 - θ)} with hE
  have hEm : MeasurableSet E := measurableSet_lt hD.1 measurable_const
  have h1 := small_set hD h hθ hθ1 ha
  have h2 : ∀ᵐ e ∂ρ, ENNReal.ofReal (1 - θ) ≤ K e Eᶜ := by
    filter_upwards [hg] with e he
    have h3 : K e E ≤ ENNReal.ofReal θ := by
      refine (he L K₀ hL hK E hEm).trans ?_
      refine (add_le_add_right (mul_le_mul_right h1 _) _).trans ?_
      rw [← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsm
    rw [prob_compl_eq_one_sub hEm, ENNReal.ofReal_sub _ hθ.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h3 _
  have hSE : MeasurableSet (S ×ˢ Eᶜ) := hS.prod hEm.compl
  calc ENNReal.ofReal ((1 - θ) ^ 2) * ρ S = ENNReal.ofReal (1 - θ) * ∫⁻ _ in S, ENNReal.ofReal (1 - θ) ∂ρ := by
        rw [setLIntegral_const, sq, ENNReal.ofReal_mul (by linarith), mul_assoc]
    _ ≤ ENNReal.ofReal (1 - θ) * ∫⁻ e in S, K e Eᶜ ∂ρ := mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae h2)) _
    _ = ENNReal.ofReal (1 - θ) * J (S ×ˢ Eᶜ) := by rw [hJ, Measure.compProd_apply_prod hS hEm.compl]
    _ ≤ ∫⁻ p in S ×ˢ Eᶜ, D p.2 ∂J := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono (hD.1.comp measurable_snd) fun p hp => not_lt.1 hp.2
    _ = J' (S ×ˢ Eᶜ) := by rw [hJ', withDensity_apply _ hSE]
    _ ≤ ρ' S := by
        rw [hρ', Measure.map_apply measurable_fst hS]
        exact measure_mono fun p hp => hp.1

theorem withDensity_back {ν μ : Measure X} {D : X → ℝ≥0∞} (hD : Pos D) (h : ν = μ.withDensity D) :
    μ = ν.withDensity fun x => (D x)⁻¹ := by
  rw [h, withDensity_inv_same hD.1 (ae_of_all _ fun x => (hD.2 x).1) (ae_of_all _ fun x => (hD.2 x).2)]

end IGBlueprint.Lib.N11_3Fin

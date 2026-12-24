import IGBlueprint.Lib.N12_2FinDefs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Node 12.2: two variables with one law

`mean_nonneg`: two variables with the same law whose difference is bounded above by an integrable `H` have `0 ≤ ∫ H`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

/-! ### Two variables with one law -/

theorem exp_small {x : ℝ} (h : x < 0) : Real.exp x < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h

def clipR (M : ℕ) (x : ℝ) : ℝ := max (-(M : ℝ)) (min x M)

theorem measurable_clipR (M : ℕ) : Measurable (clipR M) := by unfold clipR; fun_prop

theorem clipR_abs (M : ℕ) (x : ℝ) : |clipR M x| ≤ M := by
  have : (0 : ℝ) ≤ M := M.cast_nonneg
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clipR_sub (M : ℕ) (x y : ℝ) : clipR M x - clipR M y ≤ max (x - y) 0 := by
  have h0 : (0 : ℝ) ≤ M := M.cast_nonneg
  rcases le_total x y with h | h
  · have : clipR M x ≤ clipR M y := max_le_max le_rfl (min_le_min h le_rfl)
    exact (sub_nonpos.2 this).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    unfold clipR
    rcases max_cases (-(M : ℝ)) (min x M) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases max_cases (-(M : ℝ)) (min y M) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases min_cases x (M : ℝ) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases min_cases y (M : ℝ) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> linarith

theorem clipR_eventually (x : ℝ) : ∀ᶠ M : ℕ in atTop, clipR M x = x := by
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop n] with M hM
  have h1 : |x| ≤ M := hn.trans (by exact_mod_cast hM)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  rw [clipR, min_eq_left h3, max_eq_right h2]

variable {Z E : Type} [MeasurableSpace Z] [MeasurableSpace E]

theorem mean_nonneg {α : Measure Z} [IsProbabilityMeasure α] {X Y H : Z → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hl : α.map X = α.map Y) (hH : Integrable H α) (h : ∀ᵐ z ∂α, X z - Y z ≤ H z) : 0 ≤ ∫ z, H z ∂α := by
  set H' : Z → ℝ := fun z => max (H z) 0
  have hH' : Integrable H' α := hH.pos_part
  have ic : ∀ (M : ℕ) {V : Z → ℝ}, Measurable V → Integrable (fun z => clipR M (V z)) α := fun M V hV =>
    Integrable.of_bound ((measurable_clipR M).comp hV).aestronglyMeasurable M (.of_forall fun z => clipR_abs M _)
  have ie : ∀ M : ℕ, ∫ z, clipR M (X z) ∂α = ∫ z, clipR M (Y z) ∂α := fun M => by
    rw [← integral_map hX.aemeasurable (measurable_clipR M).aestronglyMeasurable, hl,
      integral_map hY.aemeasurable (measurable_clipR M).aestronglyMeasurable]
  -- Fatou
  have h1 : ∫⁻ z, ENNReal.ofReal (H' z - (X z - Y z)) ∂α ≤ ENNReal.ofReal (∫ z, H' z ∂α) := by
    have h2 : ∀ᵐ z ∂α, ENNReal.ofReal (H' z - (X z - Y z)) =
        liminf (fun M : ℕ => ENNReal.ofReal (H' z - (clipR M (X z) - clipR M (Y z)))) atTop := .of_forall fun z => by
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      filter_upwards [clipR_eventually (X z), clipR_eventually (Y z)] with M a b
      rw [a, b]
    rw [lintegral_congr_ae h2]
    refine (lintegral_liminf_le' fun M => ?_).trans ?_
    · exact (hH'.aestronglyMeasurable.aemeasurable.sub
        (((measurable_clipR M).comp hX).sub ((measurable_clipR M).comp hY)).aemeasurable).ennreal_ofReal
    · refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
      obtain ⟨M, hM⟩ := hb.exists
      refine hM.trans (le_of_eq ?_)
      have i1 : Integrable (fun z => clipR M (X z) - clipR M (Y z)) α := (ic M hX).sub (ic M hY)
      have i2 : Integrable (fun z => H' z - (clipR M (X z) - clipR M (Y z))) α := hH'.sub i1
      refine (ofReal_integral_eq_lintegral_ofReal i2 ?_).symm.trans ?_
      rotate_left
      · congr 1
        rw [integral_sub hH' i1, integral_sub (ic M hX) (ic M hY), ie M]; ring
      · filter_upwards [h] with z hz
        have := clipR_sub M (X z) (Y z)
        have h3 : max (X z - Y z) 0 ≤ H' z := max_le_max hz le_rfl
        show 0 ≤ H' z - (clipR M (X z) - clipR M (Y z))
        linarith
  have hnn : 0 ≤ᵐ[α] fun z => H' z - (X z - Y z) := h.mono fun z hz => sub_nonneg.2 (hz.trans (le_max_left _ _))
  have hms : AEStronglyMeasurable (fun z => H' z - (X z - Y z)) α := hH'.aestronglyMeasurable.sub (hX.sub hY).aestronglyMeasurable
  have h4 : Integrable (fun z => H' z - (X z - Y z)) α :=
    ⟨hms, (hasFiniteIntegral_iff_ofReal hnn).2 (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  have h5 : Integrable (fun z => X z - Y z) α := (hH'.sub h4).congr (.of_forall fun z => by simp)
  have h6 : ∫ z, (H' z - (X z - Y z)) ∂α ≤ ∫ z, H' z ∂α := by
    rw [← ofReal_integral_eq_lintegral_ofReal h4 hnn] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z => le_max_right _ _)).1 h1
  rw [integral_sub hH' h5] at h6
  have h7 : ∫ z, (X z - Y z) ∂α ≤ ∫ z, H z ∂α := integral_mono_ae h5 hH h
  linarith

end IGBlueprint.Lib.N12_2Fin

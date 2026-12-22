import Mathlib

/-!
# Node 31.1, piece N2: independent trials given a remainder

`mix`: the trials `F j (Z j) (K j)` with independent `Z j` of the law `ν`, independent of all `K j`. If each trial has the
chance at least `p'` for every good value of `K j`, and each `K j` is bad with probability at most `δ`, then all trials
fail with probability at most `m δ + (1 - p')^m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N31_1Fin

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {m : ℕ}
  {Z : Fin m → Ω → X} {K : Fin m → Ω → Y} {ν : Measure X} {F : Fin m → X → Y → ℝ≥0∞}

/-- Integration over the independent parts first. -/
theorem mix_int [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hZ : ∀ j, Measurable (Z j))
    (hK : ∀ j, Measurable (K j)) (hZl : ∀ j, P.map (Z j) = ν) (hZi : iIndepFun Z P)
    (hind : IndepFun (fun ω j => Z j ω) (fun ω j => K j ω) P) (hF : ∀ j, Measurable (Function.uncurry (F j))) :
    ∫⁻ ω, ∏ j, (1 - F j (Z j ω) (K j ω)) ∂P = ∫⁻ ω, ∏ j, ∫⁻ z, (1 - F j z (K j ω)) ∂ν ∂P := by
  let Φ : (Fin m → X) × (Fin m → Y) → ℝ≥0∞ := fun q => ∏ j, (1 - F j (q.1 j) (q.2 j))
  have hΦ : Measurable Φ := Finset.measurable_fun_prod _ fun j _ => by
    have h0 : Measurable fun q : (Fin m → X) × (Fin m → Y) => (q.1 j, q.2 j) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
    have h : Measurable fun q : (Fin m → X) × (Fin m → Y) => F j (q.1 j) (q.2 j) := (hF j).comp h0
    exact h.const_sub 1
  have hZp : Measurable fun ω j => Z j ω := measurable_pi_iff.2 hZ
  have hKp : Measurable fun ω j => K j ω := measurable_pi_iff.2 hK
  have h2 : ∫⁻ ω, ∏ j, (1 - F j (Z j ω) (K j ω)) ∂P =
      ∫⁻ q, Φ q ∂((P.map fun ω j => Z j ω).prod (P.map fun ω j => K j ω)) := by
    rw [← hind.map_prod_eq_prod_map_map hZp.aemeasurable hKp.aemeasurable, lintegral_map hΦ (hZp.prodMk hKp)]
  have hP1 : IsProbabilityMeasure (P.map fun ω j => Z j ω) := (Measure.isProbabilityMeasure_map_iff hZp.aemeasurable).2 inferInstance
  have hP2 : IsProbabilityMeasure (P.map fun ω j => K j ω) := (Measure.isProbabilityMeasure_map_iff hKp.aemeasurable).2 inferInstance
  rw [h2, lintegral_prod_symm _ hΦ.aemeasurable, lintegral_map hΦ.lintegral_prod_left' hKp]
  refine lintegral_congr fun ω' => ?_
  have hΦ' : Measurable fun x : Fin m → X => Φ (x, fun j => K j ω') := hΦ.comp measurable_prodMk_right
  rw [lintegral_map hΦ' hZp]
  have hFk : ∀ j, Measurable fun z => 1 - F j z (K j ω') := fun j => by
    have h : Measurable fun z => F j z (K j ω') := (hF j).comp measurable_prodMk_right
    exact h.const_sub 1
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun j ω => 1 - F j (Z j ω) (K j ω'))
    (hZi.comp (fun j z => 1 - F j z (K j ω')) hFk) fun j => (hFk j).comp (hZ j)).trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hZl j, lintegral_map (hFk j) (hZ j)]

theorem mix [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hZ : ∀ j, Measurable (Z j))
    (hK : ∀ j, Measurable (K j)) (hZl : ∀ j, P.map (Z j) = ν) (hZi : iIndepFun Z P)
    (hind : IndepFun (fun ω j => Z j ω) (fun ω j => K j ω) P) (hF : ∀ j, Measurable (Function.uncurry (F j)))
    (hF1 : ∀ j x y, F j x y ≤ 1) {G : Fin m → Set Y} {p' δ : ℝ} (h0 : 0 ≤ p') (h1 : p' ≤ 1) (hδ : 0 ≤ δ)
    (hbad : ∀ j, P {ω | K j ω ∉ G j} ≤ ENNReal.ofReal δ)
    (hgood : ∀ j, ∀ y ∈ G j, ENNReal.ofReal p' ≤ ∫⁻ x, F j x y ∂ν) :
    ∫⁻ ω, ∏ j, (1 - F j (Z j ω) (K j ω)) ∂P ≤ ENNReal.ofReal (m * δ + (1 - p') ^ m) := by
  rw [mix_int hZ hK hZl hZi hind hF]
  have hg : ∀ j, ∀ y ∈ G j, ∫⁻ z, (1 - F j z y) ∂ν ≤ ENNReal.ofReal (1 - p') := fun j y hy => by
    have h5 : ∫⁻ z, F j z y ∂ν ≠ ⊤ := ((lintegral_mono fun z => hF1 j z y).trans_lt (by simp)).ne
    have h : Measurable fun z => F j z y := (hF j).comp measurable_prodMk_right
    rw [lintegral_sub h h5 (Filter.Eventually.of_forall fun z => hF1 j z y),
      lintegral_const, measure_univ, mul_one, ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left (hgood j y hy) _
  set B : Set Ω := ⋃ j, {ω | K j ω ∉ G j} with hB
  have h6 : ∀ ω, ∏ j, ∫⁻ z, (1 - F j z (K j ω)) ∂ν ≤ ENNReal.ofReal ((1 - p') ^ m) + B.indicator 1 ω := fun ω => by
    by_cases hT : ω ∈ B
    · rw [indicator_of_mem hT]
      refine le_trans ?_ le_add_self
      exact Finset.prod_le_one fun j _ => (lintegral_mono fun z => tsub_le_self).trans (by simp)
    · refine le_trans ?_ le_self_add
      rw [ENNReal.ofReal_pow (by linarith)]
      refine (Finset.prod_le_prod fun j _ => hg j (K j ω) ?_).trans (by simp)
      by_contra h
      exact hT (mem_iUnion.2 ⟨j, h⟩)
  have h7 : P B ≤ ENNReal.ofReal (m * δ) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hbad j).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
  refine (lintegral_mono h6).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, add_comm,
    ENNReal.ofReal_add (by positivity) (pow_nonneg (by linarith) _)]
  exact add_le_add ((lintegral_indicator_one_le _).trans h7) le_rfl

end IGBlueprint.Lib.N31_1Fin

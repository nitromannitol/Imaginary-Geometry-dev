import IGBlueprint.Lib.N25_2

/-!
# Node 25.2, (R5): variation of mixtures

* `tv_prod_slice`: `tv((α ⊗ ν).map H, (β ⊗ ν).map H') ≤ c` when every slice in the second
  coordinate is within `c`.
* `prod_map_congr`: two maps of `μ ⊗ ν` agree when their laws in the second coordinate agree for
  every first coordinate.
* `tv_mix`: for `X` independent of `Y`, the variation between the laws of `Φ(X, Y, t)` and
  `Φ'(X, Y, t)` (with an independent `t ∼ ν`) is at most the mean of the variations at fixed `Y`.
* `integral_sq_le_of_indep`: the second moment of an independent summand is at most that of the
  sum when the other summand is centred.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open IGBlueprint

section Mix

variable {X T B : Type} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace B]

theorem integrable_measure_toReal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ ω, f ω ≤ 1) :
    Integrable (fun ω => (f ω).toReal) P := by
  refine Integrable.of_bound hf.ennreal_toReal.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1 ω)

/-- **Slices**: compare products slice by slice in the second coordinate. -/
theorem tv_prod_slice {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {ν : Measure T} [IsProbabilityMeasure ν] {H H' : X × T → B} (hH : Measurable H)
    (hH' : Measurable H') {c : ℝ}
    (h : ∀ t, tv (α.map fun x => H (x, t)) (β.map fun x => H' (x, t)) ≤ c) :
    tv ((α.prod ν).map H) ((β.prod ν).map H') ≤ c := by
  apply tv_le
  intro A hA
  rw [Measure.map_apply hH hA, Measure.map_apply hH' hA, Measure.prod_apply_symm (hH hA),
    Measure.prod_apply_symm (hH' hA)]
  have ma := measurable_measure_prodMk_right (μ := α) (hH hA)
  have mb := measurable_measure_prodMk_right (μ := β) (hH' hA)
  rw [← integral_toReal ma.aemeasurable (Eventually.of_forall fun t => measure_lt_top _ _),
    ← integral_toReal mb.aemeasurable (Eventually.of_forall fun t => measure_lt_top _ _),
    ← integral_sub (integrable_measure_toReal ma fun t => prob_le_one)
      (integrable_measure_toReal mb fun t => prob_le_one)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hc : ∀ t, |(α ((fun x => (x, t)) ⁻¹' (H ⁻¹' A))).toReal -
      (β ((fun x => (x, t)) ⁻¹' (H' ⁻¹' A))).toReal| ≤ c := by
    intro t
    have e1 : α ((fun x => (x, t)) ⁻¹' (H ⁻¹' A)) = (α.map fun x => H (x, t)) A := by
      rw [Measure.map_apply (f := fun x => H (x, t)) (hH.comp measurable_prodMk_right) hA]; rfl
    have e2 : β ((fun x => (x, t)) ⁻¹' (H' ⁻¹' A)) = (β.map fun x => H' (x, t)) A := by
      rw [Measure.map_apply (f := fun x => H' (x, t)) (hH'.comp measurable_prodMk_right) hA]; rfl
    rw [e1, e2]
    exact (le_tv hA).trans (h t)
  calc ∫ t, |(α ((fun x => (x, t)) ⁻¹' (H ⁻¹' A))).toReal -
        (β ((fun x => (x, t)) ⁻¹' (H' ⁻¹' A))).toReal| ∂ν ≤ ∫ _t, c ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _)
          (integrable_const c) (Eventually.of_forall hc)
    _ = c := by simp

/-- Maps of a product agree when the laws in the second coordinate agree. -/
theorem prod_map_congr {μ : Measure X} [SFinite μ] {ν : Measure T} [SFinite ν]
    {G G' : X × T → B} (hG : Measurable G) (hG' : Measurable G')
    (h : ∀ x, ν.map (fun t => G (x, t)) = ν.map (fun t => G' (x, t))) :
    (μ.prod ν).map G = (μ.prod ν).map G' := by
  ext A hA
  rw [Measure.map_apply hG hA, Measure.map_apply hG' hA, Measure.prod_apply (hG hA),
    Measure.prod_apply (hG' hA)]
  refine lintegral_congr fun x => ?_
  have := congrArg (fun m : Measure B => m A) (h x)
  rw [Measure.map_apply (f := fun t => G (x, t)) (hG.comp measurable_prodMk_left) hA,
    Measure.map_apply (f := fun t => G' (x, t)) (hG'.comp measurable_prodMk_left) hA] at this
  exact this

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- The joint law of `(Y, (X, t))` for `X` independent of `Y` and an independent `t`. -/
theorem map_indep_triple {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure T}
    [IsProbabilityMeasure ν] {Xv : Ω → X} {Yv : Ω → Y} (hX : Measurable Xv) (hY : Measurable Yv)
    (hind : IndepFun Xv Yv P) :
    (P.prod ν).map (fun q => (Yv q.1, (Xv q.1, q.2))) =
      (P.map Yv).prod ((P.map Xv).prod ν) := by
  have h1 : P.map (fun ω => (Yv ω, Xv ω)) = (P.map Yv).prod (P.map Xv) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable).1 hind.symm
  have h2 : (P.prod ν).map (Prod.map (fun ω => (Yv ω, Xv ω)) id) =
      (P.map fun ω => (Yv ω, Xv ω)).prod ν := by
    rw [← Measure.map_prod_map _ _ (hY.prodMk hX) measurable_id, Measure.map_id]
  have h3 : (fun q : Ω × T => (Yv q.1, (Xv q.1, q.2))) =
      MeasurableEquiv.prodAssoc ∘ Prod.map (fun ω => (Yv ω, Xv ω)) id := by
    funext q; rfl
  rw [h3, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
    ((hY.prodMk hX).prodMap measurable_id), h2, h1, Measure.prodAssoc_prod]

/-- **Mixtures**: variation of laws driven by an independent coordinate. -/
theorem tv_mix {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure T} [IsProbabilityMeasure ν]
    {Xv : Ω → X} {Yv : Ω → Y} (hX : Measurable Xv) (hY : Measurable Yv)
    (hind : IndepFun Xv Yv P) {Φ Φ' : X → Y → T → B}
    (hΦ : Measurable fun p : Y × (X × T) => Φ p.2.1 p.1 p.2.2)
    (hΦ' : Measurable fun p : Y × (X × T) => Φ' p.2.1 p.1 p.2.2)
    {Q : Ω → ℝ} (hQ : Integrable Q P)
    (h : ∀ᵐ ω ∂P, tv (((P.map Xv).prod ν).map fun p => Φ p.1 (Yv ω) p.2)
      (((P.map Xv).prod ν).map fun p => Φ' p.1 (Yv ω) p.2) ≤ Q ω) :
    tv ((P.prod ν).map fun q => Φ (Xv q.1) (Yv q.1) q.2)
      ((P.prod ν).map fun q => Φ' (Xv q.1) (Yv q.1) q.2) ≤ ∫ ω, Q ω ∂P := by
  set μ := (P.map Xv).prod ν
  have hL : Measurable fun q : Ω × T => (Yv q.1, (Xv q.1, q.2)) :=
    (hY.comp measurable_fst).prodMk ((hX.comp measurable_fst).prodMk measurable_snd)
  have key : ∀ {F : X → Y → T → B}, Measurable (fun p : Y × (X × T) => F p.2.1 p.1 p.2.2) →
      ∀ A, MeasurableSet A → ((P.prod ν).map fun q => F (Xv q.1) (Yv q.1) q.2) A =
        ∫⁻ ω, (μ.map fun p => F p.1 (Yv ω) p.2) A ∂P := by
    intro F hF A hA
    have e : (fun q : Ω × T => F (Xv q.1) (Yv q.1) q.2) =
        (fun p : Y × (X × T) => F p.2.1 p.1 p.2.2) ∘ fun q => (Yv q.1, (Xv q.1, q.2)) := rfl
    rw [e, ← Measure.map_map hF hL, map_indep_triple hX hY hind,
      Measure.map_apply hF hA, Measure.prod_apply (hF hA),
      lintegral_map (measurable_measure_prodMk_left (hF hA)) hY]
    refine lintegral_congr fun ω => ?_
    rw [Measure.map_apply (f := fun p : X × T => F p.1 (Yv ω) p.2)
      (hF.comp measurable_prodMk_left) hA]
    rfl
  apply tv_le
  intro A hA
  rw [key hΦ A hA, key hΦ' A hA]
  have hm : ∀ {F : X → Y → T → B}, Measurable (fun p : Y × (X × T) => F p.2.1 p.1 p.2.2) →
      Measurable fun ω => (μ.map fun p => F p.1 (Yv ω) p.2) A := by
    intro F hF
    have e : (fun ω => (μ.map fun p => F p.1 (Yv ω) p.2) A) =
        (fun y => μ (Prod.mk y ⁻¹' ((fun p : Y × (X × T) => F p.2.1 p.1 p.2.2) ⁻¹' A))) ∘ Yv := by
      funext ω
      simp only [Function.comp_apply]
      rw [Measure.map_apply (f := fun p : X × T => F p.1 (Yv ω) p.2)
        (hF.comp measurable_prodMk_left) hA]
      rfl
    rw [e]
    exact (measurable_measure_prodMk_left (hF hA)).comp hY
  rw [← integral_toReal (hm hΦ).aemeasurable (Eventually.of_forall fun t => measure_lt_top _ _),
    ← integral_toReal (hm hΦ').aemeasurable (Eventually.of_forall fun t => measure_lt_top _ _),
    ← integral_sub (integrable_measure_toReal (hm hΦ) fun t => prob_le_one)
      (integrable_measure_toReal (hm hΦ') fun t => prob_le_one)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _) hQ ?_
  filter_upwards [h] with ω hω
  exact (le_tv hA).trans hω

end Mix

/-- **Independent summand**: `E[Y²] ≤ E[X²]` when `X = Y + Z`, `Z` centred and independent. -/
theorem integral_sq_le_of_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P)
    (hZ0 : ∫ ω, Z ω ∂P = 0) (hind : IndepFun Y Z P) (hdec : ∀ᵐ ω ∂P, X ω = Y ω + Z ω) :
    MemLp Y 2 P ∧ ∫ ω, Y ω ^ 2 ∂P ≤ ∫ ω, X ω ^ 2 ∂P := by
  have hYeq : Y =ᵐ[P] X - Z := by
    filter_upwards [hdec] with ω hω
    simp only [Pi.sub_apply, hω]; ring
  have hYL : MemLp Y 2 P := (hX.sub hZ).ae_eq hYeq.symm
  refine ⟨hYL, ?_⟩
  have hYZ : ∫ ω, Y ω * Z ω ∂P = 0 := by
    have := hind.integral_mul_eq_mul_integral hYL.aestronglyMeasurable hZ.aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, hZ0, mul_zero]
  have hXae : (fun ω => X ω ^ 2) =ᵐ[P] fun ω => Y ω ^ 2 + 2 * (Y ω * Z ω) + Z ω ^ 2 := by
    filter_upwards [hdec] with ω hω
    rw [hω]; ring
  have i1 : Integrable (fun ω => Y ω ^ 2) P := hYL.integrable_sq
  have i2 : Integrable (fun ω => 2 * (Y ω * Z ω)) P := (hYL.integrable_mul hZ).const_mul 2
  have i3 : Integrable (fun ω => Z ω ^ 2) P := hZ.integrable_sq
  have hexp : ∫ ω, X ω ^ 2 ∂P = ∫ ω, Y ω ^ 2 ∂P + ∫ ω, Z ω ^ 2 ∂P := by
    rw [integral_congr_ae hXae]
    have e1 : ∫ ω, (Y ω ^ 2 + 2 * (Y ω * Z ω) + Z ω ^ 2) ∂P =
        ∫ ω, (Y ω ^ 2 + 2 * (Y ω * Z ω)) ∂P + ∫ ω, Z ω ^ 2 ∂P := integral_add (i1.add i2) i3
    have e2 : ∫ ω, (Y ω ^ 2 + 2 * (Y ω * Z ω)) ∂P =
        ∫ ω, Y ω ^ 2 ∂P + ∫ ω, 2 * (Y ω * Z ω) ∂P := integral_add i1 i2
    rw [e1, e2, integral_const_mul, hYZ, mul_zero, add_zero]
  have hZsq : 0 ≤ ∫ ω, Z ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

end IGBlueprint.Lib.N25_2

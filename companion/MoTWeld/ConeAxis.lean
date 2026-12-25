import MoTWeld.Defs
import MoT.S15O3F
import MoT.S04L1
import MoT.S04L4
import MoT.S07EA

/-!
# The axis of the thin cone is the radial path of the last-zero chart, turned

* `axis_law`: the law of the axis of Section 76 is the image of the law of a two-sided path under `axis`.
* `axis_lastZero`: `axis b (-x)` is the last-zero path of `MoT`.
* `lastZero_good`: this path has cubic growth, so the cone in the last-zero chart is in `H^{-1/8}_loc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.ThinCone

open MoT.S06O2

/-- The conditioned motion behind a two-sided path. -/
def cond (m : ℝ) (b : Fin 3 → MoT.HalfPath) : MoT.HalfPath := ⟨condPos 1 m b, continuous_condPos 1 m b⟩

/-- The axis of Section 76 made of the motions of `MoT`. -/
def axis (m : ℝ) (b : TwoSided) : C(ℝ, ℝ) := coneAxis b.1 (cond m b.2.1) m

theorem coneAxis_apply {B X : C(ℝ≥0, ℝ)} (h : X 0 = B 0) (m x : ℝ) :
    coneAxis B X m x = if 0 ≤ x then B x.toNNReal - m * x else X (-x).toNNReal := by
  have hc : Continuous fun x : ℝ => if 0 ≤ x then B x.toNNReal - m * x else X (-x).toNNReal := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id fun x hx => ?_
    have hx' : (0 : ℝ) = x := hx
    subst hx'
    simp [h]
  unfold coneAxis
  simp only [dite_eq_left hc, ContinuousMap.coe_mk]

/-- `coneAxis` is measurable for motions which start at one point. -/
theorem aemeasurable_coneAxis (m : ℝ) {μ : Measure (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))} (h : ∀ᵐ b ∂μ, b.2 0 = b.1 0) :
    AEMeasurable (fun b => coneAxis b.1 b.2 m) μ := by
  have he : ∀ t : ℝ≥0, Measurable fun w : C(ℝ≥0, ℝ) => w t := fun t => ContinuousMap.measurable_eval t
  have hS : MeasurableSet {b : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) | b.2 0 = b.1 0} :=
    measurableSet_eq_fun ((he 0).comp measurable_snd) ((he 0).comp measurable_fst)
  refine ⟨fun b => if b.2 0 = b.1 0 then coneAxis b.1 b.2 m else 0, ContinuousMap.measurable_iff_eval.2 fun x => ?_, ?_⟩
  · have e : (fun b : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => (if b.2 0 = b.1 0 then coneAxis b.1 b.2 m else 0 : C(ℝ, ℝ)) x) = fun b =>
        if b.2 0 = b.1 0 then (if 0 ≤ x then b.1 x.toNNReal - m * x else b.2 (-x).toNNReal) else 0 := by
      funext b
      by_cases hb : b.2 0 = b.1 0
      · rw [ite_eq_left hb, ite_eq_left hb, coneAxis_apply hb]
      · rw [ite_eq_right hb, ite_eq_right hb]; rfl
    rw [e]
    refine Measurable.ite hS ?_ measurable_const
    by_cases hx : 0 ≤ x
    · simp only [ite_eq_left hx]; exact ((he _).comp measurable_fst).sub_const _
    · simp only [ite_eq_right hx]; exact (he _).comp measurable_snd
  · filter_upwards [h] with b hb
    rw [ite_eq_left hb]

theorem measurable_cond (m : ℝ) : Measurable (cond m) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (measurable_condPos 1 m).comp (measurable_id.prodMk measurable_const)

theorem cond_zero {m : ℝ} {b : TwoSided} (hb : GoodTwo b) : cond m b.2.1 0 = b.1 0 := by
  rw [hb.1.1]; exact (condPos_good (v := 1) (d := m) zero_le_one hb.2.1).1

theorem measurable_pair (m : ℝ) : Measurable fun b : TwoSided => (b.1, cond m b.2.1) :=
  measurable_fst.prodMk ((measurable_cond m).comp measurable_snd.fst)

/-- The two motions of the axis. -/
theorem pair_law (m : ℝ) : twoSided.map (fun b : TwoSided => (b.1, cond m b.2.1)) = wiener.prod (Lev.condPosLaw 1 m) := by
  have h1 : (((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)).map fun q => cond m q.1) =
      Lev.condPosLaw 1 m := by
    rw [← S04L1.map_condPos 1 m]
    have h2 := (measurePreserving_fst (μ := Measure.pi fun _ : Fin 3 => wiener) (ν := Measure.pi fun _ : Fin 3 => wiener)).map_eq
    have h3 := Measure.map_map (μ := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener))
      (measurable_cond m) measurable_fst
    rw [h2] at h3
    exact h3.symm
  have h4 := Measure.map_prod_map wiener ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener))
    (measurable_id (α := MoT.HalfPath)) ((measurable_cond m).comp (measurable_fst (α := Fin 3 → MoT.HalfPath) (β := Fin 3 → MoT.HalfPath)))
  rw [Measure.map_id] at h4
  exact h4.symm.trans (by rw [← h1]; rfl)

theorem aemeasurable_axis (m : ℝ) : AEMeasurable (axis m) twoSided := by
  have h : ∀ᵐ b ∂twoSided.map (fun b : TwoSided => (b.1, cond m b.2.1)), b.2 0 = b.1 0 := by
    refine (ae_map_iff (measurable_pair m).aemeasurable ?_).2 (ae_goodTwo.mono fun b hb => cond_zero hb)
    exact measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) ((ContinuousMap.measurable_eval 0).comp measurable_fst)
  exact (aemeasurable_coneAxis m h).comp_measurable (measurable_pair m)

/-- A Brownian law on paths is Wiener measure. -/
theorem brown_eq {B : Measure C(ℝ≥0, ℝ)} (hB : IsBrownianReal (fun t (a : C(ℝ≥0, ℝ)) => a t) B) : B = wiener := by
  have h := (S07E.law_path hB).2
  have e : (fun ω : C(ℝ≥0, ℝ) => (Lev.toC (fun t => ω t) : MoT.HalfPath)) = id := by
    funext ω; ext t; exact S04L2.toC_apply ω.continuous t
  rw [e, Measure.map_id] at h
  exact h

/-- **The law of the axis of Section 76.** -/
theorem axis_law (m : ℝ) : (wiener.prod (Lev.condPosLaw 1 m)).map (fun b => coneAxis b.1 b.2 m) = twoSided.map (axis m) := by
  have h : ∀ᵐ b ∂twoSided.map (fun b : TwoSided => (b.1, cond m b.2.1)), b.2 0 = b.1 0 := by
    refine (ae_map_iff (measurable_pair m).aemeasurable ?_).2 (ae_goodTwo.mono fun b hb => cond_zero hb)
    exact measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) ((ContinuousMap.measurable_eval 0).comp measurable_fst)
  rw [← pair_law m]
  exact AEMeasurable.map_map_of_aemeasurable (aemeasurable_coneAxis m h) (measurable_pair m).aemeasurable

/-- **The axis, turned, is the last-zero path.** -/
theorem axis_lastZero {m : ℝ} {b : TwoSided} (hb : GoodTwo b) (x : ℝ) : axis m b (-x) = Anc.lastZero 1 m b x := by
  have h0 := cond_zero (m := m) hb
  unfold axis
  rw [coneAxis_apply h0]
  unfold Anc.lastZero
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), Real.sqrt_one]; ring
  · have h1 : condPos 1 m b.2.1 0 = b.1 0 := h0
    simp [h1]
  · rw [ite_eq_right (by linarith), ite_eq_left hx.le, neg_neg]; rfl

theorem lastZero_good (m : ℝ) {b : TwoSided} (hb : GoodTwo b) : GoodPath (Anc.lastZero 1 m b) := by
  obtain ⟨hc0, C', hC', hc⟩ := condPos_good (v := 1) (d := m) zero_le_one hb.2.1
  obtain ⟨h0, C, hC, h⟩ := hb.1
  have e : Anc.lastZero 1 m b = fun x => if 0 ≤ x then (fun t => condPos 1 m b.2.1 t) x.toNNReal else
      (fun t : ℝ≥0 => b.1 t - m * t) (-x).toNNReal := by
    funext x; unfold Anc.lastZero
    split_ifs with hx
    · rfl
    · simp only [Real.coe_toNNReal _ (by linarith : 0 ≤ -x), Real.sqrt_one]; ring
  rw [e]
  refine glue_good (r := fun t => condPos 1 m b.2.1 t) (l := fun t : ℝ≥0 => b.1 t - m * t)
    (continuous_condPos _ _ _) (by fun_prop) hc0 (by simp [h0]) ⟨C', hC', hc⟩ ⟨C + |m|, by positivity, fun t => ?_⟩
  have ht : (0 : ℝ) ≤ t := t.2
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ht, add_mul]
  have : (t : ℝ) ≤ (1 + t) ^ 3 := by nlinarith [pow_nonneg ht 3, pow_nonneg ht 2]
  gcongr
  exact h t

/-- The cone in the last-zero chart. -/
def lastCone (γ m : ℝ) (p : TwoSided × PlaneField) : PlaneField := radField γ (Anc.lastZero 1 m p.1) p.2

/-- A path read at the turned time. -/
theorem measurable_turn {Ω : Type} [MeasurableSpace Ω] {A : Ω → C(ℝ, ℝ)} (hA : Measurable A) :
    Measurable fun q : Ω × ℝ => A q.1 (-q.2) := by
  have h1 : Measurable fun q : C(ℝ, ℝ) × ℝ => q.1 q.2 := (continuous_eval : Continuous fun q : C(ℝ, ℝ) × ℝ => q.1 q.2).measurable
  have h2 : Measurable fun q : Ω × ℝ => (A q.1, -q.2) := (hA.comp measurable_fst).prodMk measurable_snd.neg
  exact h1.comp h2

theorem aemeasurable_lastCone (γ m : ℝ) : AEMeasurable (lastCone γ m) (fieldSample ⊤ latC) := by
  obtain ⟨A, hA, hAe⟩ := aemeasurable_axis m
  have h0 : ∀ᵐ p ∂fieldSample ⊤ latC, (fun x => A p.1 (-x)) = Anc.lastZero 1 m p.1 := by
    filter_upwards [SRO3.ae_good_sample latC, Measure.quasiMeasurePreserving_fst.ae hAe] with p h1 h2
    funext x
    rw [← h2, axis_lastZero h1]
  have h1 : AEMeasurable (fun p : TwoSided × PlaneField => radField γ (fun x => A p.1 (-x)) p.2) (fieldSample ⊤ latC) := by
    refine SRO3.aemeasurable_radField (X := fun p : TwoSided × PlaneField => fun x => A p.1 (-x)) γ
      (measurable_turn (hA.comp measurable_fst)) measurable_snd ?_
    filter_upwards [h0, SRO3.ae_good_sample latC] with p h2 h3
    rw [h2]
    exact lastZero_good m h3
  refine h1.congr (h0.mono fun p h => ?_)
  show radField γ (fun x => A p.1 (-x)) p.2 = _
  rw [h]; rfl

theorem lastCone_neg (γ m : ℝ) : ∀ᵐ p ∂fieldSample ⊤ latC, NegSobolev (1 / 8) (lastCone γ m p) := by
  filter_upwards [SRO3.ae_good_sample latC, Measure.quasiMeasurePreserving_snd.ae S15O3.ae_latC] with p h1 h2
  exact S15O3.radField_neg γ (lastZero_good m h1) h2

end MoT.Weld.ThinCone

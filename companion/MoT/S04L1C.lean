import MoT.S04L1A
import MoT.S04L1B

/-!
# L1, part C: the motion in space and its Markov property

`pth v d z w` is the radial path of `z + √v W + d t e₁`; `En v d z G` its expectation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

abbrev W3 : Measure (HalfPath × HalfPath × HalfPath) := Lev.wiener.prod (Lev.wiener.prod Lev.wiener)

/-- The radial path from the point `z`. -/
def pth (v d : ℝ) (z : ℝ × ℝ × ℝ) (w : HalfPath × HalfPath × HalfPath) : HalfPath :=
  ⟨fun t => nrm (z.1 + √v * w.1 t + d * t, z.2.1 + √v * w.2.1 t, z.2.2 + √v * w.2.2 t), by unfold nrm; fun_prop⟩

theorem measurable_nrm : Measurable nrm := by unfold nrm; fun_prop

theorem measurable_pth (v d : ℝ) : Measurable fun p : (ℝ × ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => pth v d p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h1 : Measurable fun p : (ℝ × ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => p.2.1 t :=
    (measurable_eval t).comp (by fun_prop)
  have h2 : Measurable fun p : (ℝ × ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => p.2.2.1 t :=
    (measurable_eval t).comp (by fun_prop)
  have h3 : Measurable fun p : (ℝ × ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => p.2.2.2 t :=
    (measurable_eval t).comp (by fun_prop)
  exact measurable_nrm.comp (by fun_prop)

theorem measurable_pth_comp (v d : ℝ) {α : Type*} [MeasurableSpace α] {f : α → ℝ × ℝ × ℝ}
    {g : α → HalfPath × HalfPath × HalfPath} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => pth v d (f a) (g a) := (measurable_pth v d).comp (hf.prodMk hg)

/-- Expectation for the radial path from `z`. -/
def En (v d : ℝ) (z : ℝ × ℝ × ℝ) (G : HalfPath → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ w, G (pth v d z w) ∂W3

theorem measurable_En (v d : ℝ) {α : Type*} [MeasurableSpace α] {f : α → ℝ × ℝ × ℝ} (hf : Measurable f)
    {G : α × HalfPath → ℝ≥0∞} (hG : Measurable G) : Measurable fun a => En v d (f a) fun w => G (a, w) := by
  have : Measurable fun p : α × (HalfPath × HalfPath × HalfPath) => G (p.1, pth v d (f p.1) p.2) :=
    hG.comp (measurable_fst.prodMk ((measurable_pth v d).comp ((hf.comp measurable_fst).prodMk measurable_snd)))
  exact this.lintegral_prod_right'

/-! ## The values at a time and the increments afterwards -/

theorem measurePreserving_comm4 {A A' B B' : Type*} [MeasurableSpace A] [MeasurableSpace A'] [MeasurableSpace B]
    [MeasurableSpace B'] (a : Measure A) (a' : Measure A') (b : Measure B) (b' : Measure B') [SFinite a] [SFinite a']
    [SFinite b] [SFinite b'] :
    MeasurePreserving (fun p : (A × A') × (B × B') => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((a.prod a').prod (b.prod b')) ((a.prod b).prod (a'.prod b')) := by
  have hm : Measurable fun p : (A × A') × (B × B') => ((p.1.1, p.2.1), (p.1.2, p.2.2)) := by fun_prop
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have h1 : Measurable fun p : (A × A') × (B × B') => f ((p.1.1, p.2.1), (p.1.2, p.2.2)) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_prod _ h1.aemeasurable, lintegral_prod _ h1.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hf.aemeasurable, lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun x => ?_
  have e1 : ∀ x', ∫⁻ y, f ((x, y.1), (x', y.2)) ∂b.prod b' = ∫⁻ y, ∫⁻ y', f ((x, y), (x', y')) ∂b' ∂b := fun x' =>
    lintegral_prod _ (hf.comp (by fun_prop)).aemeasurable
  have e2 : ∀ y, ∫⁻ q, f ((x, y), q) ∂a'.prod b' = ∫⁻ x', ∫⁻ y', f ((x, y), (x', y')) ∂b' ∂a' := fun y =>
    lintegral_prod _ (hf.comp (by fun_prop)).aemeasurable
  simp only [e1, e2]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  have h3 : Measurable fun q : (A' × B) × B' => f ((x, q.1.2), (q.1.1, q.2)) := hf.comp (by fun_prop)
  exact h3.lintegral_prod_right'

theorem measurePreserving_eval_incr (T : ℝ≥0) :
    MeasurePreserving (fun w : HalfPath => (w T, incr T w)) Lev.wiener ((gaussianReal 0 T).prod Lev.wiener) := by
  have hm : Measurable fun w : HalfPath => (w T, incr T w) := (measurable_eval T).prodMk (measurable_incr T)
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hm, lintegral_prod _ hf.aemeasurable, lintegral_eval_incr T hf]

/-- The increments of the three paths. -/
def incr3 (T : ℝ≥0) (w : HalfPath × HalfPath × HalfPath) : HalfPath × HalfPath × HalfPath :=
  (incr T w.1, incr T w.2.1, incr T w.2.2)

theorem measurePreserving3 (T : ℝ≥0) :
    MeasurePreserving (fun w : HalfPath × HalfPath × HalfPath => ((w.1 T, w.2.1 T, w.2.2 T), incr3 T w)) W3
      (((gaussianReal 0 T).prod ((gaussianReal 0 T).prod (gaussianReal 0 T))).prod W3) := by
  have h := measurePreserving_eval_incr T
  have h2 := (measurePreserving_comm4 _ _ _ _).comp (h.prod h)
  exact (measurePreserving_comm4 _ _ _ _).comp (h.prod h2)

theorem gKer_eq {v : ℝ} (hv : 0 < v) (t : ℝ≥0) (m y : ℝ) :
    gaussianPDF m (v.toNNReal * t) y = ENNReal.ofReal (gKer v t (y - m)) := by
  rw [gaussianPDF, gaussianPDFReal, gKer, NNReal.coe_mul, Real.coe_toNNReal v hv.le]

theorem measurable_gKer (v t : ℝ) : Measurable (gKer v t) := by unfold gKer; fun_prop

theorem gKer_nonneg (v t z : ℝ) : 0 ≤ gKer v t z := by unfold gKer; positivity

theorem measurePreserving_gauss {v : ℝ} (hv : 0 < v) {t : ℝ≥0} (ht : 0 < t) (m : ℝ) :
    MeasurePreserving (fun c => m + √v * c) (gaussianReal 0 t)
      (volume.withDensity fun y => ENNReal.ofReal (gKer v t (y - m))) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 : (fun c => m + √v * c) = (fun c => m + c) ∘ fun c => √v * c := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
  have hvar : NNReal.mk (√v ^ 2) (sq_nonneg _) = v.toNNReal :=
    NNReal.eq (by rw [Real.coe_toNNReal v hv.le]; exact Real.sq_sqrt hv.le)
  rw [hvar, mul_zero, zero_add, gaussianReal_of_var_ne_zero]
  · congr 1; funext y; exact gKer_eq hv t m y
  · exact mul_ne_zero (Real.toNNReal_pos.2 hv).ne' ht.ne'

/-- The heat kernel in space, with drift. -/
def heat (v d t : ℝ) (ζ : ℝ × ℝ × ℝ) : ℝ := gKer v t (ζ.1 - d * t) * (gKer v t ζ.2.1 * gKer v t ζ.2.2)

theorem measurable_heat (v d t : ℝ) : Measurable (heat v d t) := by
  have h := measurable_gKer v t
  unfold heat
  exact (h.comp (by fun_prop)).mul ((h.comp (by fun_prop)).mul (h.comp (by fun_prop)))

theorem measurePreserving_gauss3 {v : ℝ} (hv : 0 < v) (d : ℝ) {t : ℝ≥0} (ht : 0 < t) (z : ℝ × ℝ × ℝ) :
    MeasurePreserving (fun c : ℝ × ℝ × ℝ => (z.1 + √v * c.1 + d * t, z.2.1 + √v * c.2.1, z.2.2 + √v * c.2.2))
      ((gaussianReal 0 t).prod ((gaussianReal 0 t).prod (gaussianReal 0 t)))
      (volume.withDensity fun y => ENNReal.ofReal (heat v d t (y - z))) := by
  have h := (measurePreserving_gauss hv ht (z.1 + d * t)).prod
    ((measurePreserving_gauss hv ht z.2.1).prod (measurePreserving_gauss hv ht z.2.2))
  have hg : ∀ m, Measurable fun y => ENNReal.ofReal (gKer v t (y - m)) := fun m =>
    ((measurable_gKer v t).comp (by fun_prop)).ennreal_ofReal
  have hg2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (gKer v t (q.1 - z.2.1)) * ENNReal.ofReal (gKer v t (q.2 - z.2.2)) :=
    ((hg _).comp measurable_fst).mul ((hg _).comp measurable_snd)
  rw [prod_withDensity (hg _) (hg _), prod_withDensity (hg _) hg2] at h
  have e1 : (fun c : ℝ × ℝ × ℝ => (z.1 + √v * c.1 + d * t, z.2.1 + √v * c.2.1, z.2.2 + √v * c.2.2)) =
      Prod.map (fun c => z.1 + d * t + √v * c) (Prod.map (fun c => z.2.1 + √v * c) fun c => z.2.2 + √v * c) := by
    funext c
    simp only [Prod.map, Prod.mk.injEq, and_true]
    ring
  have e2 : (fun y : ℝ × ℝ × ℝ => ENNReal.ofReal (heat v d t (y - z))) = fun y => ENNReal.ofReal (gKer v t (y.1 - (z.1 + d * t))) *
        (ENNReal.ofReal (gKer v t (y.2.1 - z.2.1)) * ENNReal.ofReal (gKer v t (y.2.2 - z.2.2))) := by
    funext y
    rw [← ENNReal.ofReal_mul (gKer_nonneg _ _ _), ← ENNReal.ofReal_mul (gKer_nonneg _ _ _), heat]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_sub]
  rw [e1, e2]
  exact h

theorem shift_pth (v d : ℝ) (z : ℝ × ℝ × ℝ) (t : ℝ≥0) (w : HalfPath × HalfPath × HalfPath) :
    shiftPath t (pth v d z w) =
      pth v d (z.1 + √v * w.1 t + d * t, z.2.1 + √v * w.2.1 t, z.2.2 + √v * w.2.2 t) (incr3 t w) := by
  ext u
  simp only [shiftPath, pth, incr3, incr, ContinuousMap.coe_mk, NNReal.coe_add]
  congr 1
  ext <;> simp <;> ring

/-- The Markov property of the motion in space, at a fixed time. -/
theorem En_markov {v : ℝ} (hv : 0 < v) (d : ℝ) {t : ℝ≥0} (ht : 0 < t) (z : ℝ × ℝ × ℝ)
    {Φ : ℝ × HalfPath → ℝ≥0∞} (hΦ : Measurable Φ) :
    En v d z (fun w => Φ (w t, shiftPath t w)) =
      ∫⁻ y, ENNReal.ofReal (heat v d t (y - z)) * En v d y fun w => Φ (nrm y, w) := by
  have hK : Measurable fun p : (ℝ × ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => Φ (nrm p.1, pth v d p.1 p.2) :=
    hΦ.comp ((measurable_nrm.comp measurable_fst).prodMk (measurable_pth v d))
  have hE : Measurable fun y => En v d y fun w => Φ (nrm y, w) := hK.lintegral_prod_right'
  have hden : Measurable fun y => ENNReal.ofReal (heat v d t (y - z)) :=
    ((measurable_heat v d t).comp (by fun_prop)).ennreal_ofReal
  have hg := measurePreserving_gauss3 hv d ht z
  have hK2 : Measurable fun p : (ℝ × ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) =>
      (fun q : (ℝ × ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => Φ (nrm q.1, pth v d q.1 q.2))
        ((z.1 + √v * p.1.1 + d * t, z.2.1 + √v * p.1.2.1, z.2.2 + √v * p.1.2.2), p.2) := hK.comp (by fun_prop)
  calc En v d z (fun w => Φ (w t, shiftPath t w))
      = ∫⁻ w, (fun p : (ℝ × ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) =>
          (fun q : (ℝ × ℝ × ℝ) × (HalfPath × HalfPath × HalfPath) => Φ (nrm q.1, pth v d q.1 q.2))
        ((z.1 + √v * p.1.1 + d * t, z.2.1 + √v * p.1.2.1, z.2.2 + √v * p.1.2.2), p.2))
          ((w.1 t, w.2.1 t, w.2.2 t), incr3 t w) ∂W3 := by
        unfold En
        refine lintegral_congr fun w => ?_
        dsimp only
        rw [shift_pth]; rfl
    _ = ∫⁻ c, En v d (z.1 + √v * c.1 + d * t, z.2.1 + √v * c.2.1, z.2.2 + √v * c.2.2)
          (fun w => Φ (nrm (z.1 + √v * c.1 + d * t, z.2.1 + √v * c.2.1, z.2.2 + √v * c.2.2), w))
          ∂((gaussianReal 0 t).prod ((gaussianReal 0 t).prod (gaussianReal 0 t))) := by
        rw [(measurePreserving3 t).lintegral_comp hK2, lintegral_prod _ hK2.aemeasurable]
        rfl
    _ = ∫⁻ y, En v d y (fun w => Φ (nrm y, w)) ∂(volume.withDensity fun y => ENNReal.ofReal (heat v d t (y - z))) :=
        hg.lintegral_comp hE
    _ = _ := lintegral_withDensity_eq_lintegral_mul _ hden hE

end MoT.S04L1

import MoT.S04B2A
import MoT.SrfLaws
import MoT.S04L2

/-!
# B2, part F: the left half of the excursion at its last visit (Lemma 4.1), and shifts of the maximum
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04B2

open S04L1 S04L2 QuantumZipper.Williams

/-- The maximum plus `b`. -/
theorem lintegral_maxInt_add (v c b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ m, f (m + b) ∂maxInt v c = ENNReal.ofReal (Real.exp (2 * c * b / v)) * ∫⁻ m, f m ∂maxInt v c := by
  have hd : Measurable fun m : ℝ => ENNReal.ofReal (2 * c / v * Real.exp (-(2 * c / v) * m)) := by fun_prop
  have hfb : Measurable fun m => f (m + b) := hf.comp (measurable_add_const b)
  rw [maxInt, lintegral_withDensity_eq_lintegral_mul _ hd hfb, lintegral_withDensity_eq_lintegral_mul _ hd hf,
    ← lintegral_const_mul _ (hd.mul hf), ← lintegral_add_right_eq_self
      (fun m => ENNReal.ofReal (Real.exp (2 * c * b / v)) *
        ((fun m : ℝ => ENNReal.ofReal (2 * c / v * Real.exp (-(2 * c / v) * m))) * f) m) b]
  refine lintegral_congr fun m => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 2
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem map_maxInt_add (v c b : ℝ) : (maxInt v c).map (· + b) = ENNReal.ofReal (Real.exp (2 * c * b / v)) • maxInt v c := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (measurable_add_const b), lintegral_maxInt_add v c b hf, lintegral_smul_measure, smul_eq_mul]

/-- The maximum given that it is at least `r`. -/
theorem lintegral_maxInt_Ici (v c r : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ m in Ici r, f (m - r) ∂maxInt v c = ENNReal.ofReal (Real.exp (-(2 * c * r / v))) * ∫⁻ a in Ici 0, f a ∂maxInt v c := by
  have h := lintegral_maxInt_add v c (-r) (hf.indicator (measurableSet_Ici (a := (0 : ℝ))))
  rw [lintegral_indicator measurableSet_Ici, show 2 * c * -r / v = -(2 * c * r / v) by ring] at h
  rw [← h, ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun m => ?_
  by_cases hm : r ≤ m
  · rw [indicator_of_mem (show m ∈ Ici r from hm), indicator_of_mem (show m + -r ∈ Ici 0 by simp only [mem_Ici]; linarith), sub_eq_add_neg]
  · rw [indicator_of_notMem (show m ∉ Ici r from hm), indicator_of_notMem (by simp only [mem_Ici]; push Not at hm ⊢; linarith)]

/-- The part after the first hit: the left half read backwards from its last visit to `a`, then the right half, minus `a`. -/
def yy (q : ℝ × (ℝ≥0 × HalfPath) × HalfPath) : HalfPath := ⟨fun u => q.2.1.2 u + q.2.2 (u - q.2.1.1) - q.1, by fun_prop⟩

theorem continuous_yy : Continuous yy := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ × (ℝ≥0 × HalfPath) × HalfPath) × ℝ≥0 => p.1.2.1.2 p.2 + p.1.2.2 (p.2 - p.1.2.1.1) - p.1.1
  fun_prop

theorem measurable_splitP2 : Measurable fun q : ℝ × HalfPath => splitP q.1 q.2 := by
  have h0 := measurable_lastPass (f := fun (q : ℝ × HalfPath) t => q.2 t - q.1)
    (fun q => q.2.continuous.sub continuous_const) (fun t => ((measurable_evalP t).comp measurable_snd).sub measurable_fst)
  have hL : Measurable fun q : ℝ × HalfPath => Lev.lastVisit q.2 q.1 := by
    simpa only [lastPass, sub_eq_zero, Lev.lastVisit] using h0
  have h1 : Measurable fun q : ℝ × HalfPath => (Lev.lastVisit q.2 q.1, q.2) := hL.prodMk measurable_snd
  have hc : Continuous fun q : ℝ × ℝ≥0 × HalfPath => fwdT q.1 q.2 := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous fun p : (ℝ × ℝ≥0 × HalfPath) × ℝ≥0 => p.1.2.2 (p.1.2.1 + p.2) - p.1.1
    fun_prop
  exact (hL.prodMk (continuous_backT.measurable.comp h1)).prodMk (hc.measurable.comp (measurable_fst.prodMk h1))

/-- The two parts of an excursion of height `a` above the level, seen from the first hit of the level, are a measurable function of `a` and the
two halves. -/
def pt (q : ℝ × HalfPath × HalfPath) : HalfPath × HalfPath := (yy (q.1, (splitP q.1 q.2.1).1, q.2.2), (splitP q.1 q.2.1).2)

theorem measurable_pt : Measurable pt := by
  have h : Measurable fun q : ℝ × HalfPath × HalfPath => splitP q.1 q.2.1 :=
    measurable_splitP2.comp (measurable_fst.prodMk measurable_snd.fst)
  exact (continuous_yy.measurable.comp (measurable_fst.prodMk (h.fst.prodMk measurable_snd.snd))).prodMk h.snd

theorem yy_stopP (v d a : ℝ) (w y : HalfPath) :
    yy (a, stopP (lin v d a w), y) = gl (hit a (lin v d 0 w), lin v d 0 w, y) := by
  have hadd : ∀ t, lin v d a w t = lin v d 0 w t + a := fun t => by simp only [lin, ContinuousMap.coe_mk]; ring
  have hT : Lev.hitZero (lin v d a w) = hit a (lin v d 0 w) := by
    show sInf {t | lin v d a w t = 0} = sInf {t | lin v d 0 w t = -a}
    congr 1; ext t
    simp only [mem_ofPred_eq, hadd]
    exact eq_neg_iff_add_eq_zero.symm
  ext u
  show lin v d a w (min u (Lev.hitZero (lin v d a w))) + y (u - Lev.hitZero (lin v d a w)) - a =
    lin v d 0 w (min u (hit a (lin v d 0 w))) + y (u - hit a (lin v d 0 w))
  rw [hT, hadd]; ring

/-- **Lemma 4.1 for the left half**: backwards from the last visit to `a` it is the motion with drift `-c` until it hits `-a`; the rest is
`R^{v,c}`, independent. -/
theorem lintegral_pt {v c a : ℝ} (hv : 0 < v) (hc : 0 < c) (ha : 0 < a) {Ψ : HalfPath × HalfPath → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ R, Ψ (pt (a, R)) ∂(Lev.condPosLaw v c).prod (Lev.condPosLaw v c) =
      ∫⁻ p, ∫⁻ z, Ψ (gl (hit a p.1, p.1, p.2), z) ∂Lev.condPosLaw v c ∂(Lev.driftLaw v (-c) 0).prod (Lev.condPosLaw v c) := by
  set C := Lev.condPosLaw v c
  have hL := (last_passage hv hc.le ha).2
  rw [← splitP_eq] at hL
  have hm1 : Measurable fun R : HalfPath × HalfPath => Ψ (pt (a, R)) := hΨ.comp (measurable_pt.comp measurable_prodMk_left)
  have hyy : Measurable fun p : ((ℝ≥0 × HalfPath) × HalfPath) × HalfPath => Ψ (yy (a, p.1.1, p.2), p.1.2) :=
    hΨ.comp ((continuous_yy.measurable.comp (measurable_const.prodMk (measurable_fst.fst.prodMk measurable_snd))).prodMk measurable_fst.snd)
  have hgl : Measurable fun p : HalfPath × HalfPath => gl (hit a p.1, p.1, p.2) :=
    continuous_gl.measurable.comp (((measurable_hit a).comp measurable_fst).prodMk measurable_id)
  have hg2 : Measurable fun q : (HalfPath × HalfPath) × HalfPath => Ψ (gl (hit a q.1.1, q.1.1, q.1.2), q.2) :=
    hΨ.comp ((hgl.comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_prod_symm _ hm1.aemeasurable, lintegral_prod_symm _ hg2.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun y => ?_
  have h1 : Measurable fun p : (ℝ≥0 × HalfPath) × HalfPath => Ψ (yy (a, p.1, y), p.2) := hyy.comp measurable_prodMk_right
  have e1 : ∫⁻ x, Ψ (pt (a, x, y)) ∂C = ∫⁻ p, Ψ (yy (a, p.1, y), p.2) ∂C.map (splitP a) := by
    rw [lintegral_map h1 (measurable_splitP a)]; rfl
  have h3 : Measurable fun x : HalfPath => ∫⁻ z, Ψ (yy (a, stopP x, y), z) ∂C := h1.lintegral_prod_right'.comp measurable_stopP
  have h4 : Measurable fun x : HalfPath => ∫⁻ z, Ψ (gl (hit a x, x, y), z) ∂C :=
    hg2.lintegral_prod_right'.comp measurable_prodMk_right
  rw [e1, hL, lintegral_prod _ h1.aemeasurable, Lev.stoppedLaw, ← stopP_eq, lintegral_map h1.lintegral_prod_right' measurable_stopP,
    S04L1.driftLaw_eq, S04L1.driftLaw_eq]
  refine (lintegral_map h3 (measurable_lin_right v (-c) a)).trans (Eq.trans ?_ (lintegral_map h4 (measurable_lin_right v (-c) 0)).symm)
  refine lintegral_congr fun w => ?_
  simp only [yy_stopP]

end MoT.S04B2

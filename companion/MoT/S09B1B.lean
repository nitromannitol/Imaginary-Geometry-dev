import MoT.S09B1Def
import MoT.S04L2
import MoT.S04L3A

/-!
# 9b1, part B: the law of the shifted path, also with observations
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S09B1

variable {v d : ℝ}

/-- The value of the glued path at the time `u`, with any measurable gluing time. -/
theorem measurable_glue {α : Type*} [MeasurableSpace α] (v d : ℝ) {T : α → ℝ≥0} (hT : Measurable T) {w : α → HalfPath} (hw : Measurable w)
    {R : α → Fin 3 → HalfPath} (hR : Measurable R) {b : α → ℝ} (hb : Measurable b) (u : ℝ≥0) :
    Measurable fun a => b a + (√v * w a (u - T a) + d * (u - T a : ℝ≥0)) - condPos v d (R a) (T a - u) := by
  have h1 : Measurable fun a => u - T a := measurable_const.sub hT
  have h2 : Measurable fun a => T a - u := hT.sub measurable_const
  have h3 : Measurable fun a => w a (u - T a) := measurable_eval_path.comp (hw.prodMk h1)
  have h4 : Measurable fun a => condPos v d (R a) (T a - u) := (measurable_condPos v d).comp (hR.prodMk h2)
  have h5 : Measurable fun a => ((u - T a : ℝ≥0) : ℝ) := measurable_coe_nnreal_real.comp h1
  exact (hb.add ((h3.const_mul _).add (h5.const_mul _))).sub h4

theorem measurable_hitT (v d : ℝ) : Measurable fun p : (ℝ × ℝ) × TwoSided => S04B1.hitT v d (p.1.2 - p.1.1) p.2 := by
  have h1 : Measurable fun p : (ℝ × ℝ) × TwoSided => S04B1.rPath v d p.2.2.1 :=
    (S04B1.measurable_rPath v d).comp measurable_snd.snd.fst
  have h2 : Measurable fun p : (ℝ × ℝ) × TwoSided => p.1.2 - p.1.1 := measurable_fst.snd.sub measurable_fst.fst
  exact S04L3.measurable_lastVisit.comp (h2.prodMk h1)

/-- `shifted` is measurable in `(m, b)` and the sample together. -/
theorem measurable_shifted (v d : ℝ) : Measurable fun p : (ℝ × ℝ) × TwoSided => shifted v d p.1.1 p.1.2 p.2 :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    measurable_glue v d (measurable_hitT v d) measurable_snd.fst measurable_snd.snd.fst measurable_fst.snd u

theorem measurable_shifted_right (v d m b : ℝ) : Measurable (shifted v d m b) :=
  (measurable_shifted v d).comp (measurable_prodMk_left (x := (m, b)))

/-- The Brownian motion of a path with drift. -/
def bm (v d m : ℝ) (x : HalfPath) : HalfPath := ⟨fun s => (x s - m - d * s) / √v, by fun_prop⟩

theorem measurable_bm (v d m : ℝ) : Measurable (bm v d m) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (((S04L1.measurable_eval t).sub_const _).sub_const _).div_const _

theorem lin_bm (hv : 0 < v) (d m : ℝ) (x : HalfPath) : S04L1.lin v d m (bm v d m x) = x := by
  ext s
  have : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  show m + √v * ((x s - m - d * s) / √v) + d * s = x s
  field_simp; ring

/-- **The law of the shifted path** is that of `m + √v B + d x`. -/
theorem map_shifted (hv : 0 < v) (hd : 0 ≤ d) {m b : ℝ} (hmb : m < b) :
    twoSided.map (shifted v d m b) = wiener.map (S04L1.lin v d m) := by
  have hS := measurable_shifted_right v d m b
  have hW : Measurable fun β => bm v d m (shifted v d m b β) := (measurable_bm v d m).comp hS
  have h1 := S04B1.isPreBrownianReal_shift (S04L2.last_passage hv hd (sub_pos.2 hmb)) hv hd (sub_pos.2 hmb)
  have h2 : IsPreBrownianReal (fun (s : ℝ≥0) β => bm v d m (shifted v d m b β) s) twoSided := by
    refine h1.congr fun s => ?_
    filter_upwards [S04B1.ae_zero v d] with β h0
    have e := shifted_apply_of_zero h0 m b s
    show _ = (shifted v d m b β s - m - d * s) / √v
    rw [e, S04B1.undrift, neg_add_eq_sub]
    ring
  have h3 : twoSided.map (fun β => bm v d m (shifted v d m b β)) = wiener := by
    refine S04L1.ext_of_preBrownian ⟨fun I => ⟨(measurable_pi_iff.2 fun i => S04L1.measurable_eval _).aemeasurable, ?_⟩⟩
      isWiener_wiener.toIsPreBrownianReal
    have hr : Measurable fun w : HalfPath => I.restrict fun t => w t := measurable_pi_iff.2 fun i => S04L1.measurable_eval _
    rw [← (h2.hasLaw I).map_eq, Measure.map_map hr hW]
    rfl
  rw [← h3, Measure.map_map (S04L1.measurable_lin_right v d m) hW]
  congr 1
  funext β
  exact (lin_bm hv d m _).symm

/-- Two families of random paths with the same laws have the same law jointly with the parameter. -/
theorem map_prod_congr {E F G H : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace H]
    {μ : Measure E} [SFinite μ] {ν : Measure F} [SFinite ν] {ν' : Measure G} [SFinite ν'] {f : E → F → H} {g : E → G → H}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) (h : ∀ᵐ e ∂μ, ν.map (f e) = ν'.map (g e)) :
    (μ.prod ν).map (fun p => (p.1, f p.1 p.2)) = (μ.prod ν').map (fun p => (p.1, g p.1 p.2)) := by
  have hf' : Measurable fun p : E × F => (p.1, f p.1 p.2) := measurable_fst.prodMk hf
  have hg' : Measurable fun p : E × G => (p.1, g p.1 p.2) := measurable_fst.prodMk hg
  ext S hS
  rw [Measure.map_apply hf' hS, Measure.map_apply hg' hS, Measure.prod_apply (hf' hS), Measure.prod_apply (hg' hS)]
  refine lintegral_congr_ae (h.mono fun e he => ?_)
  have hSe : MeasurableSet (Prod.mk e ⁻¹' S) := measurable_prodMk_left hS
  have h1 : ν.map (f e) (Prod.mk e ⁻¹' S) = ν'.map (g e) (Prod.mk e ⁻¹' S) := by rw [he]
  have hfe : Measurable (f e) := hf.comp measurable_prodMk_left
  have hge : Measurable (g e) := hg.comp measurable_prodMk_left
  rw [Measure.map_apply hfe hSe, Measure.map_apply hge hSe] at h1
  exact h1

theorem measurable_lin_obs {E : Type*} [MeasurableSpace E] (v d : ℝ) {m : E → ℝ} (hm : Measurable m) :
    Measurable (Function.uncurry fun e => S04L1.lin v d (m e)) :=
  (S04L1.measurable_lin v d).comp ((hm.comp measurable_fst).prodMk measurable_snd)

theorem measurable_shifted_obs {E : Type*} [MeasurableSpace E] (v d : ℝ) {m b : E → ℝ} (hm : Measurable m) (hb : Measurable b) :
    Measurable (Function.uncurry fun e => shifted v d (m e) (b e)) :=
  (measurable_shifted v d).comp (((hm.comp measurable_fst).prodMk (hb.comp measurable_fst)).prodMk measurable_snd)

theorem radial_law_obs' {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (hv : 0 < v) (hd : 0 ≤ d)
    {m b : E → ℝ} (hm : Measurable m) (hb : Measurable b) (hmb : ∀ᵐ e ∂μ, m e < b e) :
    (μ.prod twoSided).map (fun p => (p.1, shifted v d (m p.1) (b p.1) p.2)) =
      (μ.prod wiener).map (fun p => (p.1, S04L1.lin v d (m p.1) p.2)) :=
  map_prod_congr (measurable_shifted_obs v d hm hb) (measurable_lin_obs v d hm) (hmb.mono fun _ he => map_shifted hv hd he)

end MoT.S09B1

import MoT.S08GD

/-!
# Piece 8g, part L: the future ray is a Borel function of the marked driver

The inward driver at the time `v`, up to a multiple of `2π`, is `θ + X_{v+t} - X_v - ∫ cot(X/2)`, `θ` the argument of the driving point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib MeasureTheory
open scoped Real NNReal

namespace MoT.S08G
open Anc7

/-- The gap from the time `v` on, as a continuous path. -/
def gapC (v : ℝ) (a : PlaneRay) : C(ℝ≥0, ℝ) := N20_1T.toC fun t => a.X (v + t)

/-- The driver read from the marked driver. -/
def drvR (v : ℝ) (a : PlaneRay) (t : ℝ≥0) : ℝ :=
  Complex.arg (cis (a.w v)) + (gapC v a t - gapC v a 0 - cotInt (gapC v a) t)

/-- The future ray read from the marked driver. -/
def tipR (v : ℝ) (a : PlaneRay) (t : ℝ≥0) : ℂ := N20_1T.tipM t (drvR v a)

theorem meas_marked (v : ℝ) (t : ℝ≥0) : Measurable[drivenBy (-v)] fun a : PlaneRay => (cis (a.w (v + t)), a.X (v + t)) := by
  have h1 : @Measurable _ _ (drivenBy (-v)) _ (fun a : PlaneRay => fun s : Ici (- -v) => (cis (a.w s), a.X s)) := comap_measurable _
  exact (measurable_pi_apply (⟨v + t, by rw [mem_Ici, neg_neg]; exact le_add_of_nonneg_right t.coe_nonneg⟩ : Ici (- -v))).comp h1

theorem meas_tipR (v : ℝ) (t : ℝ≥0) : Measurable[drivenBy (-v)] fun a => tipR v a t := by
  let _ : MeasurableSpace PlaneRay := drivenBy (-v)
  have hX : Measurable (gapC v) := N20_1T.measurable_toC.comp (measurable_pi_iff.2 fun t => (meas_marked v t).snd)
  have hev : ∀ t : ℝ≥0, Measurable fun a => gapC v a t := fun t => (continuous_eval_const t).measurable.comp hX
  have hj : Measurable fun p : PlaneRay × ℝ≥0 => gapC v p.1 p.2 := by
    have h1 := measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (a : PlaneRay) => gapC v a t)
      (fun a => (gapC v a).continuous) hev
    exact h1.comp measurable_swap
  have hw : Measurable fun a : PlaneRay => cis (a.w v) := by simpa using (meas_marked v 0).fst
  exact (N20_1T.measurable_tipM t).comp (measurable_pi_iff.2 fun s => (Complex.measurable_arg.comp hw).add
    (((hev s).sub (hev 0)).sub (N21_1Pair.measurable_cotInt_at hj measurable_const)))

theorem meas_force (v : ℝ) : Measurable[drivenBy (-v)] fun a : PlaneRay => rayForce a (-v) := by
  let _ : MeasurableSpace PlaneRay := drivenBy (-v)
  have h := meas_marked v 0
  simp only [NNReal.coe_zero, add_zero] at h
  have e : (fun a : PlaneRay => rayForce a (-v)) = fun a => cis (a.w v) * cis (-a.X v) := by
    funext a
    rw [rayForce, neg_neg, ← N29_6Fin.cis_add]; rfl
  rw [e]
  refine h.fst.mul (Measurable.comp (g := fun x : ℝ => cis (-x)) ?_ h.snd)
  unfold cis; fun_prop

theorem tipR_eq {e : PlaneRay} (h : Free e) (v : ℝ) : tipR v e = (e.inward v).tip := by
  have hp := h.ln.fine.good.passive v
  have hA := N28_1Fin.inward_allGen h.gen v
  have hg : ∀ t : ℝ≥0, gapC v e t = e.X (v + t) := fun t => by
    rw [gapC, N20_1T.toC_of_continuous hp.1]; rfl
  have hg' : (gapC v e : Angle) = fun t : ℝ≥0 => e.X (v + t) := funext hg
  have hW : drvR v e = fun t => (e.inward v).W t + (Complex.arg (cis (e.w v)) - e.w v) := by
    funext t
    have h1 := (hp.2.2 t).2.2
    have h2 : (e.inward v).W t = e.w v - (e.U (v + t) - e.U v) := rfl
    rw [drvR, hg, hg, hg', h2]
    simp only [Real.sqrt_one, NNReal.coe_zero, add_zero] at h1 ⊢
    linarith
  have hcis : ∀ t, cis (drvR v e t) = cis ((e.inward v).W t) := fun t => by
    have h1 : cis (Complex.arg (cis (e.w v))) = cis (e.w v) := by
      have := Complex.norm_mul_exp_arg_mul_I (cis (e.w v))
      rw [show ‖cis (e.w v)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, Complex.ofReal_one, one_mul] at this
      exact this
    have h0 : cis (e.w v) ≠ 0 := Complex.exp_ne_zero _
    have h2 : cis (Complex.arg (cis (e.w v)) - e.w v) = 1 := by
      refine mul_right_cancel₀ h0 ?_
      rw [← N29_6Fin.cis_add, sub_add_cancel, h1, one_mul]
    rw [hW]; simp only [N29_6Fin.cis_add, h2, mul_one]
  have hc : Continuous (drvR v e) := by rw [hW]; exact hA.cont.add continuous_const
  funext t
  rw [tipR, N20_1T.tipM_eq hc ((N20_0.diskGenerated_of_cis hcis t).2 (hA.gen0 t)), (N20_0.radial_geometry_of_cis hcis).2.2.2]
  rfl

end MoT.S08G

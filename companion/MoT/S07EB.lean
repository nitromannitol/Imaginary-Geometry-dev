import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N7_2FinLife
import MoT.S07N4C
import MoT.S04L2A
import MoT.Sk07Def

/-!
# 7.5, part B: the two marked drivers on one path

`Rec`: the equations of the recurrent reverse driver for all times. Its gap over `γ` is the Bessel path of coefficient `w/k`
(`Rec.bessel`), and read backwards from a zero of the gap it is rebuilt from the gap (`Rec.rebuild_eq`).
`oP`, `wP`: force point and driver of the chord as functions of its gap over `γ`; `rebuild_chord`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07E

/-- The recurrent reverse driver on one path. -/
structure Rec (γ w : ℝ) (b U V : ℝ≥0 → ℝ) : Prop where
  contU : Continuous U
  contV : Continuous V
  side : ∀ t, U t ≤ V t
  int : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => (V r.toNNReal - U r.toNNReal)⁻¹) volume 0 t
  null : volume {r : ℝ | 0 ≤ r ∧ V r.toNNReal = U r.toNNReal} = 0
  drive : ∀ t : ℝ≥0, U t = γ * b t - (w + 2) * ∫ r in (0 : ℝ)..t, (V r.toNNReal - U r.toNNReal)⁻¹
  force : ∀ t : ℝ≥0, V t = -2 * ∫ r in (0 : ℝ)..t, (V r.toNNReal - U r.toNNReal)⁻¹

variable {γ w : ℝ} {b U V : ℝ≥0 → ℝ}

/-- The gap over `γ`. -/
def ngap (γ : ℝ) (U V : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := (V t - U t) / γ

theorem ngap_inv (_hγ : 0 < γ) (U V : ℝ≥0 → ℝ) (t : ℝ≥0) : (ngap γ U V t)⁻¹ = γ * (V t - U t)⁻¹ := by
  rw [ngap, inv_div, div_eq_mul_inv]

theorem ngap_zero (hγ : 0 < γ) (U V : ℝ≥0 → ℝ) : {t | ngap γ U V t = 0} = {t | V t = U t} := by
  ext t
  simp only [mem_ofPred_eq, ngap, div_eq_zero_iff, hγ.ne', or_false, sub_eq_zero]

theorem Rec.cont_gap (h : Rec γ w b U V) : Continuous (ngap γ U V) := by
  have := h.contU; have := h.contV; unfold ngap; fun_prop

theorem Rec.bessel (h : Rec γ w b U V) (hγ : 0 < γ) :
    InteractingSLE.Bessel.IsBesselPath (w / γ ^ 2) 0 (fun t => -b t) (ngap γ U V) := by
  have hg := hγ.ne'
  refine ⟨h.cont_gap, fun t => div_nonneg (sub_nonneg.2 (h.side t)) hγ.le, ?_, fun t => ?_, fun t => ?_⟩
  · convert h.null using 5 with r
    simp only [ngap, div_eq_zero_iff, hg, or_false, sub_eq_zero]
  · simp only [ngap_inv hγ]; exact (h.int t).const_mul _
  · have e : ∫ r in (0 : ℝ)..t, w / γ ^ 2 / ngap γ U V r.toNNReal =
        w / γ ^ 2 * γ * ∫ r in (0 : ℝ)..t, (V r.toNNReal - U r.toNNReal)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      show _ = _
      rw [div_eq_mul_inv, ngap_inv hγ]; ring
    have e1 := h.drive t
    have e2 := h.force t
    rw [e, ngap]
    generalize (∫ r in (0 : ℝ)..t, (V r.toNNReal - U r.toNNReal)⁻¹) = J at e1 e2 ⊢
    rw [e1, e2]; field_simp; ring

/-- The marked driver read backwards from a zero of the gap is rebuilt from the stopped gap. -/
theorem Rec.rebuild_eq (h : Rec γ w b U V) (hγ : 0 < γ) {T : ℝ≥0} (hT : V T = U T) :
    S07N4.rebuild γ 1 (T, Lev.toC fun s => ngap γ U V (min s T)) = (T, Sk07.revPath U V T) := by
  have hc : Continuous fun s => ngap γ U V (min s T) := h.cont_gap.comp (by fun_prop)
  refine S07N4.rebuild_eq (W := fun t => U (T - t) - U T) (O := fun t => V (T - t) - U T) (fun t ht => ?_) fun t ht => ?_
  · have ht' : (t : ℝ) ≤ T := ht
    have hsub : ((T - t : ℝ≥0) : ℝ) = (T : ℝ) - t := NNReal.coe_sub ht
    have e1 := h.force (T - t)
    have e2 := h.force T
    have i1 := h.int (T - t)
    rw [hsub] at e1 i1
    have e3 := intervalIntegral.integral_interval_sub_left (h.int T) i1
    have e4 : ∫ u in (0 : ℝ)..t, (Lev.toC (fun s => ngap γ U V (min s T)) (T - u.toNNReal))⁻¹ =
        γ * ∫ r in ((T : ℝ) - t)..T, (V r.toNNReal - U r.toNNReal)⁻¹ := by
      have e5 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) (fun r : ℝ => (V r.toNNReal - U r.toNNReal)⁻¹) (T : ℝ)
      rw [sub_zero] at e5
      rw [← e5, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
      have hu' : ((T : ℝ) - u).toNNReal = T - u.toNNReal := by
        have h1 : u.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht
        refine NNReal.eq ?_
        rw [Real.coe_toNNReal _ (by linarith [hu.2]), NNReal.coe_sub h1, Real.coe_toNNReal _ hu.1]
      show (Lev.toC (fun s => ngap γ U V (min s T)) (T - u.toNNReal))⁻¹ = γ * (V ((T : ℝ) - u).toNNReal - U ((T : ℝ) - u).toNNReal)⁻¹
      rw [S04L2.toC_apply hc, min_eq_left tsub_le_self, ngap_inv hγ, hu']
    show V (T - t) - U T = _
    rw [e4, ← e3, ← hT, e1, e2]
    have := hγ.ne'
    generalize (∫ x in (0 : ℝ)..T, (V x.toNNReal - U x.toNNReal)⁻¹) = I₁
    generalize (∫ x in (0 : ℝ)..((T : ℝ) - t), (V x.toNNReal - U x.toNNReal)⁻¹) = I₂
    field_simp; ring
  · show V (T - t) - U T - (U (T - t) - U T) = _
    have := hγ.ne'
    rw [S04L2.toC_apply hc, min_eq_left tsub_le_self, ngap]
    field_simp; ring

/-! ## The chord -/

/-- The force point of the chord from its gap over `γ`. -/
def oP (γ : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := 2 / γ * ∫ r in (0 : ℝ)..t, (x r.toNNReal)⁻¹

/-- The driver of the chord from its gap over `γ`. -/
def wP (γ : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := oP γ x t - γ * x t

theorem rebuild_chord {x : ℝ≥0 → ℝ} (hx : Continuous x) (T : ℝ≥0) :
    S07N4.rebuild γ 1 (T, Lev.toC fun s => x (T - min s T)) = (T, fun t => (wP γ x (min t T), oP γ x (min t T))) := by
  have hc : Continuous fun s => x (T - min s T) := hx.comp (by fun_prop)
  refine S07N4.rebuild_eq (fun t ht => ?_) fun t ht => ?_
  · rw [oP, mul_one]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
    show _ = (Lev.toC _ (T - u.toNNReal))⁻¹
    rw [S04L2.toC_apply hc, min_eq_left tsub_le_self, tsub_tsub_cancel_of_le ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)]
  · rw [S04L2.toC_apply hc, min_eq_left tsub_le_self, tsub_tsub_cancel_of_le ht, wP]; ring

theorem chord_gap (hγ : 0 < γ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : oP γ x t = wP γ x t ↔ x t = 0 := by
  rw [wP]
  constructor
  · intro h
    exact (mul_eq_zero.1 (by linarith : γ * x t = 0)).resolve_left hγ.ne'
  · intro h; rw [h]; ring

theorem continuous_oP {x : ℝ≥0 → ℝ} (hi : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => (x r.toNNReal)⁻¹) volume 0 t) : Continuous (oP γ x) := by
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun t => ?_)
  have h1 := intervalIntegral.continuousOn_primitive_interval' (hi (t + 1)) (a := 0) left_mem_uIcc
  rw [uIcc_of_le (NNReal.coe_nonneg _)] at h1
  have h2 : ContinuousOn (fun s : ℝ≥0 => ∫ r in (0 : ℝ)..s, (x r.toNNReal)⁻¹) (Iio (t + 1)) :=
    h1.comp (f := fun s : ℝ≥0 => (s : ℝ)) NNReal.continuous_coe.continuousOn
      fun s hs => ⟨s.coe_nonneg, NNReal.coe_le_coe.2 (le_of_lt hs)⟩
  exact h2.continuousAt (Iio_mem_nhds (lt_add_of_pos_right _ one_pos))

/-! ## The hypotheses of 7.5 on one path -/

theorem rec_of_block {u : ℝ≥0} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {B U V : ℝ≥0 → Ω → ℝ} {ℓ : Ω → ℝ≥0 → ℝ≥0} {T : Ω → ℝ≥0} (h : Sk07.Block γ w u P 𝓕 B U V ℓ T) :
    ∀ᵐ ω ∂P, Rec γ w (B · ω) (U · ω) (V · ω) := by
  filter_upwards [ae_all_iff.2 fun n : ℕ => (h.driver n).marked, ae_all_iff.2 fun n : ℕ => (h.driver n).drive, h.start, h.side]
    with ω h1 h2 h3 h4
  have cont : ∀ f : ℝ≥0 → ℝ, (∀ n : ℕ, ContinuousOn (fun t : ℝ => f t.toNNReal) (Icc 0 ((n : ℝ≥0) : ℝ))) → Continuous f := fun f hf => by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have h5 : ContinuousOn f (Iio (n : ℝ≥0)) := by
      have := (hf n).comp (f := fun s : ℝ≥0 => (s : ℝ)) (s := Iio (n : ℝ≥0)) NNReal.continuous_coe.continuousOn
        fun s hs => ⟨s.coe_nonneg, NNReal.coe_le_coe.2 (le_of_lt hs)⟩
      simpa [Function.comp_def] using this
    exact h5.continuousAt (Iio_mem_nhds hn)
  have cU := cont (U · ω) fun n => (h1 n).contU
  have cV := cont (V · ω) fun n => (h1 n).contV
  refine ⟨cU, cV, h4, fun t => ?_, ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge t
    have h5 := (h1 n).int.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hn))
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg]
    refine h5.mono' ?_ (ae_of_all _ fun r => ?_)
    · have : Continuous fun r : ℝ => V r.toNNReal ω - U r.toNNReal ω :=
        (cV.comp continuous_real_toNNReal).sub (cU.comp continuous_real_toNNReal)
      exact this.measurable.inv.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_inv]; rfl
  · refine measure_mono_null (t := ⋃ n : ℕ, {r ∈ Icc (0 : ℝ) ((n : ℝ≥0) : ℝ) | Anc7.line V ω r - Anc7.line U ω r = 0}) (fun r hr => ?_)
      (measure_iUnion_null fun n => (h1 n).null)
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact mem_iUnion.2 ⟨n, ⟨hr.1, by simpa using hn⟩, sub_eq_zero.2 hr.2⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge t
    have := h2 n t hn
    rw [h3.1, zero_add] at this
    exact this
  · obtain ⟨n, hn⟩ := exists_nat_ge t
    have := (h1 n).eq t ⟨t.coe_nonneg, NNReal.coe_le_coe.2 hn⟩
    simp only [Anc7.line, Real.toNNReal_coe, Real.toNNReal_zero, h3.2] at this
    rw [this]; ring

end MoT.S07E

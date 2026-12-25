import MoT.S15A51D
import MoT.S15A4

/-!
# 15.A51, part E: the mean of the record is a probe, up to failure

`mean_probe`: the mean of the record is a probe near the root, up to the probability of failure of the test of 15.A42 (in the corrected form
`S15A4.record_local`: the test succeeds if the banks near the root can be read, `S15A4.BanksRead`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A51

variable {γ w C R : ℝ}

/-! ## The record is a probe, up to failure -/

/-- A random field all of whose dilations have the readings of the length. -/
def Fine {E : Type} [MeasurableSpace E] (γ : ℝ) (m : Measure E) (Z : E → HField) : Prop :=
  AEMeasurable Z m ∧ ∀ᵐ e ∂m, ∀ R : ℝ, 0 < R → LengthReadings γ (chg γ hWin (mulChart (R : ℂ)) (Z e))

theorem Fine.null {E : Type} [MeasurableSpace E] {m : Measure E} [IsProbabilityMeasure m] {Z : E → HField} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w)
    (hw' : w < γ ^ 2 / 2) (hZ : AEMeasurable Z m) (hR : 0 < R) :
    ∀ᵐ e ∂m, ∀ᵐ c ∂arm γ w, qLen γ (chg γ hWin (mulChart (R : ℂ)) (Z e)) c.realTrace = 0 := by
  have := prob_arm hγ w
  have hm : AEMeasurable (fun e => chg γ hWin (mulChart (R : ℂ)) (Z e)) m := (measurable_chg γ (conf_mul_half hR)).comp_aemeasurable hZ
  have : IsProbabilityMeasure (m.map fun e => chg γ hWin (mulChart (R : ℂ)) (Z e)) := inferInstance
  exact ae_of_ae_map hm (Measure.ae_ae_of_ae_prod (ae_null hγ hw hw' (m.map fun e => chg γ hWin (mulChart (R : ℂ)) (Z e))))

/-- The rule and the test of 15.A42 on radius one, at height `0`. -/
structure Reader (γ L : ℝ) (Ψ : ℝ × Fld (ballWin hWin 1) × Curve → Chain (Bead γ)) (S : Set (ℝ × Fld (ballWin hWin 1) × Curve)) : Prop where
  meas : Measurable Ψ
  test : MeasurableSet S
  read : ∀ (h : HField) (c : Curve), Sk15.ArmGood c → LengthReadings γ h → qLen γ h c.realTrace = 0 →
    ((0, near 1 h, c.stub 1) ∈ S → Sk15.record γ L (sector γ 0 (one h c)) = Ψ (0, near 1 h, c.stub 1)) ∧
      (S15A4.BanksRead γ 1 h c →
        ∀ y : ℝ, 0 < y → realPt (-y) ∈ (c.stub 1).trace → ENNReal.ofReal (L + 1) ≤ qLen γ h (Ioo (-y) 0) → (0, near 1 h, c.stub 1) ∈ S)

theorem exists_reader (hγ : γ ∈ Ioo 0 2) {L : ℝ} (hL : 0 < L) : ∃ Ψ S, Reader γ L Ψ S := by
  obtain ⟨Ψ, S, h1, h2, h3⟩ := S15A4.record_local hγ hL one_pos le_rfl
  refine ⟨Ψ, S, h1, h2, fun h c a b d => ?_⟩
  have := h3 h c 0 a b d
  rwa [shift_zero] at this

variable {L : ℝ} {Ψ : ℝ × Fld (ballWin hWin 1) × Curve → Chain (Bead γ)} {S : Set (ℝ × Fld (ballWin hWin 1) × Curve)}
  {f : Chain (Bead γ) → ℝ}

/-- The value on success. -/
def good (f : Chain (Bead γ) → ℝ) (Ψ : ℝ × Fld (ballWin hWin 1) × Curve → Chain (Bead γ)) (S : Set (ℝ × Fld (ballWin hWin 1) × Curve)) :
    ℝ × Fld (ballWin hWin 1) × Curve → ℝ := S.indicator fun x => f (Ψ x)

/-- The indicator of failure. -/
def bad (S : Set (ℝ × Fld (ballWin hWin 1) × Curve)) : ℝ × Fld (ballWin hWin 1) × Curve → ℝ := Sᶜ.indicator fun _ => 1

theorem abs_good (hC0 : 0 < C) (hC : ∀ x, |f x| ≤ C) (x) : |good f Ψ S x| ≤ C := by
  unfold good; by_cases h : x ∈ S
  · rw [indicator_of_mem h]; exact hC _
  · rw [indicator_of_notMem h, abs_zero]; exact hC0.le

theorem abs_bad (x) : |bad S x| ≤ 1 := by
  unfold bad; by_cases h : x ∈ Sᶜ
  · rw [indicator_of_mem h, abs_one]
  · rw [indicator_of_notMem h, abs_zero]; exact zero_le_one

/-- **The mean of the record is a probe**, up to `C` times the probability of failure. -/
theorem mean_probe {E : Type} [MeasurableSpace E] {m : Measure E} [IsProbabilityMeasure m] {Z : E → HField} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w)
    (hw' : w < γ ^ 2 / 2) (hf : Measurable f) (hC0 : 0 < C) (hC : ∀ x, |f x| ≤ C) (hr : Reader γ L Ψ S) (hZ : Fine γ m Z) (hR : 0 < R) :
    |∫ e, mean γ w (fun x => f (Sk15.record γ L x)) (Z e) ∂m - ∫ e, probe γ w (good f Ψ S) R (Z e) ∂m| ≤
      C * ∫ e, probe γ w (bad S) R (Z e) ∂m := by
  have := prob_arm hγ w
  have hrec : Measurable fun x : Chain (Bead γ) => f (Sk15.record γ L x) := hf.comp ((S15A4.records hγ).1 L)
  have hg : Measurable (good f Ψ S) := (hf.comp hr.meas).indicator hr.test
  have hb : Measurable (bad S) := measurable_const.indicator hr.test.compl
  obtain ⟨T, hT, hTe⟩ := exists_borel (w := w) hγ hw hw'
  have bd : ∀ {F : HField → ℝ} {D : ℝ}, Measurable F → (∀ h, |F h| ≤ D) → Integrable (fun e => F (Z e)) m := fun {F D} hF hD =>
    Integrable.of_bound (hF.comp_aemeasurable hZ.1).aestronglyMeasurable D (ae_of_all _ fun e => hD _)
  have i1 := bd (measurable_mean hγ hw hw' hrec) fun h => abs_mean_le _ fun c => hC _
  have i2 := bd (measurable_probe (w := w) hγ hg (abs_good hC0 hC) hR) fun h => abs_mean_le _ fun c => abs_good hC0 hC _
  have i3 := bd (measurable_probe (w := w) hγ hb abs_bad hR) fun h => abs_mean_le _ fun c => abs_bad _
  rw [← integral_sub i1 i2, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae (i1.sub i2).abs (i3.const_mul C) ?_)
  filter_upwards [hZ.2, Fine.null hγ hw hw' hZ.1 hR] with e he hn
  show |mean γ w _ (Z e) - probe γ w _ R (Z e)| ≤ C * probe γ w _ R (Z e)
  set k := chg γ hWin (mulChart (R : ℂ)) (Z e) with hk
  have hs : Measurable fun c : Curve => seen γ R (Z e, c) := (measurable_seen hR).comp (measurable_const.prodMk measurable_id)
  have j1 : Integrable (fun c => f (Sk15.record γ L (T (k, c)))) (arm γ w) :=
    Integrable.of_bound (hrec.comp (hT.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable C (ae_of_all _ fun c => hC _)
  have j2 : Integrable (fun c => good f Ψ S (seen γ R (Z e, c))) (arm γ w) :=
    Integrable.of_bound (hg.comp hs).aestronglyMeasurable C (ae_of_all _ fun c => abs_good hC0 hC _)
  have j3 : Integrable (fun c => bad S (seen γ R (Z e, c))) (arm γ w) :=
    Integrable.of_bound (hb.comp hs).aestronglyMeasurable 1 (ae_of_all _ fun c => abs_bad _)
  rw [← mean_dil hγ hw hw' hrec hR, ← hk, mean_eq hTe]
  unfold probe
  rw [← integral_sub j1 j2, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae (j1.sub j2).abs (j3.const_mul C) ?_)
  filter_upwards [hTe, hn, ae_arm hγ hw hw'] with c hc hc' hc2
  show |f (Sk15.record γ L (T (k, c))) - good f Ψ S (0, near 1 k, c.stub 1)| ≤ C * bad S (0, near 1 k, c.stub 1)
  unfold good bad
  by_cases h : (0, near 1 k, c.stub 1) ∈ S
  · rw [indicator_of_mem h, indicator_of_notMem (by simpa using h), hc, (hr.read k c hc2.1 (he R hR) hc').1 h, sub_self, abs_zero, mul_zero]
  · rw [indicator_of_notMem h, indicator_of_mem (by simpa using h), sub_zero, mul_one]; exact hC _

end MoT.S15A51

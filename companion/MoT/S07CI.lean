import MoT.S07CH
import MoT.S07CF
import MoT.S07CG

/-!
# 7.3, part I: the exponential is a martingale (drift of bounded mass)

`Dat 𝓕 B ζ`: a Brownian motion of `𝓕` with continuous paths from `0`, and a progressive integrable `ζ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Ito
open scoped NNReal

namespace MoT.S07C

/-- The path of `B` as a function on the line. -/
def pth {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ) : ℝ := B s.toNNReal ω

/-- The data of the driver `W_s = γ B_s - r ∫₀ˢ ζ`. -/
structure Dat {Ω : Type} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ → ℝ) : Prop where
  bm : IsFilteredBrownianReal 𝓕 B P
  cont : ∀ ω, Continuous (B · ω)
  zero : ∀ ω, B 0 ω = 0
  prog : ∀ t : ℝ≥0, Measurable[(𝓕 t).prod inferInstance] fun p : Ω × ℝ => ζ p.1 (min p.2 t)
  int : ∀ ω, Integrable (ζ ω)

section Aux

variable {Ω : Type} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ → ℝ} {γ r δ : ℝ} {φ : ℂ → ℝ} {t : ℝ≥0}

theorem pth_cont (hc : ∀ ω, Continuous (B · ω)) (ω : Ω) : Continuous (pth B ω) :=
  (hc ω).comp continuous_real_toNNReal

/-- The driver, frozen after the time `t`. -/
def frz (γ r : ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (s : ℝ) : ℝ :=
  drv γ r (pth B ω) (ζ ω) (max 0 (min s t))

theorem frz_eq (ω : Ω) : EqOn (drv γ r (pth B ω) (ζ ω)) (frz γ r B ζ t ω) (Icc 0 t) := fun s hs => by
  rw [frz, min_eq_left hs.2, max_eq_right hs.1]

theorem frz_cont (hc : ∀ ω, Continuous (B · ω)) (hi : ∀ ω, Integrable (ζ ω)) (ω : Ω) :
    Continuous (frz γ r B ζ t ω) :=
  (drv_cont (pth_cont hc ω) (hi ω)).comp (by fun_prop)

theorem frz_meas (hB : ∀ s ≤ t, Measurable (B s)) (hζ : Measurable fun p : Ω × ℝ => ζ p.1 (min p.2 t)) (s : ℝ) :
    Measurable fun ω => frz γ r B ζ t ω s := by
  have h0 : 0 ≤ max 0 (min s t) := le_max_left _ _
  have h1 : max 0 (min s t) ≤ (t : ℝ) := max_le t.coe_nonneg (min_le_right _ _)
  refine ((hB _ ?_).const_mul γ).sub (Measurable.const_mul ?_ r)
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; exact h1
  · have h := meas_int hζ 0 (max 0 (min s t))
    have e : (fun ω => ∫ x in (0 : ℝ)..max 0 (min s t), ζ ω x) =
        fun ω => ∫ x in (0 : ℝ)..max 0 (min s t), ζ ω (min x t) := by
      funext ω
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le h0] at hx
      simp only [min_eq_left (hx.2.trans h1)]
    rw [e]; exact h

/-- The tested quantities at time `t` are functions of the driver through `t`. -/
theorem adap (hB : ∀ s ≤ t, Measurable (B s)) (hc : ∀ ω, Continuous (B · ω))
    (hζ : Measurable fun p : Ω × ℝ => ζ p.1 (min p.2 t)) (hi : ∀ ω, Integrable (ζ ω)) (hδ : 0 < δ)
    (hφ : Continuous φ) :
    (Measurable fun ω => EE γ r (drv γ r (pth B ω) (ζ ω)) (ζ ω) δ φ t) ∧
    (Measurable fun ω => h1 (drv γ r (pth B ω) (ζ ω)) δ φ t) ∧
    (Measurable fun ω => h2 (drv γ r (pth B ω) (ζ ω)) δ φ t) := by
  have hu := frz_meas (γ := γ) (r := r) hB hζ
  have huc := frz_cont (γ := γ) (r := r) (t := t) hc hi
  have hid : Measurable fun ω : Ω => (ω, (t : ℝ)) := measurable_id.prodMk measurable_const
  have e := fun ω : Ω => frz_eq (γ := γ) (r := r) (B := B) (ζ := ζ) (t := t) ω
  have e' := fun ω z => fl_congr (δ := δ) (s := t) (e ω) le_rfl t.coe_nonneg z
  refine ⟨?_, ?_, ?_⟩
  · have m1 := meas_NN (γ := γ) (r := r) (ζ := fun ω s => ζ ω (min s t)) hu huc hδ hφ hζ t
    have m2 := meas_AA hu huc hδ hφ t
    have e1 : (fun ω => EE γ r (drv γ r (pth B ω) (ζ ω)) (ζ ω) δ φ t) = fun ω =>
        Complex.exp (Complex.I * NN γ r (frz γ r B ζ t ω) (fun s => ζ ω (min s t)) δ φ t +
          AA (frz γ r B ζ t ω) δ φ t / 2) := by
      funext ω
      rw [EE, NN_congr t.coe_nonneg (e ω) (ζ' := fun s => ζ ω (min s t))
        (fun s hs => by simp only [min_eq_left hs.2]), AA_congr t.coe_nonneg (e ω)]
    rw [e1]
    exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp m1).const_mul _).add
      ((Complex.measurable_ofReal.comp m2).div_const _))
  · have := (meas_h1 hu huc hδ hφ).comp hid
    convert this using 1
    funext ω
    simp only [h1, Function.comp, e']
  · have := (meas_h2 hu huc hδ hφ).comp hid
    convert this using 1
    funext ω
    simp only [h2, Function.comp, e']

end Aux

end MoT.S07C

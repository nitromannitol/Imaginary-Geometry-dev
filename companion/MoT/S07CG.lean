import InteractingSLE.Stochastic.ItoAdapted
import MoT.S07CD

/-!
# 7.3, part G: measurability of the flow and of the tested quantities in the driver
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper QuantumZipper.TwoPoint
open scoped NNReal

namespace MoT.S07C

variable {Ω : Type} [MeasurableSpace Ω] {u : Ω → ℝ → ℝ} {δ : ℝ} {φ : ℂ → ℝ}

theorem meas_rev (hu : ∀ s, Measurable fun ω => u ω s) (hc : ∀ ω, Continuous (u ω)) {z : ℂ} (hz : 0 < z.im)
    {T : ℝ} (hT : 0 ≤ T) : Measurable fun ω => revMap (u ω) T z := by
  have h := ReverseFlow.measurable_revMap_drive 1 (fun (s : ℝ≥0) ω => u ω s) (fun s => hu s)
    (fun ω => (hc ω).comp NNReal.continuous_coe) z hz hT
  convert h using 1
  funext ω
  refine ReverseFlow.revMap_congr_drive z fun s hs => ?_
  simp [drive, Real.coe_toNNReal s hs.1]

/-- The flow is jointly measurable in the driver, the time and the point. -/
theorem meas_fl (hu : ∀ s, Measurable fun ω => u ω s) (hc : ∀ ω, Continuous (u ω)) (hδ : 0 < δ) :
    Measurable fun p : Ω × (ℝ × ℂ) => fl (u p.1) δ p.2.1 p.2.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (q : ℝ × ℂ) (ω : Ω) => fl (u ω) δ q.1 q.2)
    (fun ω => fl_cont (hc ω) hδ) fun q => meas_rev hu hc (hδ.trans_le (clamp_im q.2)) (le_max_right _ _)
  exact h.comp measurable_swap

/-- The tested quantities are jointly measurable in the driver and the time. -/
theorem meas_avg (hu : ∀ s, Measurable fun ω => u ω s) (hc : ∀ ω, Continuous (u ω)) (hδ : 0 < δ)
    (hφ : Continuous φ) {G : ℂ → ℝ} (hG : Measurable G) :
    Measurable fun p : Ω × ℝ => ∫ z, φ z * G (fl (u p.1) δ p.2 z) := by
  have h1 : Measurable fun q : (Ω × ℝ) × ℂ => φ q.2 * G (fl (u q.1.1) δ q.1.2 q.2) := by
    refine (hφ.measurable.comp measurable_snd).mul (hG.comp ?_)
    exact (meas_fl hu hc hδ).comp (f := fun q : (Ω × ℝ) × ℂ => (q.1.1, (q.1.2, q.2)))
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

theorem meas_h1 (hu : ∀ s, Measurable fun ω => u ω s) (hc : ∀ ω, Continuous (u ω)) (hδ : 0 < δ) (hφ : Continuous φ) :
    Measurable fun p : Ω × ℝ => h1 (u p.1) δ φ p.2 :=
  meas_avg hu hc hδ hφ (G := fun w => (w⁻¹).re) (Complex.measurable_re.comp measurable_inv)

theorem meas_h2 (hu : ∀ s, Measurable fun ω => u ω s) (hc : ∀ ω, Continuous (u ω)) (hδ : 0 < δ) (hφ : Continuous φ) :
    Measurable fun p : Ω × ℝ => h2 (u p.1) δ φ p.2 :=
  meas_avg hu hc hδ hφ (G := fun w => ((w⁻¹) ^ 2).re) (Complex.measurable_re.comp (measurable_inv.pow_const 2))

theorem meas_h0 (hu : ∀ s, Measurable fun ω => u ω s) (hc : ∀ ω, Continuous (u ω)) (hδ : 0 < δ) (hφ : Continuous φ) :
    Measurable fun p : Ω × ℝ => h0 (u p.1) δ φ p.2 :=
  meas_avg hu hc hδ hφ (G := fun w => Real.log ‖w‖) (Real.measurable_log.comp measurable_norm)

/-- An integral over a fixed interval of a jointly measurable function. -/
theorem meas_int {F : Ω × ℝ → ℝ} (hF : Measurable F) (x y : ℝ) : Measurable fun ω => ∫ s in x..y, F (ω, s) := by
  simp only [intervalIntegral]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc x y))).measurable.sub
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc y x))).measurable

variable {γ r : ℝ} {ζ : Ω → ℝ → ℝ}

theorem meas_NN (hu : ∀ s, Measurable fun ω => u ω s) (hc : ∀ ω, Continuous (u ω)) (hδ : 0 < δ) (hφ : Continuous φ)
    (hζ : Measurable fun p : Ω × ℝ => ζ p.1 p.2) (t : ℝ) : Measurable fun ω => NN γ r (u ω) (ζ ω) δ φ t := by
  refine (((meas_h0 hu hc hδ hφ).comp (measurable_id.prodMk measurable_const)).const_mul _).add ?_
  refine meas_int (F := fun p => dens γ r (u p.1) (ζ p.1) δ φ p.2) ?_ 0 t
  exact ((meas_h2 hu hc hδ hφ).const_mul _).sub ((hζ.mul (meas_h1 hu hc hδ hφ)).const_mul _)

theorem meas_AA (hu : ∀ s, Measurable fun ω => u ω s) (hc : ∀ ω, Continuous (u ω)) (hδ : 0 < δ) (hφ : Continuous φ)
    (t : ℝ) : Measurable fun ω => AA (u ω) δ φ t :=
  meas_int (F := fun p => 4 * h1 (u p.1) δ φ p.2 ^ 2) (((meas_h1 hu hc hδ hφ).pow_const 2).const_mul 4) 0 t

/-! ### Only the driver up to the time counts -/

theorem fl_congr {W W' : ℝ → ℝ} {t s : ℝ} (h : EqOn W W' (Icc 0 t)) (hs : s ≤ t) (ht : 0 ≤ t) (z : ℂ) :
    fl W δ s z = fl W' δ s z :=
  ReverseFlow.revMap_congr_drive _ fun x hx => h ⟨hx.1, hx.2.trans (max_le hs ht)⟩

theorem NN_congr {W W' ζ ζ' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : EqOn W W' (Icc 0 t)) (hζ : EqOn ζ ζ' (Icc 0 t)) :
    NN γ r W ζ δ φ t = NN γ r W' ζ' δ φ t := by
  have e := fun s hs => fl_congr (δ := δ) (s := s) h hs ht
  rw [NN, NN, h0, h0]
  simp only [e t le_rfl]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [dens, h1, h2, e s hs.2, hζ hs]

theorem AA_congr {W W' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : EqOn W W' (Icc 0 t)) : AA W δ φ t = AA W' δ φ t := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [h1, fl_congr (δ := δ) h hs.2 ht]

end MoT.S07C

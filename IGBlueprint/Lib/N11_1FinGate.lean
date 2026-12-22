import IGBlueprint.Lib.N11_1FinCell

/-! # Node 11.1: functions read in conformal rectangles

`Gated A h F D`: the map `F` embeds the box over `A` of height `h` in the open set `D`, and its
horizontal sides go to the boundary of `D`. A function of `C_c^∞(D)` read by `F` and extended by
zero (`pull`) is smooth on the vertical lines over `A`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open QuantumZipper QuantumZipper.K3
open InteractingSLE.LocalSets (energyC norm_gradFeat_sq_eq_energyC)
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

structure Gated (A : Set ℝ) (h : ℝ) (F : ℂ → ℂ) (D : Set ℂ) : Prop where
  openA : IsOpen A
  pos : 0 < h
  diff : DifferentiableOn ℂ F (box A 0 h)
  inj : InjOn F (box A 0 h)
  maps : MapsTo F (box A 0 h) D
  rail : ∀ p : ℂ, p.re ∈ A → (p.im = 0 ∨ p.im = h) → ∀ K ⊆ D, IsCompact K →
    ∀ᶠ z in 𝓝[box A 0 h] p, F z ∉ K

theorem isOpen_box {A : Set ℝ} (hA : IsOpen A) (p q : ℝ) : IsOpen (box A p q) :=
  (hA.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem box_mono {A B : Set ℝ} (h : A ⊆ B) (p q : ℝ) : box A p q ⊆ box B p q :=
  fun _ hz => ⟨h hz.1, hz.2⟩

open Classical in
/-- A function read by the map, extended by zero. -/
def pull (A : Set ℝ) (h : ℝ) (F : ℂ → ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ box A 0 h then f (F z) else 0

variable {A : Set ℝ} {h : ℝ} {F : ℂ → ℂ} {D : Set ℂ}

theorem pull_eq {f : ℂ → ℝ} {z : ℂ} (hz : z ∈ box A 0 h) : pull A h F f z = f (F z) := by
  rw [pull, ite_eq_left hz]

namespace Gated

variable (H : Gated A h F D)
include H

theorem isOpen : IsOpen (box A 0 h) := isOpen_box H.openA 0 h

theorem conf {s : Set ℂ} (hs : IsOpen s) (hsA : s ⊆ box A 0 h) :
    IsConformalOnto F s (F '' s) where
  isOpen := hs
  diffOn := H.diff.mono hsA
  injOn := H.inj.mono hsA
  image_eq := rfl
  deriv_ne := fun z hz => by
    have := QuantumZipper.CA.deriv_ne_zero_of_injOn hs (H.diff.mono hsA) (H.inj.mono hsA) hz
    exact this

theorem smooth {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) {z : ℂ} (hz : z.re ∈ A) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pull A h F f) z := by
  have hzero : (∀ᶠ w in 𝓝 z, w ∈ box A 0 h → f (F w) = 0) →
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pull A h F f) z := fun h0 => by
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with w hw
    by_cases hwb : w ∈ box A 0 h
    · rw [pull_eq hwb, hw hwb]
    · rw [pull, ite_eq_right hwb]
  by_cases hb : z ∈ box A 0 h
  · have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => f (F w)) z := by
      have h2 := (H.conf H.isOpen subset_rfl).contDiffOn.contDiffAt (H.isOpen.mem_nhds hb)
      exact hf.1.contDiffAt.comp z h2
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [H.isOpen.mem_nhds hb] with w hw
    exact pull_eq hw
  · by_cases hr : z.im = 0 ∨ z.im = h
    · have h1 := H.rail z hz hr (tsupport f) hf.2.2 hf.2.1
      rw [eventually_nhdsWithin_iff] at h1
      refine hzero ?_
      filter_upwards [h1] with w hw hwb
      exact image_eq_zero_of_notMem_tsupport (hw hwb)
    · push Not at hr
      have h2 : z.im ∉ Icc 0 h := fun h3 =>
        hb ⟨hz, lt_of_le_of_ne h3.1 hr.1.symm, lt_of_le_of_ne h3.2 hr.2⟩
      have h3 : ∀ᶠ w in 𝓝 z, w.im ∉ Icc 0 h :=
        Complex.continuous_im.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds h2)
      refine hzero ?_
      filter_upwards [h3] with w hw hwb
      exact absurd (Ioo_subset_Icc_self hwb.2) hw

theorem measurable_pull {f : ℂ → ℝ} (hf : Continuous f) : Measurable (pull A h F f) := by
  classical
  have h1 : ContinuousOn (fun z => f (F z)) (box A 0 h) :=
    hf.comp_continuousOn H.diff.continuousOn
  exact h1.measurable_piecewise (g := fun _ => 0) continuousOn_const H.isOpen.measurableSet

/-- The energy in a part of the box is the energy in its image. -/
theorem energy_image {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) {s : Set ℂ} (hs : IsOpen s)
    (hsA : s ⊆ box A 0 h) :
    ∫⁻ z in s, ENNReal.ofReal (‖fderiv ℝ (pull A h F f) z‖ ^ 2) =
      ∫⁻ w in F '' s, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2) := by
  rw [← lintegral_norm_fderiv_sq_comp (H.conf hs hsA) hf.1]
  refine setLIntegral_congr_fun hs.measurableSet fun z hz => ?_
  have : pull A h F f =ᶠ[𝓝 z] f ∘ F := by
    filter_upwards [H.isOpen.mem_nhds (hsA hz)] with w hw
    exact pull_eq hw
  rw [this.fderiv_eq]

end Gated

theorem lintegral_energy {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) :
    ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2) = ENNReal.ofReal (2 * Real.pi * energyC f) := by
  have hi : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
    have := integrable_gradInner_K3 (hf.1.of_le (by simp)) (hf.1.of_le (by simp)) hf.2.1
    refine this.congr (Eventually.of_forall fun z => ?_)
    exact (norm_fderiv_sq_eq_gradInner _ z).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _), energyC]
  congr 1
  field_simp

namespace Gated

variable (H : Gated A h F D)
include H

/-- The Poincaré inequality in a box which contains a horizontal side. -/
theorem box_sq {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) {B : Set ℝ} (hB : MeasurableSet B)
    (hBA : B ⊆ A) {p q : ℝ} (hpq : p ≤ q) (h0 : p = 0 ∨ q = h) :
    ∫⁻ z in box B p q, ENNReal.ofReal (pull A h F f z ^ 2) ≤ ENNReal.ofReal ((q - p) ^ 2) *
      ∫⁻ z in box B p q, ENNReal.ofReal (‖fderiv ℝ (pull A h F f) z‖ ^ 2) := by
  refine box_le hB (fun x hx y => (H.smooth hf (by simpa using hBA hx)).of_le (by simp))
    (H.measurable_pull hf.1.continuous) hpq fun x hx => ?_
  rcases h0 with rfl | rfl
  · refine Or.inl ?_
    rw [pull, ite_eq_right]
    rintro ⟨-, h2⟩
    simp at h2
  · refine Or.inr ?_
    rw [pull, ite_eq_right]
    rintro ⟨-, h2⟩
    simp at h2

end Gated

end IGBlueprint.Lib.N11_1FinCov

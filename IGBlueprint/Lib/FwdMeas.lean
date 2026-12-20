import IGBlueprint.Lib.N61_1G
import QuantumZipper.Proofs.Loewner.ForwardFlow
import InteractingSLE.Spec.Ito.Loewner
import InteractingSLE.Spec.RealContact.TermEntryChart
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# The forward Loewner map as a measurable function of the driver

For a continuous driver `g : C(ℝ≥0, ℝ)` (read on `ℝ` as `wof g`):

* `measurable_fwdMap_wof`: for `z` in the upper half-plane, `g ↦ f_T(z)` is Borel. The set of
  drivers keeping `z` alive is open and `f_T(z)` is continuous on it
  (`QuantumZipper.isOpen_goodPaths_continuousOn_fwdMap`); off it `f_T(z)` is the junk value `0`.
* `bmapM T x`: the limit of `Re f_T(x + i/(n+1))`, a Borel function of the driver
  (`measurable_bmapM`), equal to the real forward image `bmap (wof g) T x` whenever `x` is alive
  at `T` (`bmapM_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.FwdMeas

open QuantumZipper (IsForwardSol fwdMap)
open IGBlueprint.Lib.N61_1 (alive bmap)

/-- The driver on `ℝ` read off a continuous path on `ℝ≥0`. -/
def wof (g : C(ℝ≥0, ℝ)) : ℝ → ℝ := fun s => g s.toNNReal

theorem continuous_wof (g : C(ℝ≥0, ℝ)) : Continuous (wof g) :=
  g.continuous.comp continuous_real_toNNReal

/-- The map `[0, T] → ℝ≥0`. -/
def tnn (T : ℝ) : C(Icc (0 : ℝ) T, ℝ≥0) :=
  ⟨fun r => (r : ℝ).toNNReal, continuous_real_toNNReal.comp continuous_subtype_val⟩

/-- Restriction of a path to `[0, T]`. -/
def cut (T : ℝ) (g : C(ℝ≥0, ℝ)) : C(Icc (0 : ℝ) T, ℝ) := g.comp (tnn T)

theorem continuous_cut (T : ℝ) : Continuous (cut T) :=
  ContinuousMap.continuous_precomp (tnn T)

theorem fwdMap_wof_eq (T : ℝ) (hT : 0 ≤ T) (g : C(ℝ≥0, ℝ)) (z : ℂ) :
    fwdMap (wof g) T z = fwdMap (QuantumZipper.extIccPath hT (cut T g)) T z :=
  InteractingSLE.Ito.fwdMap_congr_of_eqOn fun r hr => by
    rw [QuantumZipper.extIccPath_of_mem hT _ hr]
    rfl

/-- **`f_T(z)` is a Borel function of the path on `[0, T]`.** -/
theorem measurable_fz {z : ℂ} (hz : 0 < z.im) {T : ℝ} (hT : 0 ≤ T) :
    Measurable fun h : C(Icc (0 : ℝ) T, ℝ) => fwdMap (QuantumZipper.extIccPath hT h) T z := by
  classical
  obtain ⟨hO, hc⟩ := QuantumZipper.isOpen_goodPaths_continuousOn_fwdMap hz hT
  set O := {g : C(Icc (0 : ℝ) T, ℝ) | ∃ u, IsForwardSol (QuantumZipper.extIccPath hT g) z T u}
    with hOdef
  have e : (fun h : C(Icc (0 : ℝ) T, ℝ) => fwdMap (QuantumZipper.extIccPath hT h) T z) =
      O.piecewise (fun h => fwdMap (QuantumZipper.extIccPath hT h) T z) (fun _ => 0) := by
    funext h
    by_cases hh : h ∈ O
    · rw [piecewise_eq_of_mem _ _ _ hh]
    · rw [piecewise_eq_of_notMem _ _ _ hh]
      unfold fwdMap
      exact dif_neg hh
  rw [e]
  exact hc.measurable_piecewise continuousOn_const hO.measurableSet

/-- **`f_T(z)` is a Borel function of the driver.** -/
theorem measurable_fwdMap_wof {z : ℂ} (hz : 0 < z.im) {T : ℝ} (hT : 0 ≤ T) :
    Measurable fun g : C(ℝ≥0, ℝ) => fwdMap (wof g) T z := by
  have e : (fun g : C(ℝ≥0, ℝ) => fwdMap (wof g) T z) =
      (fun h => fwdMap (QuantumZipper.extIccPath hT h) T z) ∘ cut T := by
    funext g
    exact fwdMap_wof_eq T hT g z
  rw [e]
  exact (measurable_fz hz hT).comp (continuous_cut T).measurable

/-- Points of the upper half-plane above `x`. -/
def zn (x : ℝ) (n : ℕ) : ℂ := (x : ℂ) + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I

theorem zn_im (x : ℝ) (n : ℕ) : 0 < (zn x n).im := by
  simp only [zn, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  positivity

theorem tendsto_zn (x : ℝ) : Tendsto (zn x) atTop (𝓝 (x : ℂ)) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h).mul_const Complex.I
  have h3 := h2.const_add (x : ℂ)
  have e : (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = x := by simp
  rw [e] at h3
  exact h3

/-- The real boundary value of the forward map at `x`, as a limit from above. -/
def bmapM (T x : ℝ) (g : C(ℝ≥0, ℝ)) : ℝ :=
  limUnder atTop fun n : ℕ => (fwdMap (wof g) T (zn x n)).re

/-- **The boundary value is a Borel function of the driver.** -/
theorem measurable_bmapM {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : Measurable (bmapM T x) :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (n : ℕ) (g : C(ℝ≥0, ℝ)) => (fwdMap (wof g) T (zn x n)).re)
    fun n => (Complex.measurable_re.comp
      (measurable_fwdMap_wof (zn_im x n) hT)).stronglyMeasurable).measurable

/-- **At an alive real point the boundary value is the real forward image.** -/
theorem bmapM_eq {T : ℝ} (hT : 0 ≤ T) {x : ℝ} {g : C(ℝ≥0, ℝ)} (hx : x ∈ alive (wof g) T) :
    bmapM T x g = bmap (wof g) T x := by
  obtain ⟨u, hu⟩ := hx
  have hc := InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive (continuous_wof g) hT hu
  have h := (Complex.continuous_re.tendsto _).comp (hc.tendsto.comp (tendsto_zn x))
  exact h.limUnder_eq

end IGBlueprint.Lib.FwdMeas

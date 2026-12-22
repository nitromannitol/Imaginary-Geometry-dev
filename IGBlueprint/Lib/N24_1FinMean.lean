import IGBlueprint.Lib.N24_1FinWinC
import IGBlueprint.Lib.N24_1FinMob
import IGBlueprint.Lib.N21_1DiskMean

/-!
# Node 24.1: the mean of the survivors in the chordal chart

`survivorMean_window`: along a window of the radial driver, the mean of the survivors at time `t`
is the initial angular mean, plus the change of the chordal mean of the chart (images of the marks
and the logarithmic derivative), plus the profile of the pole.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.N21_1Pair

theorem ang_add_turn (φ : ℝ) (k : ℤ) (y : ℂ) : ang (φ + 2 * Real.pi * k) y = ang φ y := by
  unfold ang cis
  congr 3
  have : ((-(φ + 2 * Real.pi * k) : ℝ) : ℂ) * Complex.I =
      ((-φ : ℝ) : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The mean of the word at a cut, with the labels of the initial word. -/
theorem harmonic_atCut (r : Radial) (a : CircleWord) (q C : ℝ) (t : ℝ≥0) (z : ℂ) :
    (r.atCut a t).harmonic q C z = cHarm q C (r.W t) (fun i : a.Idx => r.V i.val t) a.ρ z := by
  have h1 : (∑ i : (r.atCut a t).Idx, (r.atCut a t).ρ i * (r.atCut a t).v i) =
      ∑ i : a.Idx, a.ρ i * r.V i.val t := by
    rw [← Equiv.sum_comp (cutLabel r a t)]
    simp only [cutLabel_ρ, cutLabel_v]
  have h2 : (∑ i : (r.atCut a t).Idx, (r.atCut a t).ρ i / Real.sqrt q *
      (1 - z * cis (-(r.atCut a t).v i)).arg) =
      ∑ i : a.Idx, a.ρ i / Real.sqrt q * ang (r.V i.val t) z := by
    rw [← Equiv.sum_comp (cutLabel r a t)]
    simp only [cutLabel_ρ, cutLabel_v]
    rfl
  unfold CircleWord.harmonic cHarm
  rw [h1, h2]
  rfl

theorem harmonic_eq (a : CircleWord) (q C : ℝ) (z : ℂ) :
    a.harmonic q C z = cHarm q C a.w a.v a.ρ z := rfl

/-- The chart positions of the marks relative to the driver. -/
def relMark (r : Radial) (a : CircleWord) (θ A : ℝ → ℝ) (s : ℝ) (i : a.Idx) : ℝ :=
  A s * Real.cot ((θ s - (r.V i.val s.toNNReal + a.offset i)) / 2) -
    A s * Real.cot ((θ s - r.W s.toNNReal) / 2)

/-- The angular position of the pole among the driver and the marks. -/
structure PolePos (r : Radial) (a : CircleWord) (θ : ℝ → ℝ) (R : a.Idx → Prop) (T : ℝ) : Prop where
  drive : ∀ s ∈ Icc 0 T, θ s - r.W s.toNNReal ∈ Ioo 0 (2 * Real.pi)
  right : ∀ s ∈ Icc 0 T, ∀ i, R i → θ s - (r.V i.val s.toNNReal + a.offset i) ∈ Ioo 0 (2 * Real.pi)
  left : ∀ s ∈ Icc 0 T, ∀ i, ¬R i →
    θ s - (r.V i.val s.toNNReal + a.offset i) ∈ Ioo (-(2 * Real.pi)) 0

variable {r : Radial} {a : CircleWord} {T : ℝ} {θ A C u : ℝ → ℝ} {R : a.Idx → Prop}
  [DecidablePred R]

theorem harmonic_at (hw : IsWindow r.W T θ A C u) (hP : PolePos r a θ R T) (q K : ℝ) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ T) {ζ : ℂ} (hζ : ζ ∈ radialDomain r.W t) {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) :
    cHarm q K (r.W s.toNNReal) (fun i : a.Idx => r.V i.val s.toNNReal) a.ρ
        (radialMap r.W s.toNNReal ζ) =
      lHarm q a.ρ R (relMark r a θ A s) (Ph r.W T θ A C u ζ s) -
      (2 + a.total) / (2 * Real.sqrt q) * (θ s + 2 * (Complex.log (1 - hp r.W θ ζ s)).im) +
      (K + (Real.pi + (∑ i, a.ρ i * a.offset i) / 2) / Real.sqrt q) := by
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht⟩
  have hcs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
  have hd := dom_of_le hζ hs
  have hy : ‖radialMap r.W s.toNNReal ζ‖ < 1 := mem_ball_zero_iff.1 (radialMap_mem hd)
  have h := harmonic_chart (C := C s) (o := a.offset) (ρ := a.ρ) q K (hw.A_pos s hsT) (hP.drive s hsT)
    (fun i y => ang_add_turn (r.V i.val s.toNNReal) (a.turns i) y) (hP.right s hsT)
    (hP.left s hsT) hy
  rw [h]
  have h1 := hw.fwdMap_chart (t := s.toNNReal) (by rw [hcs]; exact hsT.2) hd
  rw [hcs] at h1
  have h2 : Ph r.W T θ A C u ζ s = mob (A s) (C s) (cis (θ s)) (radialMap r.W s.toNNReal ζ) -
      ((A s * Real.cot ((θ s - r.W s.toNNReal) / 2) + C s : ℝ) : ℂ) := by
    rw [Ph, h1]; rfl
  rw [h2, Complex.log_im]
  rfl

/-- **The mean of the survivors in the chart.** -/
theorem survivorMean_window (hw : IsWindow r.W T θ A C u) (hP : PolePos r a θ R T)
    (hW0 : r.W 0 = a.w) (hV0 : ∀ i : a.Idx, r.V i.val 0 = a.v i) (q b K : ℝ) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ T) {ζ : ℂ} (hζ : ζ ∈ radialDomain r.W t) :
    r.survivorMean a q b K t ζ = a.harmonic q K ζ -
      lHarm q a.ρ R (relMark r a θ A 0) (Ph r.W T θ A C u ζ 0) +
      (lHarm q a.ρ R (relMark r a θ A t) (Ph r.W T θ A C u ζ t) -
        chi q * (logDerivFwd (chordDriver A C θ r.W u T) (u t)
          (mob (A 0) (C 0) (cis (θ 0)) ζ)).im) +
      poleInt (chordDriver A C θ r.W u T) (mob (A 0) (C 0) (cis (θ 0)) 0) (a.strength q) b (u t)
        (mob (A 0) (C 0) (cis (θ 0)) ζ) := by
  have h0 := harmonic_at hw hP q K ht hζ ⟨le_rfl, t.coe_nonneg⟩
  have h1 := harmonic_at hw hP q K ht hζ ⟨t.coe_nonneg, le_rfl⟩
  have hd0 : ζ ∈ radialDomain r.W (0 : ℝ).toNNReal := dom_of_le hζ ⟨le_rfl, t.coe_nonneg⟩
  have hz : radialMap r.W (0 : ℝ).toNNReal ζ = ζ := by
    obtain ⟨y, hy⟩ := hd0
    rw [radialMap_eq hy, Real.toNNReal_zero, NNReal.coe_zero, hy.1]
  rw [hz, Real.toNNReal_zero, hW0] at h0
  simp only [hV0] at h0
  rw [Real.toNNReal_coe] at h1
  rw [Radial.survivorMean, harmonic_atCut, harmonic_eq]
  simp only [Radial.g, Radial.dom]
  rw [h0, h1, logDeriv_window hw ht hζ, poleInt_window hw (a.strength q) b ht hζ]
  have hσ : a.strength q = chi q + (2 + a.total) / (2 * Real.sqrt q) := rfl
  have hstr : (2 + a.total) / (2 * Real.sqrt q) = a.strength q - chi q := by rw [hσ]; ring
  rw [hstr]
  ring

end IGBlueprint.Lib.N24_1Fin

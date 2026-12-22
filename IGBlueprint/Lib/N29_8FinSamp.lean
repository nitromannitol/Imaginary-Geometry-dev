import IGBlueprint.Lib.N29_8FinProj
import IGBlueprint.Lib.N29_4FinEvol

/-!
# Node 29.8: the character of the force mean is the frozen character of the coupling
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart InteractingSLE.Ito
open QuantumZipper (fwdHull fwdMap logDerivFwd)

/-- The rightmost value of a word. -/
def bR (q : ℝ) (w : Word) : ℝ := π * (1 + ∑ i, w.ρR i) / Real.sqrt q

variable {a : HalfPath} {v : ℝ≥0 → ℝ} {W : ℝ≥0 → ℝ} {T t : ℝ≥0} {ψ : HTest} {q : ℝ} {w : Word}

theorem mean_cf (h : Drv a (rpath v) W T) {vL : Fin w.left.length → ℝ} {vR : Fin w.right.length → ℝ}
    (hL : ∀ i, vL i = VV a w T (.inl i)) (hR : ∀ i, vR i = VV a w T (.inr i)) (hLW : ∀ i, vL i ≤ W T)
    (hRW : ∀ i, W T ≤ vR i) {u : ℂ → ℝ}
    (hu : IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR (fun i => vL i - W T) (fun i => vR i - W T))
      (forceJumpSet (fun i => vL i - W T) (fun i => vR i - W T)) u) {z : ℂ} (hz : z ∈ a.exterior T) :
    a.forceMean q w (bR q w) T (W T) 0 z = couplingMean q (rpath v) (a.cap T) u z := by
  have ha := h.val
  have hz' : z ∈ QuantumZipper.H \ Kf a T := by rwa [ext_eq ha] at hz
  have hm : Gf a T z = fwdMap (rpath v) (a.cap T) z + W T := by
    have := h.mapE T le_rfl hz'
    rw [h.eq T le_rfl] at this; exact this
  have him : fwdMap (rpath v) (a.cap T) z ∈ QuantumZipper.H := by
    have h1 : 0 < (Gf a T z).im := (mapOut ha T).1.2.mapsTo hz'
    rw [hm] at h1
    show 0 < (fwdMap (rpath v) (a.cap T) z).im
    simpa using h1
  rw [couplingMean_eq_meanHarmonic (fun i => sub_nonpos.2 (hLW i)) (fun i => sub_nonneg.2 (hRW i)) hu him,
    forceMean_eq ha q w _ _ 0 hz]
  unfold Nz NN meanHarmonic cc
  rw [Fintype.sum_sum_type, h.Lf_eq le_rfl hz', hm]
  simp only [hL, hR]
  have e1 : ∀ x : ℝ, fwdMap (rpath v) (a.cap T) z + (W T : ℂ) - (x : ℂ) =
      fwdMap (rpath v) (a.cap T) z - ((x - W T : ℝ) : ℂ) := fun x => by push_cast; ring
  have e2 : fwdMap (rpath v) (a.cap T) z + (W T : ℂ) - (W T : ℂ) = fwdMap (rpath v) (a.cap T) z := by ring
  rw [e2]
  simp only [e1]
  have e3 : chi q = QuantumZipper.chiC q := rfl
  rw [e3]
  show bR q w - _ - _ = _
  unfold bR
  have e4 : ∀ i, rr w (.inl i) = w.ρL i := fun _ => rfl
  have e5 : ∀ i, rr w (.inr i) = w.ρR i := fun _ => rfl
  simp only [e4, e5]
  ring

theorem chr_cf (h : Drv a (rpath v) W T) (hs : a.survives ψ T) {vL : Fin w.left.length → ℝ}
    {vR : Fin w.right.length → ℝ}
    (hL : ∀ i, vL i = VV a w T (.inl i)) (hR : ∀ i, vR i = VV a w T (.inr i)) (hLW : ∀ i, vL i ≤ W T)
    (hRW : ∀ i, W T ≤ vR i) {u : ℂ → ℝ}
    (hu : IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR (fun i => vL i - W T) (fun i => vR i - W T))
      (forceJumpSet (fun i => vL i - W T) (fun i => vR i - W T)) u) :
    chr a q w (bR q w) W ψ T = Complex.exp (Complex.I * (1 : ℝ) *
      ((∫ z, couplingMean q (rpath v) (a.cap T) u z * ψ z : ℝ) : ℂ) -
        (1 : ℝ) ^ 2 * ((loewnerGreenEnergy (rpath v) (a.cap T) ψ : ℝ) : ℂ) / 2) := by
  have e1 : (rpath fun r : ℝ≥0 => rpath v r) = rpath v := by
    funext s
    show v ((s.toNNReal : ℝ)).toNNReal = v s.toNNReal
    rw [Real.toNNReal_coe]
  have h1 := green_eq h hs le_rfl
  rw [e1] at h1
  unfold chr charGaussian
  rw [h1]
  have h2 : ∫ z, a.forceMean q w (bR q w) T (W T) 0 z * ψ z = ∫ z, couplingMean q (rpath v) (a.cap T) u z * ψ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport ψ
    · simp only [mean_cf h hL hR hLW hRW hu (hs hz)]
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  rw [h2]
  congr 1
  push_cast; ring

end IGBlueprint.Lib.N29_8Fin

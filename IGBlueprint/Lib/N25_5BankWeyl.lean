import IGBlueprint.S25Bank
import LQGMetric.Field.MarkovWeyl3
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Deterministic final reflection step. A locally integrable odd extension
that annihilates compact Laplacian tests has an everywhere harmonic and
odd representative, by the already formalized distributional Weyl lemma. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open IGBlueprint QuantumZipper LQGMetric
open scoped Distributions

namespace IGBlueprint.Lib.N25_5BankWeyl

/-- The odd extension through the real bank, with value zero on the bank. -/
def oddBank (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  if 0 < z.im then g z else if z.im < 0 then -g (star z) else 0

theorem oddBank_star (g : ℂ → ℝ) (z : ℂ) : oddBank g (star z) = -oddBank g z := by
  unfold oddBank
  rw [show (star z).im = -z.im from Complex.conj_im z,star_star]
  rcases lt_trichotomy z.im 0 with h | h | h
  · simp [h,not_lt_of_ge h.le,neg_pos.mpr h,not_lt_of_ge (neg_nonneg.mpr h.le)]
  · simp [h]
  · simp [h,not_lt_of_ge h.le,neg_neg_of_pos h,not_lt_of_ge (neg_nonpos.mpr h.le)]

/-- Recover the actual odd harmonic representative from the weak equation
on a concentric disk. The representative agrees pointwise with the given
harmonic function throughout the open upper half-disk. -/
theorem oddAcross_of_weak {r : ℝ} {g : ℂ → ℝ}
    (hg : Harmonic (halfDisk r) g)
    (hi : LocallyIntegrableOn (oddBank g) (ball (0 : ℂ) r))
    (hw : ∀ f : MarkovZB.zsSub (ball (0 : ℂ) r),
      ∫ z, oddBank g z * MarkovHarm.cmTestOn (U := ⟨ball (0 : ℂ) r,isOpen_ball⟩) f z = 0) :
    oddAcross r g := by
  let V : Window := ⟨ball (0 : ℂ) r,isOpen_ball⟩
  let T : Fld V := Distribution.ofFun V (oddBank g) volume ⊤
  have hT : ∀ f : MarkovZB.zsSub (V : Set ℂ), T (MarkovHarm.cmTestOn f) = 0 := by
    intro f
    change Distribution.ofFun V (oddBank g) volume ⊤ (MarkovHarm.cmTestOn f) = 0
    rw [Distribution.ofFun_apply hi]
    simpa only [smul_eq_mul,mul_comm] using hw f
  obtain ⟨u,hu,hrep⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T hT
  have huc : ContinuousOn u (V : Set ℂ) := fun z hz => (hu z hz).1.continuousAt.continuousWithinAt
  have hui : LocallyIntegrableOn u (V : Set ℂ) := huc.locallyIntegrableOn V.isOpen.measurableSet
  have he : Distribution.ofFun V (oddBank g) volume ⊤ = Distribution.ofFun V u volume ⊤ := by
    ext φ
    rw [Distribution.ofFun_apply hui]
    exact (hrep φ).trans (by simp only [smul_eq_mul,mul_comm])
  have hae : oddBank g =ᵐ[volume.restrict (V : Set ℂ)] u := Distribution.ofFun_injective hi hui he
  have ha : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ (V : Set ℂ) → oddBank g z = u z :=
    (ae_restrict_iff' V.isOpen.measurableSet).1 hae
  have hc : ContinuousOn g (halfDisk r) := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
  have hD : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball
  have hgu : g =ᵐ[volume.restrict (halfDisk r)] u := by
    apply (ae_restrict_iff' hD.measurableSet).2
    filter_upwards [ha] with z hz hzD
    have hpos : 0 < z.im := hzD.1
    simpa only [oddBank,if_pos hpos] using hz hzD.2
  have hodd : (fun z : ℂ => u (star z)) =ᵐ[volume.restrict (V : Set ℂ)] fun z => -u z := by
    apply (ae_restrict_iff' V.isOpen.measurableSet).2
    have hstar := Complex.conjLIE.measurePreserving.quasiMeasurePreserving.ae ha
    filter_upwards [ha,hstar] with z hz hsz hzV
    have hszV : star z ∈ (V : Set ℂ) := by
      change dist (star z) 0 < r
      change dist z 0 < r at hzV
      simpa only [dist_zero_right,norm_star] using hzV
    have hsz' : oddBank g (star z) = u (star z) := hsz hszV
    rw [← hsz',oddBank_star,hz hzV]
  have hcu : ContinuousOn (fun z : ℂ => u (star z)) (V : Set ℂ) :=
    huc.comp Complex.continuous_conj.continuousOn (fun z hz => by
      change dist (star z) 0 < r
      change dist z 0 < r at hz
      simpa only [dist_zero_right,norm_star] using hz)
  exact ⟨u,hu,(Measure.eqOn_open_of_ae_eq hgu hD hc (huc.mono inter_subset_right)).symm,
    Measure.eqOn_open_of_ae_eq hodd V.isOpen hcu huc.neg⟩

end IGBlueprint.Lib.N25_5BankWeyl

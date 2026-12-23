import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N79_1PosFldCut
import IGBlueprint.Lib.N79_1PosFrmTst

/-!
# `RemainderStep` of 79.1: the two wide bands of a marked cut

`bands`: the union of the two wide bands. The map to the annulus is injective on it, so it is a window in the sense of `Rd`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Pos IGBlueprint.Lib.N79_1Pos.Fld
open IGBlueprint.Lib.N79_1PosSta (cover back points_window greenian_window)
open IGBlueprint.Lib.N80_3Fin (RibbonFits)

variable {I : AnnularCut} {m : Bool → ℝ} {η : ℝ}

def bands (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) : Window := wide I m η false ⊔ wide I m η true

theorem wide_coe (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) : (wide I m η j : Set ℂ) = band I m j (2 * η) := band_coe I m j _

theorem bands_coe (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) :
    (bands I m η : Set ℂ) = (wide I m η false : Set ℂ) ∪ (wide I m η true : Set ℂ) := TopologicalSpace.Opens.coe_sup _ _

theorem wide_bands (j : Bool) : (wide I m η j : Set ℂ) ⊆ bands I m η := by
  rw [bands_coe]; cases j
  · exact subset_union_left
  · exact subset_union_right

/-- The distance of the middle lines. -/
theorem gap (hs : 0 < I.modulus) (hR : RibbonFits I m η) {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) :
    (mark I true + m true * x) - (mark I false + m false * x) ∈ Icc (5 * η * I.modulus) (2 * π - 5 * η * I.modulus) := by
  obtain ⟨-, h1, h2⟩ := hR
  have e1 : mark I true = I.force := rfl
  have e2 : mark I false = I.driver := rfl
  have e3 : N80_3Fin.landing I m true = I.force + m true * I.modulus := rfl
  have e4 : N80_3Fin.landing I m false = I.driver + m false * I.modulus := rfl
  have e5 : fullTurn = 2 * π := rfl
  rw [e3, e4, e5] at h2
  rw [e5] at h1
  rw [e1, e2]
  set s := I.modulus
  set a := I.force - I.driver
  set b := I.force + m true * s - (I.driver + m false * s)
  have hab : I.force + m true * x - (I.driver + m false * x) = a * (1 - x / s) + b * (x / s) := by
    simp only [a, b]; field_simp; ring
  have ht0 : 0 ≤ x / s := div_nonneg hx.1.le hs.le
  have ht1 : 0 ≤ 1 - x / s := by rw [sub_nonneg, div_le_one hs]; exact hx.2.le
  rw [hab]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h1.1 ht1, mul_le_mul_of_nonneg_right h2.1 ht0]
  · nlinarith [mul_le_mul_of_nonneg_right h1.2 ht1, mul_le_mul_of_nonneg_right h2.2 ht0]

theorem width (hR : RibbonFits I m η) : 10 * (η * I.modulus) ≤ 2 * π := by
  have h := hR.2.1.1.trans hR.2.1.2
  have e5 : fullTurn = 2 * π := rfl
  rw [e5] at h; linarith

theorem band_dist {j : Bool} {w : ℂ} (hw : w ∈ (wide I m η j : Set ℂ)) :
    w.re ∈ Ioo 0 I.modulus ∧ |w.im - (mark I j + m j * w.re)| < 2 * (η * I.modulus) := by
  rw [wide_coe] at hw
  refine ⟨hw.1, ?_⟩
  have h := hw.2
  rw [← mul_assoc]; exact h

/-- Two points of the bands which differ by a multiple of the period are equal. -/
theorem bands_period (hs : 0 < I.modulus) (hη : 0 < η) (hR : RibbonFits I m η) {a b : ℂ} (ha : a ∈ (bands I m η : Set ℂ))
    (hb : b ∈ (bands I m η : Set ℂ)) {n : ℤ} (h : b = a + (n * (2 * π) : ℝ) * Complex.I) : b = a := by
  have hre : b.re = a.re := by rw [h, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have him : b.im = a.im + n * (2 * π) := by rw [h, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hsη : 0 < η * I.modulus := mul_pos hη hs
  have hwd := width hR
  have hn : ∀ x : ℝ, x = n * (2 * π) → |x| < 2 * π → b = a := fun x hx h1 => by
    have h0 : n = 0 := by
      by_contra h2
      have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h2
      rw [hx, abs_mul, abs_of_pos Real.two_pi_pos] at h1
      nlinarith [Real.two_pi_pos]
    rw [h, h0]; simp
  have same : ∀ j, a ∈ (wide I m η j : Set ℂ) → b ∈ (wide I m η j : Set ℂ) → b = a := fun j h1 h2 => by
    have h3 := abs_lt.1 (band_dist h1).2
    have h4 := abs_lt.1 (band_dist h2).2
    rw [hre] at h4
    exact hn (b.im - a.im) (by rw [him]; ring) (abs_lt.2 ⟨by linarith [h3.1, h3.2, h4.1, h4.2], by linarith [h3.1, h3.2, h4.1, h4.2]⟩)
  rw [bands_coe] at ha hb
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2
  · exact same _ h1 h2
  · exfalso
    have h3 := abs_lt.1 (band_dist h1).2
    have h4 := abs_lt.1 (band_dist h2).2
    have h5 := gap hs hR (band_dist h1).1
    rw [hre] at h4
    have h6 : 0 < (n : ℝ) * (2 * π) := by linarith [h3.1, h3.2, h4.1, h4.2, h5.1]
    have h7 : (n : ℝ) * (2 * π) < 2 * π := by linarith [h3.1, h3.2, h4.1, h4.2, h5.2]
    have h8 : (0 : ℝ) < n := (mul_pos_iff_of_pos_right Real.two_pi_pos).1 h6
    have h9 : (n : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    have h8' : 0 < n := by exact_mod_cast h8
    have h9' : n < 1 := by exact_mod_cast h9
    omega
  · exfalso
    have h3 := abs_lt.1 (band_dist h1).2
    have h4 := abs_lt.1 (band_dist h2).2
    have h5 := gap hs hR (band_dist h1).1
    rw [hre] at h4
    have h6 : (n : ℝ) * (2 * π) < 0 := by linarith [h3.1, h3.2, h4.1, h4.2, h5.1]
    have h7 : -(2 * π) < (n : ℝ) * (2 * π) := by linarith [h3.1, h3.2, h4.1, h4.2, h5.2]
    have h8 : (n : ℝ) < 0 := by nlinarith [Real.two_pi_pos]
    have h9 : (-1 : ℝ) < n := by nlinarith [Real.two_pi_pos]
    have h8' : n < 0 := by exact_mod_cast h8
    have h9' : -1 < n := by exact_mod_cast h9
    omega
  · exact same _ h1 h2

theorem bands_disj (hs : 0 < I.modulus) (hη : 0 < η) (hR : RibbonFits I m η) :
    Disjoint (wide I m η false : Set ℂ) (wide I m η true : Set ℂ) := by
  refine disjoint_left.2 fun a h1 h2 => ?_
  have h3 := abs_lt.1 (band_dist h1).2
  have h4 := abs_lt.1 (band_dist h2).2
  have h5 := gap hs hR (band_dist h1).1
  have := mul_pos hη hs
  linarith [h3.1, h3.2, h4.1, h4.2, h5.1]

theorem rd (hI : I.marked) (hη : 0 < η) (hR : RibbonFits I m η) :
    Rd I.modulus (N79_1PosSta.E I) (back I) I.window (bands I m η) := by
  have hsub : (bands I m η : Set ℂ) ⊆ I.openStrip := fun w hw => by
    rw [bands_coe] at hw
    rcases hw with h | h
    · exact (band_dist h).1
    · exact (band_dist h).1
  refine ⟨(greenian_window hI).2, cover hI, points_window hI, hsub, fun a ha b hb h => ?_⟩
  obtain ⟨n, hn⟩ := (N79_1PosSta.map_facts hI).2.1 a (hsub ha) b (hsub hb) h
  exact (bands_period hI.2.2.2.1 hη hR ha hb hn).symm

end IGBlueprint.Lib.N79_1Pos.Frm

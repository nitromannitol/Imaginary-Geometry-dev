import IGBlueprint.Lib.N2_2Ref
import InteractingSLE.Frozen.Spec.existsUnique_isBoundedHarmonicExtension_forceBoundaryData

/-! The bounded harmonic extension of an ordered word on the upper
half-plane, with separate left and right bank contributions. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper
open scoped Real
namespace IGBlueprint.Lib.N4_1

theorem mean_expansion (w : Word) (q : ℝ) (hw : w.ordered) {z : ℂ} (hz : z ∈ H) :
    w.mean q z = lam q * (1 - 2 * (arg z / π) -
      (∑ i, w.ρL i * (arg (z-w.xL i) / π)) +
      (∑ i, w.ρR i * (1 - arg (z-w.xR i) / π))) := by
  obtain ⟨u,-,hu⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    q w.ρL w.ρR w.xL w.xR
  have h := hu _ (InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt q
    (InteractingSLE.Ito.weightWord w.ρL w.ρR) w.xL w.xR)
  rw [hu _ (N2_2Integrand.mean_ext w q) hz,← h hz]
  change lam q * (-1 + 2 * InteractingSLE.Impl.jumpExt 0 z
      - (∑ i, w.ρL i * (1 - InteractingSLE.Impl.jumpExt (min 0 (w.xL i)) z))
      + (∑ i, w.ρR i * InteractingSLE.Impl.jumpExt (max 0 (w.xR i)) z)) = _
  simp only [InteractingSLE.Impl.jumpExt_eq,fun i => min_eq_right (hw.2.1 i),
    fun i => max_eq_right (hw.2.2.2 i),ofReal_zero,sub_zero,sub_sub_cancel]
  ring

theorem difference_of_means {w w' : Word} {z z' : ℂ}
    (hw : w.ordered) (hw' : w'.ordered) (hz : z ∈ H) (hz' : z' ∈ H)
    {L R D : ℝ} (q : ℝ)
    (hL : |(∑ i, w.ρL i * arg (z-w.xL i)) -
      (∑ i, w'.ρL i * arg (z'-w'.xL i))| ≤ L)
    (hR : |(∑ i, w.ρR i * (π-arg (z-w.xR i))) -
      (∑ i, w'.ρR i * (π-arg (z'-w'.xR i)))| ≤ R)
    (hd : |arg z - arg z'| ≤ D) :
    |w.mean q z - w'.mean q z'| ≤ |lam q / π| * (2*D + L + R) := by
  have e (b : Word) (hb : b.ordered) (v : ℂ) (hv : v ∈ H) :
      b.mean q v = (lam q / π) * (π - 2 * arg v -
        (∑ i, b.ρL i * arg (v-b.xL i)) + (∑ i, b.ρR i * (π-arg (v-b.xR i)))) := by
    have t (a : ℝ) : 1 - a / π = (π-a)/π := by rw [sub_div,div_self Real.pi_ne_zero]
    rw [mean_expansion b q hb hv]
    simp only [t,← mul_div_assoc,← Finset.sum_div]
    field_simp
  rw [e w hw z hz,e w' hw' z' hz',← mul_sub,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le] at hL hR hd ⊢
  constructor <;> linarith

end IGBlueprint.Lib.N4_1

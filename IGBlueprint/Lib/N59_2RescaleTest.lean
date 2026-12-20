import IGBlueprint.Lib.N59_2ThinMass
import IGBlueprint.Lib.N59_2VerticalChart

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- Undo a vertical thin-test scaling on an actual compact smooth test. -/
def rescaleTest {U : Window} (φ : Test U) {d : ℝ} (hd : 0<d) : PlaneTest := by
  let f (z : ℂ) := d⁻¹*φ (verticalScale d⁻¹ (inv_ne_zero hd.ne') z)
  have hdiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    contDiff_const.mul (φ.contDiff.comp (verticalScale d⁻¹ (inv_ne_zero hd.ne')).toContinuousLinearMap.contDiff)
  let K := verticalScale d hd.ne' '' tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport.image (verticalScale d hd.ne').continuous
  have hs : Function.support f⊆K := by
    intro z hz
    refine ⟨verticalScale d⁻¹ (inv_ne_zero hd.ne') z,subset_tsupport _ (fun h => hz (by change d⁻¹*φ (verticalScale d⁻¹ (inv_ne_zero hd.ne') z)=0; rw [h,mul_zero])),?_⟩
    apply Complex.ext <;> simp [←mul_assoc,hd.ne']
  exact ⟨f,hdiff,hK.of_isClosed_subset isClosed_closure (closure_minimal hs hK.isClosed),subset_univ _⟩

theorem rescaleTest_apply {U : Window} (φ : Test U) {d : ℝ} (hd : 0<d) (z : ℂ) :
    rescaleTest φ hd z=d⁻¹*φ (verticalScale d⁻¹ (inv_ne_zero hd.ne') z) := rfl

theorem rescaleTest_thin {U : Window} (φ : Test U) {d : ℝ} (hd : 0<d) (z : ℂ) :
    d*rescaleTest φ hd ((z.re:ℂ)+(d*z.im:ℝ)*I)=φ z := by
  have hz : ((z.re:ℂ)+(d*z.im:ℝ)*I)=verticalScale d hd.ne' z := by
    apply Complex.ext <;> simp
  rw [hz,rescaleTest_apply]
  have he : verticalScale d⁻¹ (inv_ne_zero hd.ne') (verticalScale d hd.ne' z)=z := by
    apply Complex.ext <;> simp [←mul_assoc,hd.ne']
  rw [he,←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]

theorem rescaleTest_mass {U : Window} (φ : Test U) {d : ℝ} (hd : 0<d) :
    (∫ z : ℂ,rescaleTest φ hd z)=∫ z : ℂ,φ z := by
  rw [←thin_mass (rescaleTest φ hd) hd]
  exact integral_congr_ae (ae_of_all _ (rescaleTest_thin φ hd))

theorem rescaleTest_support {U : Window} (φ : Test U) {d : ℝ} (hd : 0<d) :
    tsupport (rescaleTest φ hd)⊆verticalScale d hd.ne' '' tsupport φ := by
  apply closure_minimal
  · intro z hz
    refine ⟨verticalScale d⁻¹ (inv_ne_zero hd.ne') z,subset_tsupport _ (fun h => hz (by rw [rescaleTest_apply,h,mul_zero])),?_⟩
    apply Complex.ext <;> simp [←mul_assoc,hd.ne']
  · exact (φ.hasCompactSupport.image (verticalScale d hd.ne').continuous).isClosed

end IGBlueprint.Lib.N59_2

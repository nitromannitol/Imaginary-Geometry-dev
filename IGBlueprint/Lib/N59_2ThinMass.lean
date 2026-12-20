import IGBlueprint.Fields
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N59_2

/-- Rescaling only the height, with reciprocal Jacobian, preserves the
mass of the compact smooth test used for a literal real-bank reading. -/
theorem thin_mass_continuous (φ : ℂ→ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) {d : ℝ} (hd : 0<d) :
    (∫ z : ℂ, d*φ (z.re+(d*z.im:ℝ)*I))=∫ z : ℂ, φ z := by
  let f (q : ℝ×ℝ) := φ ((q.1:ℂ)+(d*q.2:ℝ)*I)
  let g (q : ℝ×ℝ) := φ ((q.1:ℂ)+(q.2:ℂ)*I)
  have hg : Continuous g := hφ.comp (by fun_prop)
  have hf : Continuous f := hφ.comp (by fun_prop)
  have hfc : HasCompactSupport f := by
    let S := (fun z : ℂ => (z.re,z.im/d)) '' tsupport φ
    have hSc : IsCompact S := hφc.image (by fun_prop)
    have hs : Function.support f⊆S := by
      intro q hq
      refine ⟨(q.1:ℂ)+(d*q.2:ℝ)*I,subset_tsupport _ hq,?_⟩
      apply Prod.ext
      · simp
      · simp [mul_div_cancel_left₀ _ hd.ne']
    exact hSc.of_isClosed_subset isClosed_closure (closure_minimal hs hSc.isClosed)
  have hgc : HasCompactSupport g := by
    let S := (fun z : ℂ => (z.re,z.im)) '' tsupport φ
    have hSc : IsCompact S := hφc.image (by fun_prop)
    have hs : Function.support g⊆S := by
      intro q hq
      exact ⟨(q.1:ℂ)+(q.2:ℂ)*I,subset_tsupport _ hq,by simp⟩
    exact hSc.of_isClosed_subset isClosed_closure (closure_minimal hs hSc.isClosed)
  have hmp := Complex.volume_preserving_equiv_real_prod
  have h1 : (∫ z : ℂ,d*φ (z.re+(d*z.im:ℝ)*I))=∫ q : ℝ×ℝ,d*f q := by
    rw [← hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
    rfl
  have h2 : (∫ z : ℂ,φ z)=∫ q : ℝ×ℝ,g q := by
    rw [← hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
    apply integral_congr_ae
    exact ae_of_all _ fun z => congrArg φ (Complex.re_add_im z).symm
  rw [h1,h2,show (volume : Measure (ℝ×ℝ))=volume.prod volume from rfl,
    integral_prod _ ((hf.integrable_of_hasCompactSupport hfc).const_mul d),
    integral_prod _ (hg.integrable_of_hasCompactSupport hgc)]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y : ℝ,d*φ ((x:ℂ)+(d*y:ℝ)*I))=(∫ y : ℝ,φ ((x:ℂ)+(y:ℂ)*I))
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y : ℝ => φ ((x:ℂ)+(y:ℂ)*I)),
    abs_inv,abs_of_pos hd,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]

theorem thin_mass (φ : PlaneTest) {d : ℝ} (hd : 0<d) :
    (∫ z : ℂ,d*φ (z.re+(d*z.im:ℝ)*I))=∫ z : ℂ,φ z :=
  thin_mass_continuous φ φ.contDiff.continuous φ.hasCompactSupport hd

end IGBlueprint.Lib.N59_2

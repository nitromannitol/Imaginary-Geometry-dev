import IGBlueprint.Lib.N59_2ThinMass

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N59_2

/-- A vertical rescaling is the actual smooth compact test selected by
`asTest` whenever its support belongs to the window. -/
theorem thin_asTest_apply {U : Window} (φ : PlaneTest) {d : ℝ} (hd : 0<d)
    (hS : tsupport (fun z : ℂ => d*φ (z.re+(d*z.im:ℝ)*I))⊆points U) :
    ∀ z, asTest U (fun z : ℂ => d*φ (z.re+(d*z.im:ℝ)*I)) z=d*φ (z.re+(d*z.im:ℝ)*I) := by
  let f (z : ℂ) := d*φ (z.re+(d*z.im:ℝ)*I)
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    have hR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => (z.re:ℂ)) :=
      Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
    have hI : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => (d*z.im:ℝ)) :=
      contDiff_const.mul Complex.imCLM.contDiff
    exact contDiff_const.mul (φ.contDiff.comp (hR.add ((Complex.ofRealCLM.contDiff.comp hI).mul contDiff_const)))
  let K := (fun z : ℂ => (z.re:ℂ)+(z.im/d:ℝ)*I) '' tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport.image (by fun_prop)
  have hsup : Function.support f⊆K := by
    intro z hz
    let w := (z.re:ℂ)+(d*z.im:ℝ)*I
    have hw : w∈tsupport φ := subset_tsupport _ (fun h => hz (by change d*φ w=0; rw [h,mul_zero]))
    refine ⟨w,hw,?_⟩
    apply Complex.ext
    · simp [w]
    · simp [w, mul_div_cancel_left₀ _ hd.ne']
  have hc : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure (closure_minimal hsup hK.isClosed)
  let ψ : Test U := ⟨f,hs,hc,hS⟩
  exact Classical.epsilon_spec (p:=fun ψ : Test U => ∀ z,ψ z=f z) ⟨ψ,fun _ => rfl⟩

theorem thin_asTest_mass {U : Window} (φ : PlaneTest) {d : ℝ} (hd : 0<d)
    (hS : tsupport (fun z : ℂ => d*φ (z.re+(d*z.im:ℝ)*I))⊆points U) :
    (∫ z, asTest U (fun z : ℂ => d*φ (z.re+(d*z.im:ℝ)*I)) z)=∫ z,φ z := by
  rw [show (fun z => asTest U (fun z : ℂ => d*φ (z.re+(d*z.im:ℝ)*I)) z)=
      fun z : ℂ => d*φ (z.re+(d*z.im:ℝ)*I) from funext (thin_asTest_apply φ hd hS)]
  exact thin_mass φ hd

end IGBlueprint.Lib.N59_2

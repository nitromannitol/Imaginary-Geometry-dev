import IGBlueprint.Lib.N2_3Restrict
import SmallGammaGeodesics.CC.Pullback
import SupercriticalConformalCovariance.ZBConformal.Pullback
import QuantumZipper.Proofs.Complex.BasicsCayley

/-! Composition of distributional chart transport on arbitrary nested open
windows. The test functions are pushed with the exact area Jacobians, and the
additive corrections combine by composition. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N4_6FieldCompose

open IGBlueprint SupercriticalConformalCovariance

/-- The concrete push of a test, on an arbitrary ambient window, computes the
frozen pullback with its additive continuous correction. -/
theorem pullAdd_rule {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) :
    ∃ P : Test V → Test U, (∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V) ∧
      (∀ (h : Fld U) (φ : Test V), pullAdd V f b h φ = h (P φ) + ∫ z, b z * φ z) ∧
      (∀ (a : ℂ → ℝ) (φ : Test V), ∫ y, a y * P φ y = ∫ z, a (f z) * φ z) ∧
      ∀ (φ : Test V), ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
  let W : Window := ⟨f '' points V, SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hd hi⟩
  have hW : W ≤ U := image_subset_iff.2 hm
  have hbij : IsConformalBijection f V W := ⟨hd,hi.bijOn_image⟩
  let P : Test V → Test U := fun φ => asTest U (confPushTest hbij φ)
  have hval (φ : Test V) (z : ℂ) : P φ z = confPushTest hbij φ z := by
    change asTest U (confPushTest hbij φ) z = _
    rw [N2_3R.asTest_eq hW]
    simp [N2_3R.incl,TestFunction.monoCLM_apply,hW]
  have hs (φ : Test V) : tsupport (P φ : ℂ → ℝ) ⊆ f '' points V := by
    rw [show (P φ : ℂ → ℝ) = confPushTest hbij φ from funext (hval φ)]
    exact (confPushTest hbij φ).tsupport_subset
  have hne (z : ℂ) (hz : z ∈ points V) : deriv f z ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
  have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z :=
    fun z hz => hi.leftInvOn_invFunOn hz
  have hderiv (z : ℂ) (hz : z ∈ points V) :
      deriv (Function.invFunOn f (points V)) (f z) = (deriv f z)⁻¹ := by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hd hi hinv ⟨z,hz,rfl⟩
    rw [hinv z hz] at h
    exact h.deriv
  have hj (φ : Test V) (z : ℂ) (hz : z ∈ points V) : P φ (f z) * ‖deriv f z‖^2 = φ z := by
    rw [hval]
    change (W : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points V)) y‖^2 *
      φ (Function.invFunOn f (points V) y)) (f z) * _ = _
    rw [indicator_of_mem (show f z ∈ (W : Set ℂ) from ⟨z,hz,rfl⟩),hderiv z hz,hinv z hz,norm_inv]
    field_simp [norm_ne_zero_iff.2 (hne z hz)]
  have hspec (h : Fld U) : PullAdd f b h (pullAdd V f b h) := by
    refine Classical.epsilon_spec (p := PullAdd f b h)
      ⟨ZBConformal.distPullback hbij (restrictField W h) + Distribution.ofFun V b volume ⊤,
        fun φ => ⟨P φ,hs φ,hj φ,?_⟩⟩
    show ZBConformal.distPullback hbij (restrictField W h) φ + Distribution.ofFun V b volume ⊤ φ = _
    rw [ZBConformal.distPullback_apply,N2_3R.restrictField_apply hW,
      Distribution.ofFun_apply (hb.locallyIntegrableOn V.isOpen.measurableSet)]
    congr 1
    congr 1
    funext z
    rw [smul_eq_mul,mul_comm]
  refine ⟨P,hs,fun h φ => ?_,fun a φ => ?_,hj⟩
  · obtain ⟨ψ,hψs,hψ,hk⟩ := hspec h φ
    have he : ψ = P φ := by
      ext y
      by_cases hy : y ∈ f '' points V
      · obtain ⟨z,hz,rfl⟩ := hy
        exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 (hne z hz)))
          ((hψ z hz).trans (hj φ z hz).symm)
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hψs h)),
          image_eq_zero_of_notMem_tsupport (fun h => hy (hs φ h))]
    rw [hk,he]
  · have he : (fun y => a y * P φ y) = fun y => a y * confPushTest hbij φ y := funext fun y => by rw [hval]
    rw [he]
    exact ZBConformal.integral_mul_confPushTest hbij φ a

/-- Multiplying a continuous function on a window by a test gives an
integrable function on the plane. -/
theorem integrable_mul_test {U : Window} {a : ℂ → ℝ} (ha : ContinuousOn a (points U)) (φ : Test U) :
    Integrable fun z => a z * φ z := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hon : IntegrableOn (fun z => a z * φ z) (tsupport φ) :=
    ((ha.mono φ.tsupport_subset).mul φ.continuous.continuousOn).integrableOn_compact hK
  refine hon.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]

/-- The frozen transport is functorial when additive corrections are
composed. All three windows may be proper subdomains. -/
theorem pullAdd_comp {U V W : Window} {f g : ℂ → ℂ} {a b : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (points V)) (hfi : InjOn f (points V))
    (hfm : MapsTo f (points V) (points U)) (ha : ContinuousOn a (points V))
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points V)) (hb : ContinuousOn b (points W)) (h : Fld U) :
    pullAdd W g b (pullAdd V f a h) = pullAdd W (f ∘ g) (fun z => a (g z) + b z) h := by
  obtain ⟨P,hPs,hPe,hPi,hPj⟩ := pullAdd_rule hf hfi hfm ha
  obtain ⟨Q,hQs,hQe,hQi,hQj⟩ := pullAdd_rule hg hgi hgm hb
  have hdi := hf.comp hg hgm
  have hdi' := hfi.comp hgi hgm
  have hmi := hfm.comp hgm
  have hai := (ha.comp hg.continuousOn hgm).add hb
  obtain ⟨R,hRs,hRe,hRi,hRj⟩ := pullAdd_rule hdi hdi' hmi hai
  have hneF (x : ℂ) (hx : x ∈ points V) : deriv f x ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hf hfi hx
  have hneG (x : ℂ) (hx : x ∈ points W) : deriv g x ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hg hgi hx
  refine ContinuousLinearMap.ext fun φ => ?_
  have he : P (Q φ) = R φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨x,hx,rfl⟩ := hy
      by_cases hx' : x ∈ g '' points W
      · obtain ⟨z,hz,rfl⟩ := hx'
        have hfd := (hf.differentiableAt (V.isOpen.mem_nhds hx)).hasDerivAt
        have hgd := (hg.differentiableAt (W.isOpen.mem_nhds hz)).hasDerivAt
        have hderiv : deriv (f ∘ g) z = deriv f (g z) * deriv g z := (hfd.comp z hgd).deriv
        have hJ := hRj φ z hz
        rw [hderiv,norm_mul,mul_pow] at hJ
        have hJ' := hPj (Q φ) (g z) hx
        apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 (hneF _ hx)))
          (pow_ne_zero _ (norm_ne_zero_iff.2 (hneG _ hz))))
        change P (Q φ) (f (g z)) * (‖deriv f (g z)‖^2 * ‖deriv g z‖^2) = _
        rw [← mul_assoc,hJ',hQj φ z hz]
        exact hJ.symm
      · have hq0 : Q φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hx' (hQs φ h'))
        have hp0 := hPj (Q φ) x hx
        rw [hq0] at hp0
        have hp : P (Q φ) (f x) = 0 := (mul_eq_zero.1 hp0).resolve_right
          (pow_ne_zero _ (norm_ne_zero_iff.2 (hneF x hx)))
        have hr : f x ∉ (f ∘ g) '' points W := by
          rintro ⟨z,hz,hze⟩
          exact hx' ⟨z,hz,hfi (hgm hz) hx hze⟩
        rw [hp,image_eq_zero_of_notMem_tsupport (fun h' => hr (hRs φ h'))]
    · have hr : y ∉ (f ∘ g) '' points W := fun ⟨z,hz,hze⟩ => hy ⟨g z,hgm hz,hze⟩
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hPs _ h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hr (hRs φ h'))]
  have hi1 := integrable_mul_test (ha.comp hg.continuousOn hgm) φ
  have hi2 := integrable_mul_test hb φ
  change Integrable (fun z => a (g z) * φ z) at hi1
  calc
    _ = (pullAdd V f a h) (Q φ) + ∫ z, b z * φ z := hQe _ φ
    _ = (h (R φ) + ∫ z, a (g z) * φ z) + ∫ z, b z * φ z := by rw [hPe,he,hQi]
    _ = h (R φ) + ∫ z, (a (g z) + b z) * φ z := by
      rw [add_assoc,← integral_add hi1 hi2]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    _ = _ := (hRe h φ).symm

end IGBlueprint.Lib.N4_6FieldCompose

import IGBlueprint.Lib.N4_1Gen
import SupercriticalConformalCovariance.Reversal.Inverse

/-! # Node 4.1, (ii-a): the cap record (IG.tex 1481-1484)

Take the record `ρ = id` of the middle field and `K` the image of the middle cap in the common
chart. Then:
* `localField_local` (N4_1Proj): the middle field reads the field only on `K`;
* `capRead_id` (`CapRead` for `ρ = id`): every test supported in `K` is read off the middle
  field. It is the conformal push of a test of the middle cap (`push_surj`, using the inverse
  transport `confPushTest_inverse_right`), so `h χ = localField h φ - ∫ g φ` for every field `h`.

So (ii) reduces to the exterior density `ExtDense` for `K` (`agreement_graph_ext`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N4_1

open IGBlueprint IGBlueprint.Lib.CurveBorel

section Pull

variable {V : Window} {f : ℂ → ℂ} {g : ℂ → ℝ}

/-- **Every test supported in the image is a conformal push**, and pulling back reads it. -/
theorem pullAdd_of_image (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hH : MapsTo f (points V) IGBlueprint.H) (hd0 : ∀ z ∈ points V, deriv f z ≠ 0)
    (hg : ContinuousOn g (points V)) (χ : HTest) (hχ : tsupport (χ : ℂ → ℝ) ⊆ f '' points V) :
    ∃ φ : Test V, ∀ h : HField, pullAdd V f g h φ = h χ + ∫ z, g z * φ z := by
  set Wo : Window := ⟨f '' points V, SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hd hi⟩
    with hWodef
  have hbij : SupercriticalConformalCovariance.IsConformalBijection f V Wo :=
    ⟨hd, hi.bijOn_image⟩
  have hWo : Wo ≤ hWin := by
    rintro _ ⟨z, hz, rfl⟩
    exact hH hz
  set P : Test V → HTest := fun φ =>
    asTest hWin (SupercriticalConformalCovariance.confPushTest hbij φ) with hPdef
  have hval : ∀ φ y, P φ y = SupercriticalConformalCovariance.confPushTest hbij φ y :=
    fun φ y => N4_7.asTest_apply hWo _ y
  have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z :=
    fun z hz => hi.leftInvOn_invFunOn hz
  have hderiv : ∀ z ∈ points V,
      deriv (Function.invFunOn f (points V)) (f z) = (deriv f z)⁻¹ := by
    intro z hz
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hd hi hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at h
    exact h.deriv
  have hP2 : ∀ φ : Test V, ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
    intro φ z hz
    rw [hval]
    change (Wo : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points V)) y‖ ^ 2 *
      φ (Function.invFunOn f (points V) y)) (f z) * _ = _
    rw [indicator_of_mem (show f z ∈ (Wo : Set ℂ) from ⟨z, hz, rfl⟩), hderiv z hz, hinv z hz,
      norm_inv]
    have hn : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
    field_simp
  have hP1 : ∀ φ : Test V, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V := by
    intro φ
    have he : (P φ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest hbij φ :=
      funext (hval φ)
    rw [he]
    exact (SupercriticalConformalCovariance.confPushTest hbij φ).tsupport_subset
  have hspec : ∀ h : HField, PullAdd f g h (pullAdd V f g h) := by
    intro h
    refine Classical.epsilon_spec (p := PullAdd f g h)
      ⟨SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) +
        Distribution.ofFun V g volume ⊤, fun φ => ⟨P φ, hP1 φ, hP2 φ, ?_⟩⟩
    show SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) φ +
      Distribution.ofFun V g volume ⊤ φ = _
    rw [SupercriticalConformalCovariance.ZBConformal.distPullback_apply,
      N4_7.restrictField_apply hWo,
      Distribution.ofFun_apply (hg.locallyIntegrableOn V.isOpen.measurableSet)]
    congr 1
    congr 1
    funext z
    rw [smul_eq_mul, mul_comm]
  have hPf : ∀ (h : HField) (φ : Test V), pullAdd V f g h φ = h (P φ) + ∫ z, g z * φ z := by
    intro h φ
    obtain ⟨ψ, hψs, hψ, hkφ⟩ := hspec h φ
    have hψe : ψ = P φ := by
      ext y
      by_cases hy : y ∈ f '' points V
      · obtain ⟨z, hz, rfl⟩ := hy
        have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 z hz))
        exact mul_right_cancel₀ hn ((hψ z hz).trans (hP2 φ z hz).symm)
      · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hψs h')),
          image_eq_zero_of_notMem_tsupport (fun h' => hy (hP1 φ h'))]
    rw [hkφ, hψe]
  set ψ : Test Wo := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ⟩ with hψdef
  set φ : Test V :=
    SupercriticalConformalCovariance.confPushTest
      (SupercriticalConformalCovariance.Reversal.inverse_conformal hbij) ψ with hφdef
  have hpush : SupercriticalConformalCovariance.confPushTest hbij φ = ψ :=
    SupercriticalConformalCovariance.Reversal.confPushTest_inverse_right hbij ψ
  have hPφ : P φ = χ := by
    ext y
    rw [hval, hpush]
    rfl
  exact ⟨φ, fun h => by rw [hPf, hPφ]⟩

end Pull

section Launch

variable {N : Nest} {A : Launch}

/-- The image of the middle cap in the common chart. -/
abbrev midK (N : Nest) (A : Launch) : Set ℂ := localCoord A.embed '' points N.middle.inside

/-- **(ii-a) The cap record**: with `ρ = id`, every test supported in the image of the middle cap
is read off the middle field, for every field. -/
theorem capRead_id (hN : N.valid) (hA : A.valid N) (q : ℝ) :
    CapRead q N A (id : Fld N.middle.inside → Fld N.middle.inside) (midK N A) := by
  intro χ hχ
  have hsub := middle_subset_outer hN
  obtain ⟨-, -, -, -, -, -, hd, ⟨hac, harg⟩, -⟩ := id hA
  obtain ⟨φ, hφ⟩ := pullAdd_of_image (V := N.middle.inside) (g := fun z => -chi q * A.arg z)
    (hd.mono hsub) ((injOn_localCoord hA).mono hsub) (fun z hz => (embed_pt hA (hsub hz)).2)
    (fun z hz => (harg z (hsub hz)).1) (continuousOn_const.mul (hac.mono hsub)) χ hχ
  refine ⟨fun T => T φ - ∫ z, -chi q * A.arg z * φ z,
    (N25_2.measurable_eval φ).sub measurable_const, Eventually.of_forall fun x => ?_⟩
  show x.2 χ = pullAdd N.middle.inside _ _ x.2 φ - _
  rw [hφ]
  ring

/-- **L3 clause 1 from the exterior density** of the middle image: the cap record and the stop
facts are discharged. -/
theorem agreement_graph_ext {q : ℝ} (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    {v : ℕ → HTest} (hv : OrthonormalSeq v)
    (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) (midK N A))
    (hvF : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) (pt ⁻¹' capF N A))
    (hdense : ExtDense q A (midK N A) v) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      ∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1 :=
  agreement_graph_gen' hq hN hA measurable_id (localField_local hN hA q) hv hd hvF
    (generates_of hN hA measurable_id (capRead_id hN hA q) hdense)

end Launch

end IGBlueprint.Lib.N4_1

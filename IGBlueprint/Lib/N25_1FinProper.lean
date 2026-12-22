import IGBlueprint.Lib.N25_1FinIso
import IGBlueprint.Lib.N30_2InteriorNoise
import IGBlueprint.Lib.N25_2GffLaw
import LQGMetric.Field.HarmLocA

/-!
# Node 25.1: the isometry of a proper window

For a free field in an admissible window, `Iso b P h 0` is obtained from the Cameron–Martin
isometry of the field itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  QuantumZipper QuantumZipper.K3 N30_2ZeroBoundaryIso

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem integral_cis_gauss {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : ∫ x, X x ∂P = 0) :
    ∫ x, cis (X x) ∂P = egau (Var[X; P]) := by
  have hm : AEMeasurable X P := hX.aemeasurable
  have h1 : ∫ x, cis (X x) ∂P = charFun (P.map X) 1 := by
    rw [charFun_apply_real, integral_map hm (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [cis]
    congr 1; push_cast; ring
  rw [h1, hX.map_eq_gaussianReal, charFun_gaussianReal, h0, egau, Complex.ofReal_exp]
  congr 1
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  push_cast; ring

/-- Independence in the form used in `Iso.decor`. -/
theorem setIntegral_cis_of_indep {X : Type} [MeasurableSpace X] {Y : Ω → ℝ} {F : Ω → X}
    (hY : Measurable Y) (hF : Measurable F) (h : IndepFun Y F P) {B : Set Ω}
    (hB : MeasurableSet[observed F] B) :
    ∫ x in B, cis (Y x) ∂P = P.real B • ∫ x, cis (Y x) ∂P := by
  have hc := condExp_indep_eq (μ := P) (m₁ := observed Y) (m₂ := observed F) (f := fun x => cis (Y x))
    hY.comap_le hF.comap_le
    ((measurable_cis.comp (comap_measurable Y)).stronglyMeasurable) h
  have h1 := setIntegral_condExp (μ := P) hF.comap_le (integrable_cis hY.aemeasurable) hB
  refine h1.symm.trans ((setIntegral_congr_ae (hF.comap_le _ hB)
    (hc.mono fun x hx _ => hx)).trans ?_)
  rw [setIntegral_const]

/-- Transport from the space of the field to the common space and back. -/
def back (U : Opens ℂ) : HH →L[ℝ] gradClosure (U : Set ℂ) (zeroSpace U) :=
  ContinuousLinearMap.comp (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (M₂ := rg U)
    (cmIso hgm.1 U).equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap
    (rg U).orthogonalProjectionOnto

theorem back_cmIso (U : Opens ℂ) (u : gradClosure (U : Set ℂ) (zeroSpace U)) :
    back U (cmIso hgm.1 U u) = u := by
  have hm : cmIso hgm.1 U u ∈ rg U := ⟨u, rfl⟩
  have h1 : (rg U).orthogonalProjectionOnto (cmIso hgm.1 U u) = ⟨_, hm⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, hm⟩ : rg U)
  show (cmIso hgm.1 U).equivRange.symm ((rg U).orthogonalProjectionOnto (cmIso hgm.1 U u)) = u
  rw [h1]
  exact (cmIso hgm.1 U).equivRange.symm_apply_apply u

theorem toTest_eq (U : Opens ℂ) (f : zsSub (U : Set ℂ)) :
    extC U (cmTestOn f) = cmTest (zsTest f.2) := by
  ext z; rw [coe_extC]; rfl

theorem win_inter (U : Window) (T : Set ℂ) :
    points (win (points U ∩ T)) = points U ∩ interior T := by
  show interior (points U ∩ T) = _
  rw [interior_inter, show interior (points U) = points U from U.isOpen.interior_eq]

omit mΩ in
theorem proper_measurable {U : Window} {m : ℂ → ℝ} {h : Ω → Fld U}
    {O : Window} (hO : O ≤ U) (φ : Test U) (hφ : tsupport (φ : ℂ → ℝ) ⊆ points O) :
    Measurable[sees (Background.proper U m) h O] fun x => h x φ := by
  have e : (fun x => h x φ) = fun x => ((Background.proper U m).gauge.localize O (h x))
      (⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩ : Test O) :=
    funext fun x => (fld_apply_cut hO (h x) φ hφ).symm
  rw [e]
  exact (N2_3R.measurable_fld_iff.1 measurable_id _).comp (comap_measurable _)

theorem sees_le_proper {U : Window} {m : ℂ → ℝ} {h : Ω → Fld U} (hh : Measurable h)
    {O : Window} (hO : O ≤ U) : sees (Background.proper U m) h O ≤ mΩ :=
  ((N2_3R.measurable_restrictField hO).comp hh).comap_le

/-- **The isometry of a proper window.** -/
def isoProper {U : Window} (hU : Greenian U) {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    {h : Ω → Fld U} (hh : GFF P h m) : Iso (Background.proper U m) P h 0 := by
  have hmi : LocallyIntegrableOn m (points U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  have hz : IsZeroBoundaryGFF U (fun ω => h ω - regular U m) P := ((N25_2.gff_iff hmi).1 hh).2.2
  let L : HH →L[ℝ] Lp ℝ 2 P := (zbIso hz hU.2).toContinuousLinearMap.comp (back U)
  have hLI : ∀ u, L (cmIso hgm.1 U u) = zbIso hz hU.2 u := fun u => by
    show zbIso hz hU.2 (back U (cmIso hgm.1 U u)) = _
    rw [back_cmIso]
  have hreg : ∀ φ : Test U, regular U m φ = ∫ z, m z * φ z := N25_2.regular_apply hmi
  have hLφ : ∀ φ : Test U, (L (rv U (extC U φ)) : Ω → ℝ) =ᵐ[P]
      fun x => h x φ - ∫ z, m z * φ z := fun φ => by
    have e : rv U (extC U φ) = cmIso hgm.1 U ⟨zbRiesz U φ, zbRiesz_mem φ⟩ := by
      rw [rv, extVec, indicator_extC]; rfl
    rw [e, hLI, zbIso_riesz hz hU.2]
    refine (memLp_eval hz φ).coeFn_toLp.trans (ae_of_all _ fun x => ?_)
    show h x φ - regular U m φ = _
    rw [hreg]
  have hLf : ∀ f : zsSub (U : Set ℂ), (L (gd (up f)) : Ω → ℝ) =ᵐ[P]
      fun x => (h x - regular U m) (cmTestOn f) := fun f => by
    rw [← cmLin_eq_gd, ← cmIso_gradLin, hLI, zbIso_gradLin]
    exact (memLp_eval hz (cmTestOn f)).coeFn_toLp
  have hloc : ∀ (T : Set ℂ) (hT : IsClosed T) (ε : ℝ) (S : Set ℂ) (O : Window), 0 < ε →
      thickening ε T ⊆ S → (Bornology.IsBounded T ∨ Bornology.IsBounded Tᶜ) → O ≤ U →
      points U ∩ S ⊆ points O → ∀ φ : Test U,
        AEStronglyMeasurable[sees (Background.proper U m) h O]
          (fun x => h x φ - L (rv (off U T hT) (extC U φ)) x) P := by
    intro T hT ε S O hε hTS hb hO hSO φ
    have h1 := meas_of_closure (P := P) (sees_le_proper (m := m) hh.2.1 hO) L (A := rv U ''
      {χ : TestC | tsupport (χ : ℂ → ℝ) ⊆ (U : Set ℂ) ∩ S}) (fun v hv => by
        obtain ⟨χ, hχ, rfl⟩ := hv
        have hχU : tsupport (χ : ℂ → ℝ) ⊆ points U := fun x hx => (hχ hx).1
        rw [← extC_cutTest (U := U) χ hχU]
        have hme := proper_measurable (m := m) (h := h) hO (cutTest U χ hχU) fun x hx => hSO (hχ hx)
        exact ⟨_, (hme.sub_const _).stronglyMeasurable, hLφ _⟩)
      (split_proper hU.2 hT hε hTS hb (extC U φ))
    have h2 : (fun x => h x φ - L (rv (off U T hT) (extC U φ)) x) =ᵐ[P]
        fun x => L (rv U (extC U φ) - rv (off U T hT) (extC U φ)) x + ∫ z, m z * φ z := by
      rw [map_sub]
      filter_upwards [hLφ φ, Lp.coeFn_sub (L (rv U (extC U φ))) (L (rv (off U T hT) (extC U φ)))]
        with x h3 h4
      rw [h4, Pi.sub_apply, h3]; ring
    exact (h1.add aestronglyMeasurable_const).congr h2.symm
  refine ⟨L, fun f => ?_, fun T hT v hv B hB => ?_, fun T hT ε S O hε hTS hb _ _ hO hSO φ _ =>
    hloc T hT ε S O hε hTS hb hO hSO φ, fun T hT ε S O hε hTS hb _ _ hO hSO φ _ =>
    continuous_cis.comp_aestronglyMeasurable (hloc T hT ε S O hε hTS hb hO hSO φ)⟩
  · refine (hLf f).trans (ae_of_all _ fun x => ?_)
    show h x (cmTestOn f) - regular U m (cmTestOn f) = _
    have h0 := HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hm (zsTest f.2) f.2.2.2
    rw [hreg]
    show _ - (∫ z, m z * cmTest (zsTest f.2) z) = _
    rw [h0, sub_zero]
    rfl
  · refine decor_of_dense L (fun f => ?_) hv
    let f' : zsSub (U : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans (off_le U hT)⟩
    have hf' : gd (up f) = gd (up f') := rfl
    set V := win (points U ∩ T) with hV
    have hVU : V ≤ U := interior_subset.trans inter_subset_left
    have hdis : Disjoint (tsupport f'.1) (V : Set ℂ) := by
      refine disjoint_left.2 fun x hx hxV => ?_
      have h1 : x ∈ (U : Set ℂ) \ T := f.2.2.2 hx
      exact h1.2 (interior_subset hxV).2
    have hind := N30_2InteriorNoise.indep_dirichlet_restrict hU.2 hU.1 hVU hz f' hdis
    have hYm : Measurable fun x => (h x - regular U m) (cmTestOn f') := hz.process.measurable _
    have hFm : Measurable fun x => restrictField V (h x - regular U m) :=
      (N2_3R.measurable_restrictField hVU).comp hz.measurable
    have hB' : MeasurableSet[observed fun x => restrictField V (h x - regular U m)] B := by
      have hle : (observed fun x => restrictField V (h x)) ≤
          observed fun x => restrictField V (h x - regular U m) := by
        refine measurable_iff_comap_le.1 ?_
        have e : (fun x => restrictField V (h x)) =
            fun x => restrictField V (h x - regular U m) + restrictField V (regular U m) := by
          funext x
          refine N25_2.fld_ext fun φ => ?_
          show restrictField V (h x) φ = restrictField V (h x - regular U m) φ +
            restrictField V (regular U m) φ
          rw [N2_3R.restrictField_apply hVU, N2_3R.restrictField_apply hVU,
            N2_3R.restrictField_apply hVU]
          show _ = h x _ - regular U m _ + regular U m _
          ring
        rw [e]
        exact (N25_2.measurable_add_fld _).comp (comap_measurable _)
      exact hle _ hB
    have hcong : ∫ x in B, cis (L (gd (up f)) x) ∂P =
        ∫ x in B, cis ((h x - regular U m) (cmTestOn f')) ∂P := by
      rw [hf']
      exact integral_congr_ae (ae_restrict_of_ae ((hLf f').mono fun x hx => by
        show cis _ = cis _
        rw [hx]))
    rw [hcong, setIntegral_cis_of_indep hYm hFm hind hB',
      integral_cis_gauss (hz.process.gaussian.hasGaussianLaw_eval _) (hz.process.centered _)]
    congr 2
    rw [← covariance_self hYm.aemeasurable, hz.process.covariance_eq, zeroGFFTestCov_eq_inner hU.2,
      zbRiesz_cmTestOn hgm.1 hU.2, real_inner_self_eq_norm_sq, hf', ← cmLin_eq_gd, norm_cmLin]
    rfl

end IGBlueprint.Lib.N25_1Fin

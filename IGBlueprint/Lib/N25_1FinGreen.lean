import IGBlueprint.Lib.N25_1FinMove
import IGBlueprint.Lib.N25_1FinCond

/-!
# Node 25.1: conditional means seen from a seed give weights that do not see the far field

If the field moved to a seed is conditionally Gaussian given `G`, with the Green variance of an
open set `A x` which contains the complement of `T`, then the indicators of events of `G`
satisfy `FarW` off `T` (`far_of_moved`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  QuantumZipper QuantumZipper.K3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem cis_eq_one_of_integral {S : Ω → ℝ} (hS : AEMeasurable S P)
    (h : ∫ x, cis (S x) ∂P = 1) : ∀ᵐ x ∂P, cis (S x) = 1 := by
  have hi : Integrable (fun x => cis (S x)) P := integrable_cis hS
  have hr : Integrable (fun x => 1 - (cis (S x)).re) P := (integrable_const _).sub hi.re
  have h0 : ∫ x, (1 - (cis (S x)).re) ∂P = 0 := by
    have h1 : ∫ x, (cis (S x)).re ∂P = 1 := by
      have h2 := integral_re hi
      rw [h] at h2
      exact h2
    refine (integral_sub (integrable_const _) hi.re).trans ?_
    rw [integral_const, probReal_univ, one_smul]
    exact sub_eq_zero.2 h1.symm
  have hle : ∀ x, (cis (S x)).re ≤ 1 := fun x =>
    (Complex.re_le_norm _).trans (norm_cis _).le
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (hle x)) hr).1 h0
  filter_upwards [h3] with x hx
  have hre : (cis (S x)).re = 1 := by
    have : 1 - (cis (S x)).re = 0 := hx
    linarith
  have hsq : (cis (S x)).re ^ 2 + (cis (S x)).im ^ 2 = 1 := by
    have := norm_cis (S x)
    rw [← Complex.sq_norm_sub_sq_re (cis (S x)), this]; ring
  have him : (cis (S x)).im = 0 := by
    rw [hre] at hsq
    have : (cis (S x)).im ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  exact Complex.ext hre him

omit [IsProbabilityMeasure P] in
theorem indicator_mul_int {D : Set Ω} (hD : MeasurableSet D) (F : Ω → ℂ) :
    ∫ x, ((D.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * F x ∂P = ∫ x in D, F x ∂P := by
  rw [← integral_indicator hD]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ D
  · simp only [indicator_of_mem hx, Complex.ofReal_one, one_mul]
  · simp only [indicator_of_notMem hx, Complex.ofReal_zero, zero_mul]

theorem mass_lap {W : Set ℂ} (f : zsSub W) : ∫ w, cmTest (zsTest f.2) w = 0 :=
  integral_cmTest _

/-- **Events of a record with Green conditional variance do not see the far field.** -/
theorem far_of_moved {b : Background} {h : Ω → Fld b.U} {r : ℝ} (I : Iso b P h r)
    (hh : Measurable h) {z : ℂ} {c : ℝ} {M : Ω → Fld (around b.U z)}
    (hM : AEMeasurable M P) {A : Ω → Set ℂ} {D : Set Ω} (hDm : MeasurableSet D)
    (hg : ∀ φ : Test (around b.U z), resonant r φ → ∀ E : Set Ω, E = univ ∨ E = D →
      ∫ x in E, cis (moveField (around b.U z) z c (h x) φ) ∂P =
        ∫ x in E, charGaussian (M x φ) (greenCov (A x) φ φ) ∂P)
    {T : Set ℂ} {hT : IsClosed T}
    (hA : ∀ᵐ x ∂P, ∃ A' : Opens ℂ, (A' : Set ℂ) = A x ∧ ZBAdmissible A' ∧
      ∀ w, w + z ∈ (off b.U T hT : Set ℂ) → w ∈ A x) :
    FarW b P h r T hT (D.indicator fun _ => 1) := by
  intro f χ hχ
  let ψ : Test b.U := cmTestOn (upU f)
  have hψ : mass ψ = 0 := mass_lap (upU f)
  have hψr : resonant r ψ := ⟨0, by rw [hψ]; simp⟩
  let e : ℝ := ‖gd (up f)‖ ^ 2
  let s : ℝ := ∫ w, extC b.U χ w * f.1 w
  have hev : ∀ φ : Test (around b.U z), AEMeasurable (fun x => M x φ) P := fun φ =>
    (measurable_distOn_apply φ).comp_aemeasurable hM
  have hhev : ∀ φ : Test b.U, Measurable fun x => h x φ := fun φ =>
    (measurable_distOn_apply φ).comp hh
  -- the conditional characters on events
  have hchar : ∀ φ : Test b.U, resonant r φ → ∀ E, E = univ ∨ E = D →
      ∫ x in E, cis (h x φ + c * mass φ) ∂P =
        ∫ x in E, charGaussian (M x (mv z φ)) (greenCov (A x : Set ℂ) (mv z φ) (mv z φ)) ∂P := by
    intro φ hφ E hE
    have h1 := hg (mv z φ) (resonant_mv hφ) E hE
    simp only [moveField_mv] at h1
    exact h1
  -- variances
  have hv0 : ∀ᵐ x ∂P, greenCov (A x : Set ℂ) (mv z ψ) (mv z ψ) = e := by
    filter_upwards [hA] with x hx
    obtain ⟨A', hAA, hx⟩ := hx
    rw [← hAA] at hx ⊢
    let f' : zsSub (A' : Set ℂ) := mvz z hx.2 f
    have e1 : (mv z ψ : ℂ → ℝ) = cmTest (zsTest f'.2) := funext fun w =>
      (cmTest_mvz hx.2 f w).symm
    rw [e1, ← norm_rv_sq hx.1, rv_lap hx.1]
    exact norm_gd_mvz hx.2 f
  have hv1 : ∀ᵐ x ∂P, greenCov (A x : Set ℂ) (mv z (χ + ψ)) (mv z (χ + ψ)) =
      greenCov (A x : Set ℂ) (mv z χ) (mv z χ) + 2 * s + e := by
    filter_upwards [hA] with x hx
    obtain ⟨A', hAA, hx⟩ := hx
    rw [← hAA] at hx ⊢
    let f' : zsSub (A' : Set ℂ) := mvz z hx.2 f
    let χ' : TestC := extC (around b.U z) (mv z χ)
    have e1 : (mv z (χ + ψ) : ℂ → ℝ) = (χ' + cmTest (zsTest f'.2) : TestC) := funext fun w => by
      show χ (w + z) + ψ (w + z) = χ' w + cmTest (zsTest f'.2) w
      rw [cmTest_mvz hx.2 f w, coe_extC]; rfl
    have e2 : (mv z χ : ℂ → ℝ) = χ' := (coe_extC _).symm
    rw [e1, e2, greenCov_add_lap hx.1]
    congr 1
    · congr 2
      have e3 : ∀ w, χ' w * f'.1 w = (fun y => extC b.U χ y * f.1 y) (w + z) := fun w => by
        show χ' w * f.1 (w + z) = extC b.U χ (w + z) * f.1 (w + z)
        rw [coe_extC, coe_extC]; rfl
      rw [integral_congr_ae (ae_of_all _ e3)]
      exact integral_add_right_eq_self (μ := (volume : Measure ℂ))
        (fun y => extC b.U χ y * f.1 y) z
    · exact norm_gd_mvz hx.2 f
  have hee : (egau e) ≠ 0 := by
    unfold egau; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  -- the mean does not react
  have hone : ∀ᵐ x ∂P, cis (M x (mv z ψ)) = 1 := by
    refine cis_eq_one_of_integral (hev _) ?_
    have h1 := hchar ψ hψr univ (Or.inl rfl)
    rw [setIntegral_univ, setIntegral_univ] at h1
    have h2 : ∫ x, cis (h x ψ + c * mass ψ) ∂P = egau e := by
      refine Eq.trans ?_ (I.char (gd_mem (W := b.U) (upU f)))
      refine integral_congr_ae ?_
      filter_upwards [I.lap (upU f)] with x hx
      rw [hψ, mul_zero, add_zero]
      exact congrArg cis hx.symm
    have h3 : ∫ x, charGaussian (M x (mv z ψ)) (greenCov (A x : Set ℂ) (mv z ψ) (mv z ψ)) ∂P =
        (∫ x, cis (M x (mv z ψ)) ∂P) * egau e := by
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [hv0] with x hx
      rw [hx]
      unfold charGaussian cis egau
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h2, h3] at h1
    exact mul_right_cancel₀ hee (h1.symm.trans (one_mul _).symm)
  have hr := N22_1Fin.resonant_add hχ hψr
  have hma : mass (χ + ψ) = mass χ := by rw [N22_1Fin.mass_add, hψ, add_zero]
  have k1 := hchar (χ + ψ) hr D (Or.inr rfl)
  have k2 := hchar χ hχ D (Or.inr rfl)
  rw [hma] at k1
  have k3 : ∫ x in D, charGaussian (M x (mv z (χ + ψ)))
      (greenCov (A x : Set ℂ) (mv z (χ + ψ)) (mv z (χ + ψ))) ∂P =
      ((Real.exp (-(e / 2) - s) : ℝ) : ℂ) *
        ∫ x in D, charGaussian (M x (mv z χ)) (greenCov (A x : Set ℂ) (mv z χ) (mv z χ)) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hone, hv1] with x h1 h2
    rw [h2, mv_add, map_add, charGaussian_split, h1, one_mul]
  have hc : cis (c * mass χ) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_cis]; exact one_ne_zero)
  have k4 : ∀ F : Ω → ℝ, ∫ x in D, cis (F x + c * mass χ) ∂P =
      (∫ x in D, cis (F x) ∂P) * cis (c * mass χ) := fun F => by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun x => cis_add _ _)
  rw [k3, ← k2, k4, k4, ← mul_assoc] at k1
  have k5 := mul_right_cancel₀ hc k1
  rw [indicator_mul_int hDm, indicator_mul_int hDm]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) k5
  show cis (h x χ) * cis (h x ψ) = cis (h x (χ + ψ))
  rw [map_add, cis_add]

/-- **Records with Green conditional variance are local.** -/
theorem locS_given {b : Background} {h : Ω → Fld b.U} {r : ℝ} (F : Fd b P h r)
    {Y : Type} {Gν : MeasurableSpace Y} [mY : MeasurableSpace Y] {ν : Measure Y} {Φ : Ω → Y} (hΦ : AEMeasurable Φ P)
    (hν : P.map Φ = ν) {z : ℂ} {c : ℝ} (hG : Gν ≤ mY)
    {M : Y → Fld (around b.U z)} (hM : AEMeasurable M ν) {A : Y → Set ℂ}
    {k : Test (around b.U z) → Y → ℂ} (hk : ∀ φ, resonant r φ → Integrable (k φ) ν)
    (hg : ∀ φ, resonant r φ → ν[k φ | Gν] =ᵐ[ν] fun y => charGaussian (M y φ) (greenCov (A y) φ φ))
    (hkh : ∀ φ, resonant r φ → ∀ᵐ x ∂P, k φ (Φ x) = cis (moveField (around b.U z) z c (h x) φ))
    {T : Set ℂ} (hTc : IsCompact T) (hTi : b.U = ⊤ → (interior T).Nonempty)
    (hadm : ZBAdmissible (off b.U T hTc.isClosed))
    (hA : ∀ᵐ y ∂ν, ∃ A' : Opens ℂ, (A' : Set ℂ) = A y ∧ ZBAdmissible A' ∧
      ∀ w, w + z ∈ (off b.U T hTc.isClosed : Set ℂ) → w ∈ A y)
    {O : Window} (hO : O ≤ b.U) (hTO : T ⊆ points O) :
    LocS (observed h) (sees b h O) (cmp (MeasurableSpace.comap Φ Gν) P) P := by
  subst hν
  refine (locS_iff (F.le O hO) F.meas.comap_le).2 ⟨cmp_le, fun D hD => ?_⟩
  obtain ⟨hDm, _, ⟨D', hD', rfl⟩, hDD⟩ := hD
  have hDD' : D =ᵐ[P] Φ ⁻¹' D' := hDD.mono fun x hx => propext hx
  have hP' : IsProbabilityMeasure (P.map Φ) := (Measure.isProbabilityMeasure_map_iff hΦ).2 inferInstance
  have hcyl : ∀ E' : Set Y, MeasurableSet[Gν] E' → ∀ f : Y → ℂ, AEStronglyMeasurable f (P.map Φ) →
      ∫ x in Φ ⁻¹' E', f (Φ x) ∂P = ∫ y in E', f y ∂P.map Φ := fun E' hE f hf => by
    exact (setIntegral_map (hG _ hE) hf hΦ).symm
  have hint : ∀ φ, resonant r φ → ∀ E' : Set Y, MeasurableSet[Gν] E' →
      ∫ x in Φ ⁻¹' E', cis (moveField (around b.U z) z c (h x) φ) ∂P =
        ∫ x in Φ ⁻¹' E', charGaussian (M (Φ x) φ) (greenCov (A (Φ x)) φ φ) ∂P := by
    intro φ hφ E' hE
    have h1 : AEStronglyMeasurable (fun y => charGaussian (M y φ) (greenCov (A y) φ φ)) (P.map Φ) :=
      (stronglyMeasurable_condExp.mono hG).aestronglyMeasurable.congr (hg φ hφ)
    rw [hcyl E' hE _ h1, ← integral_congr_ae (ae_restrict_of_ae (hkh φ hφ)),
      hcyl E' hE _ (hk φ hφ).aestronglyMeasurable, ← setIntegral_condExp hG (hk φ hφ) hE]
    exact integral_congr_ae (ae_restrict_of_ae (hg φ hφ))
  have hfar : FarW b P h r T hTc.isClosed (D.indicator fun _ => 1) := by
    refine far_of_moved F.iso F.meas (hM.comp_aemeasurable hΦ) (A := A ∘ Φ) (c := c) hDm ?_
      (ae_of_ae_map hΦ hA)
    rintro φ hφ E (rfl | rfl)
    · exact hint φ hφ univ (@MeasurableSet.univ _ Gν)
    · rw [setIntegral_congr_set hDD', setIntegral_congr_set hDD']
      exact hint φ hφ D' hD'
  obtain ⟨ε, hε, hεO⟩ := hTc.exists_thickening_subset_open O.isOpen hTO
  refine local_of_far F hadm hO (fun φ hφ => ?_) (measurable_const.indicator hDm)
    (fun x => ?_) hfar
  · exact F.iso.loc T hTc.isClosed ε (thickening ε T) O hε subset_rfl (Or.inl hTc.isBounded) hadm
      hTi hO (inter_subset_right.trans hεO) φ hφ
  · by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, abs_one]
    · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one

end IGBlueprint.Lib.N25_1Fin

import IGBlueprint.Lib.N40_4FinPsh
import IGBlueprint.Lib.N40_4FinTlt
import IGBlueprint.Lib.N42_1FinIndep

/-!
# Node 40.4: what does not change under the slides is independent of the field

`split_tilt`: a bounded function which does not change under the slides by the multiples of `f` factors against the character of
`-Δ f`. `split_all`: for a Gaussian field this holds for all tests, if it holds for a family which is dense in energy.
`indep_of_split`: so an observation is independent of the field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N22_1Fin (lapT lapT_smul gradEnergy_smul' differentiable_exp_integral exp_of_real)
open IGBlueprint.Lib.N39_3Fin (EH rz Iso iso_rz rz_cm cis_sub_le cont_cis)

theorem norm_cis_one (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem cis_add'' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem dens_smul (f : Sl) (s : ℝ) (h : PlaneField) :
    dens (s • f) h = ENNReal.ofReal (Real.exp (s * h (lapT f) - s ^ 2 * gradEnergy f.1 / 2)) := by
  unfold dens
  rw [lapT_smul, map_smul, smul_eq_mul, gradEnergy_smul']

/-- **Against the character of `-Δ f`.** -/
theorem split_tilt {J : Measure PlaneField} [IsProbabilityMeasure J] {f : Sl}
    (hT : ∀ q : ℚ, J.map (fun h => h + regular ⊤ ((q : ℝ) • f).1) = J.withDensity (dens ((q : ℝ) • f)))
    {N : PlaneField → ℂ} (hN : AEStronglyMeasurable N J) {C : ℝ} (hC : ∀ h, ‖N h‖ ≤ C)
    (hI : ∀ q : ℚ, ∀ᵐ h ∂J, N (h + regular ⊤ ((q : ℝ) • f).1) = N h) :
    ∫ h, N h * cis (h (lapT f)) ∂J = (∫ h, N h ∂J) * Complex.exp (-(gradEnergy f.1 / 2 : ℝ)) := by
  set X : PlaneField → ℝ := fun h => h (lapT f) with hX
  have hXm : Measurable X := measurable_distOn_apply _
  set E := gradEnergy f.1 with hE
  have hadd (q : ℚ) : Measurable fun h : PlaneField => h + regular ⊤ ((q : ℝ) • f).1 := N25_2.measurable_add_fld _
  -- exponential moments
  have h1 (q : ℚ) : Integrable (fun h => Real.exp (q * X h)) J := by
    have h2 : ∫⁻ h, dens ((q : ℝ) • f) h ∂J = 1 := by
      have := congrArg (fun μ : Measure PlaneField => μ univ) (hT q)
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.map_apply (hadd q) MeasurableSet.univ,
        preimage_univ, measure_univ] at this
      exact this.symm
    have h3 : Integrable (fun h => Real.exp (q * X h - q ^ 2 * E / 2)) J := by
      refine ⟨(((hXm.const_mul _).sub_const _).exp).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun h => (Real.exp_pos _).le)]
      simp only [dens_smul] at h2
      rw [h2]; exact ENNReal.one_lt_top
    refine (h3.mul_const (Real.exp (q ^ 2 * E / 2))).congr (Eventually.of_forall fun h => ?_)
    show Real.exp _ * Real.exp _ = _
    rw [← Real.exp_add]; congr 1; ring
  have h2 (a : ℝ) : Integrable (fun h => Real.exp (a * X h)) J := by
    obtain ⟨q₁, hq₁⟩ := exists_rat_lt a
    obtain ⟨q₂, hq₂⟩ := exists_rat_gt a
    refine ((h1 q₁).add (h1 q₂)).mono' ((hXm.const_mul _).exp).aestronglyMeasurable (Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    show _ ≤ Real.exp _ + Real.exp _
    rcases le_total 0 (X h) with h0 | h0
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hq₂.le h0)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hq₁.le h0)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  -- the rational multiples
  have h3 (q : ℚ) : ∫ h, N h * Complex.exp (((q : ℝ) : ℂ) * X h) ∂J = (∫ h, N h ∂J) * Complex.exp ((E / 2 : ℝ) * ((q : ℝ) : ℂ) ^ 2 + 0 * ((q : ℝ) : ℂ)) := by
    have hac : J.map (fun h => h + regular ⊤ ((q : ℝ) • f).1) ≪ J := by rw [hT q]; exact withDensity_absolutelyContinuous _ _
    have h4 : ∫ h, N h ∂J = ∫ h, N h ∂(J.withDensity (dens ((q : ℝ) • f))) := by
      rw [← hT q, integral_map (hadd q).aemeasurable (hN.mono_ac hac)]
      exact (integral_congr_ae (hI q)).symm
    have hm : Measurable fun h => Real.exp (q * X h - q ^ 2 * E / 2) := ((hXm.const_mul _).sub_const _).exp
    have e : J.withDensity (dens ((q : ℝ) • f)) = J.withDensity fun h => ((Real.exp (q * X h - q ^ 2 * E / 2)).toNNReal : ℝ≥0∞) := by
      congr 1; funext h; exact dens_smul f q h
    rw [h4, e, integral_withDensity_eq_integral_smul hm.real_toNNReal, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    show N h * _ = ((Real.exp (q * X h - q ^ 2 * E / 2)).toNNReal • N h) * _
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, Complex.real_smul, mul_comm _ (N h), mul_assoc]
    congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hC' : ∀ᵐ h ∂J, ‖N h‖ ≤ C := Eventually.of_forall hC
  have h4 : ∀ t : ℝ, ∫ h, N h * Complex.exp ((t : ℂ) * X h) ∂J = (∫ h, N h ∂J) * Complex.exp ((E / 2 : ℝ) * (t : ℂ) ^ 2 + 0 * t) := by
    have c1 : Continuous fun t : ℝ => ∫ h, N h * Complex.exp ((t : ℂ) * X h) ∂J :=
      (differentiable_exp_integral hXm.aemeasurable h2 hN hC').continuous.comp Complex.continuous_ofReal
    have c2 : Continuous fun t : ℝ => (∫ h, N h ∂J) * Complex.exp ((E / 2 : ℝ) * (t : ℂ) ^ 2 + 0 * t) := by fun_prop
    exact fun t => congrFun (Rat.denseRange_cast.equalizer c1 c2 (funext h3)) t
  have h5 := exp_of_real hXm.aemeasurable h2 hN hC' h4 Complex.I
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun h => ?_)) (h5.trans ?_)
  · show N h * Complex.exp _ = _
    rw [mul_comm Complex.I]
  · congr 2; rw [Complex.I_sq]; push_cast; ring

/-- The weighted characteristic function is continuous for the square mean. -/
theorem char_cont' {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℂ}
    (hN : AEStronglyMeasurable N P) {C : ℝ} (hC : ∀ x, ‖N x‖ ≤ C) :
    Continuous fun f : Lp ℝ 2 P => ∫ x, N x * cis (f x) ∂P := by
  have hC0 : 0 ≤ C := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure P
    exact (norm_nonneg _).trans (hC x)
  refine LipschitzWith.continuous (K := C.toNNReal) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  have i1 : ∀ f : Lp ℝ 2 P, Integrable (fun x => N x * cis (f x)) P := fun f =>
    Integrable.of_bound (hN.mul (cont_cis.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))) C
      (.of_forall fun x => by rw [norm_mul, norm_cis_one, mul_one]; exact hC x)
  have h0 : MemLp (fun x => f x - g x) 2 P := (Lp.memLp f).sub (Lp.memLp g)
  rw [dist_eq_norm, Real.coe_toNNReal _ hC0, dist_eq_norm, ← integral_sub (i1 f) (i1 g)]
  have h1 : ‖∫ x, (N x * cis (f x) - N x * cis (g x)) ∂P‖ ≤ ∫ x, C * |f x - g x| ∂P :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono ((i1 f).sub (i1 g)).norm ((h0.integrable one_le_two).abs.const_mul C) fun x => by
        show ‖N x * cis (f x) - N x * cis (g x)‖ ≤ _
        rw [← mul_sub, norm_mul]
        exact mul_le_mul (hC x) (cis_sub_le _ _) (norm_nonneg _) hC0)
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((N25_2.integral_abs_le_sqrt h0).trans ?_) hC0
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, le_of_eq ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The function `N` factors against the character of the variable `Y`. -/
def Splits {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℂ) (Y : Ω → ℝ) : Prop :=
  ∫ x, N x * cis (Y x) ∂P = (∫ x, N x ∂P) * ∫ x, cis (Y x) ∂P

theorem Splits.congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℂ} {Y Y' : Ω → ℝ} {c : ℝ} (h : Splits P N Y)
    (he : ∀ᵐ x ∂P, Y' x = Y x + c) : Splits P N Y' := by
  have h1 : ∫ x, N x * cis (Y' x) ∂P = (∫ x, N x * cis (Y x) ∂P) * cis c := by
    rw [← integral_mul_const]
    exact integral_congr_ae (he.mono fun x hx => by show N x * cis (Y' x) = N x * cis (Y x) * cis c; rw [hx, cis_add'', mul_assoc])
  have h2 : ∫ x, cis (Y' x) ∂P = (∫ x, cis (Y x) ∂P) * cis c := by
    rw [← integral_mul_const]
    exact integral_congr_ae (he.mono fun x hx => by show cis (Y' x) = _; rw [hx, cis_add''])
  unfold Splits
  rw [h1, h2, h, mul_assoc]

/-- **For all tests.** -/
theorem split_all {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J] {D : Window} (hD : ZBAdmissible D)
    (hne : (points D).Nonempty) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points D)) {F : Ω → Fld D} (hF : AEMeasurable F J)
    (hl : J.map F = gffLaw D m) {N : Ω → ℂ} (hN : AEStronglyMeasurable N J) {C : ℝ} (hC : ∀ x, ‖N x‖ ≤ C)
    (h : ∀ (g₀ : zsSub (D : Set ℂ)) (ε : ℝ), 0 < ε → ∃ g, ‖gradLin D g₀ - gradLin D g‖ < ε ∧ Splits J N fun x => F x (cmTestOn g))
    (φ : Test D) : Splits J N fun x => F x φ := by
  have hsub : Measurable fun T : Fld D => T + -regular D m := N25_2.measurable_add_fld _
  set Y : Ω → Fld D := fun x => hF.mk F x + -regular D m with hY
  have hYm : Measurable Y := hsub.comp hF.measurable_mk
  have hmp : MeasurePreserving Y J (gffLaw D 0) := by
    refine ⟨hYm, ?_⟩
    have e0 : Y = (fun T : Fld D => T + -regular D m) ∘ hF.mk F := rfl
    rw [e0, ← Measure.map_map hsub hF.measurable_mk, ← Measure.map_congr hF.ae_eq_mk, hl, ← N39_3Fin.law_shift hD hm,
      Measure.map_map hsub (N25_2.measurable_add_fld _)]
    have : (fun T : Fld D => T + -regular D m) ∘ (fun T => T + regular D m) = id := funext fun T => add_neg_cancel_right _ _
    rw [this, Measure.map_id]
  let U : EH D → Lp ℝ 2 J := fun v => Lp.compMeasurePreserving Y hmp (Iso hD hne v)
  have hU : Continuous U := (Lp.isometry_compMeasurePreserving hmp).continuous.comp (Iso hD hne).continuous
  have hUe (ψ : Test D) : ∀ᵐ x ∂J, F x ψ = U (rz ψ) x + regular D m ψ := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (Iso hD hne (rz ψ)) hmp, hmp.quasiMeasurePreserving.ae (iso_rz hD hne ψ),
      hF.ae_eq_mk] with x a1 a2 a3
    show _ = Lp.compMeasurePreserving Y hmp (Iso hD hne (rz ψ)) x + _
    rw [a1, Function.comp_apply, a2, a3]
    show _ = hF.mk F x ψ + -(regular D m ψ) + _
    ring
  have key : ∀ v : EH D, Splits J N (U v) := by
    have hcl : IsClosed {v : EH D | Splits J N (U v)} := by
      refine isClosed_eq ((char_cont' hN hC).comp hU) (continuous_const.mul ?_)
      have := (char_cont' (P := J) (N := fun _ => 1) aestronglyMeasurable_const (C := 1) fun _ => by simp).comp hU
      simpa only [one_mul, Function.comp_def] using this
    have h1 : ∀ g₀ : zsSub (D : Set ℂ), gradLin D g₀ ∈ {v : EH D | Splits J N (U v)} := fun g₀ => by
      rw [← hcl.closure_eq]
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨g, hg, hs⟩ := h g₀ ε hε
      refine ⟨gradLin D g, ?_, by rw [dist_eq_norm]; exact hg⟩
      show Splits J N (U (gradLin D g))
      rw [← rz_cm hD g]
      exact hs.congr (c := -regular D m (cmTestOn g)) ((hUe (cmTestOn g)).mono fun x hx => by rw [hx]; ring)
    exact fun v => (denseRange_gradLin D).induction_on (p := fun v => v ∈ {v : EH D | Splits J N (U v)}) v hcl h1
  exact (key (rz φ)).congr (hUe φ)

/-- **Independence.** -/
theorem indep_of_split {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] {J : Measure Ω} [IsProbabilityMeasure J] {F : Ω → HField}
    (hF : AEMeasurable F J) {G : Ω → β} (hG : AEMeasurable G J)
    (h : ∀ A : Set β, MeasurableSet A → ∀ φ : HTest, Splits J ((G ⁻¹' A).indicator fun _ => (1:ℂ)) fun x => F x φ) : IndepFun G F J := by
  suffices h' : IndepFun (hG.mk G) (hF.mk F) J from h'.congr hG.ae_eq_mk.symm hF.ae_eq_mk.symm
  refine (indepFun_iff_measure_inter_preimage_eq_mul).2 fun A B hA hB => ?_
  set N : Ω → ℝ := (hG.mk G ⁻¹' A).indicator fun _ => 1 with hN
  have hNm : Measurable N := measurable_const.indicator (hG.measurable_mk hA)
  have h1 := N42_1Fin.indep_of_char (κ := J) hNm hF.measurable_mk fun s ψ => by
    have e : ∀ x, cis (s * N x) = 1 + (cis s - 1) * (hG.mk G ⁻¹' A).indicator (fun _ => (1:ℂ)) x := fun x => by
      by_cases hx : x ∈ hG.mk G ⁻¹' A
      · rw [hN, indicator_of_mem hx, indicator_of_mem hx, mul_one, mul_one]; ring
      · rw [hN, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero, add_zero]; simp [cis]
    have hi : ∀ᵐ x ∂J, (hG.mk G ⁻¹' A).indicator (fun _ => (1:ℂ)) x = (G ⁻¹' A).indicator (fun _ => (1:ℂ)) x := by
      filter_upwards [hG.ae_eq_mk] with x hx
      have : x ∈ hG.mk G ⁻¹' A ↔ x ∈ G ⁻¹' A := by show hG.mk G x ∈ A ↔ G x ∈ A; rw [hx]
      by_cases h' : x ∈ G ⁻¹' A
      · rw [indicator_of_mem h', indicator_of_mem (this.2 h')]
      · rw [indicator_of_notMem h', indicator_of_notMem fun h'' => h' (this.1 h'')]
    have hs : Splits J ((hG.mk G ⁻¹' A).indicator fun _ => (1:ℂ)) fun x => hF.mk F x ψ := by
      have h2 := h A hA ψ
      unfold Splits at h2 ⊢
      rw [integral_congr_ae (g := fun x => (G ⁻¹' A).indicator (fun _ => (1:ℂ)) x * cis (F x ψ))
        (by filter_upwards [hi, hF.ae_eq_mk] with x a1 a2; rw [a1, a2]), h2, integral_congr_ae hi]
      congr 1
      exact integral_congr_ae (hF.ae_eq_mk.mono fun x hx => by show cis (F x ψ) = _; rw [hx])
    have m1 : AEStronglyMeasurable ((hG.mk G ⁻¹' A).indicator fun _ => (1:ℂ)) J :=
      (measurable_const.indicator (hG.measurable_mk hA)).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun x => cis (hF.mk F x ψ)) J :=
      (cont_cis.measurable.comp ((measurable_distOn_apply ψ).comp hF.measurable_mk)).aestronglyMeasurable
    have i1 : Integrable ((hG.mk G ⁻¹' A).indicator fun _ => (1:ℂ)) J := (integrable_const 1).indicator (hG.measurable_mk hA)
    have i2 : Integrable (fun x => cis (hF.mk F x ψ)) J := Integrable.of_bound m2 1 (ae_of_all _ fun x => (norm_cis_one _).le)
    have i3 : Integrable (fun x => (hG.mk G ⁻¹' A).indicator (fun _ => (1:ℂ)) x * cis (hF.mk F x ψ)) J :=
      Integrable.of_bound (m1.mul m2) 1 (ae_of_all _ fun x => by
        rw [norm_mul, norm_cis_one, mul_one]
        by_cases hx : x ∈ hG.mk G ⁻¹' A
        · rw [indicator_of_mem hx, norm_one]
        · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one)
    simp only [e, add_mul, one_mul, mul_assoc]
    rw [integral_add i2 (i3.const_mul _), integral_const_mul, hs, integral_add (integrable_const _) (i1.const_mul _), integral_const_mul,
      integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have h2 := (Indep_iff _ _ _).1 h1 (N ⁻¹' {1}) (hF.mk F ⁻¹' B) ⟨{1}, measurableSet_singleton _, rfl⟩ ⟨B, hB, rfl⟩
  have e : N ⁻¹' {1} = hG.mk G ⁻¹' A := by
    ext x
    by_cases hx : x ∈ hG.mk G ⁻¹' A
    · exact ⟨fun _ => hx, fun _ => indicator_of_mem hx _⟩
    · refine ⟨fun h' => absurd ((indicator_of_notMem hx _).symm.trans h') zero_ne_one, fun h' => absurd h' hx⟩
  rwa [e] at h2

end IGBlueprint.Lib.N40_4Fin

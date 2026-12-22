import IGBlueprint.Lib.N9_5FinCpl

/-!
# Node 9.5: the centered change of field

`IGBlueprint.Lib.N9_5Fin.n9_5` has exactly the type of the frozen `IGBlueprint.n9_5`.

Let `S₁` be the strip field with mean `verticalMean a b`, `c` its path, and
`S₂ = S₁ - E_c`, where `E_c` is the frozen `fieldDifference` of `c` (off the trace). By `coupling`,
`S₂` is the strip field with mean `-verticalMean a b` and its reversed path is `c`. The two
Cameron-Martin densities at `S₁` and `S₂` then differ by exactly the frozen `response`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N9_5Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N7_1F (J)

variable {k a b : ℝ}

/-- The re-centered strip field. -/
def cen (E : ℂ → ℝ) (S : Fld Vstrip) : Fld Vstrip := S + regular Vstrip fun z => -E (stripToH z)

theorem meas_toH : Measurable stripToH :=
  (by unfold stripToH; fun_prop : Continuous stripToH).measurable

variable {E : ℂ → ℝ} {B : ℝ}

theorem loc_E (hE : Measurable E) (hB : ∀ z, |E z| ≤ B) :
    LocallyIntegrable fun z => E (stripToH z) :=
  bdd_loc (hE.comp meas_toH) fun _ => hB _

theorem cen_apply (hE : Measurable E) (hB : ∀ z, |E z| ≤ B) (S : Fld Vstrip) (φ : Test Vstrip) :
    cen E S φ = S φ - ∫ z, E (stripToH z) * φ z := by
  show S φ + regular Vstrip (fun z => -E (stripToH z)) φ = _
  have h : LocallyIntegrable fun z => -E (stripToH z) := (loc_E hE hB).neg
  rw [N25_2.regular_apply (h.locallyIntegrableOn _)]
  simp only [neg_mul, integral_neg]; ring

theorem dn_cen (hE : Measurable E) (hB : ∀ z, |E z| ≤ B) (S : Fld Vstrip) :
    dnF k (cen E S) = shf k E (upF k S) := by
  refine N25_2.fld_ext fun Φ => ?_
  have e1 : ∀ T : Fld Vstrip, dnF k T Φ =
      T (SupercriticalConformalCovariance.confPushTest dn_bij Φ) + ∫ z, lift k z * Φ z :=
    fun T => pull_eq dn_bij (cont_lift k) T Φ
  have hl : LocallyIntegrable fun z => -E (J z) :=
    bdd_loc (hE.comp meas_J).neg fun z => by rw [abs_neg]; exact hB _
  have e2 : shf k E (upF k S) Φ = dnF k S Φ + ∫ z, -E (J z) * Φ z := by
    rw [dn_up, ← N25_2.regular_apply (W := hWin) (hl.locallyIntegrableOn _)]; rfl
  rw [e1, e2, e1, cen_apply hE hB,
    SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  have e3 : ∫ z, E (stripToH (-fromH z)) * Φ z = ∫ z, E (J z) * Φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points hWin
    · show E (stripToH (-fromH z)) * Φ z = _
      rw [← fromH_J hz, toH_fromH (N7_1F.J_mem hz)]
    · show E (stripToH (-fromH z)) * Φ z = E (J z) * Φ z
      rw [TestFunction.zero_on_compl _ hz]; simp
  rw [e3]
  simp only [neg_mul, integral_neg]; ring

/-- The trace is null in the strip. -/
theorem strip_null {A : Set ℂ} (h : volume (IGBlueprint.H ∩ A) = 0) :
    volume {z ∈ points Vstrip | stripToH z ∈ A} = 0 := by
  refine measure_mono_null (t := fromH '' (IGBlueprint.H ∩ A)) (fun z hz =>
    ⟨stripToH z, ⟨toH_mem hz.1, hz.2⟩, fromH_toH hz.1⟩) ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((fromH_bij.1.mono inter_subset_left).restrictScalars ℝ) h

theorem green_spec (f : Test Vstrip) :
    ∀ g : Test Vstrip, greenPotential f g = greenCov (points Vstrip) f g :=
  Classical.epsilon_spec (N9_5.exists_green_strip f)

/-- **9.5. Centered change of field.** -/
theorem n9_5 (k a b : ℝ) (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b) (f : Test Vstrip) :
    IsProbabilityMeasure (shiftedUp k a b f) ∧ IsProbabilityMeasure (shiftedDown k a b f) ∧
    shiftedUp k a b f = weight (shiftedDown k a b f) (response k a b f) := by
  refine ⟨N9_5.prob_map_up a b _, N9_5.prob_map_down a b _, ?_⟩
  have hw₁ := N5_2.ready_of_legal (wd_legal hk ha hb)
  have hw₂ := N5_2.ready_of_legal (wd_legal hk hb ha)
  obtain ⟨E, hEm, hEb, hEf, hΨ, hC⟩ := coupling hk ha hb
  have hEc : ∀ c, Measurable (E c) := fun c => hEm.comp (measurable_id.prodMk measurable_const)
  set ρ₁ := gffLaw Vstrip (verticalMean a b) with hρ₁
  set ρ₂ := gffLaw Vstrip (fun z => -verticalMean a b z) with hρ₂
  have : IsProbabilityMeasure ρ₁ := N9_5.prob_up a b
  have : IsProbabilityMeasure ρ₂ := N9_5.prob_down a b
  obtain ⟨hG₁, hg₁⟩ := N15_6.fieldGraph_graphPath hk.1 hw₁.1
  obtain ⟨hG₂, hg₂⟩ := N15_6.fieldGraph_graphPath hk.1 hw₂.1
  set G₁ := graphPath k (wd k a b)
  set G₂ := graphPath k (wd k b a)
  have hce := N17_2Rev.measurable_changeEnds
  -- the chord and the re-centered field
  set P₁ : Fld Vstrip → Curve := fun S => G₁ (upF k S) with hP₁
  have hP₁m : Measurable P₁ := hG₁.comp (meas_up k)
  set P₂ : Fld Vstrip → Curve := fun S => changeEnds (G₂ (dnF k S)) with hP₂
  have hP₂m : Measurable P₂ := hce.comp (hG₂.comp (meas_dn k))
  set S₂ : Fld Vstrip → Fld Vstrip := fun S => cen (E (P₁ S)) S with hS₂
  have hS₂m : Measurable S₂ := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    simp only [hS₂, cen_apply (hEc _) (hEb _)]
    refine (N25_2.measurable_eval _).sub (Measurable.comp (g := fun c : Curve =>
      ∫ z, E c (stripToH z) * φ z) ?_ hP₁m)
    have h4 : Measurable fun x : Curve × ℂ => E x.1 (stripToH x.2) * φ x.2 :=
      (hEm.comp ((meas_toH.comp measurable_snd).prodMk measurable_fst)).mul
        (φ.continuous.measurable.comp measurable_snd)
    exact h4.stronglyMeasurable.integral_prod_right'.measurable
  -- laws
  have hup : ρ₁.map (upF k) = (paired k (wd k a b)).map Prod.snd :=
    (up_law hk.1 a b).trans (N37_3.paired_snd hk.1 hw₁.1).symm
  have hpair : ρ₁.map (fun S => (P₁ S, upF k S)) = paired k (wd k a b) := by
    have hm : Measurable fun h : HField => (G₁ h, h) := hG₁.prodMk measurable_id
    have e1 : ρ₁.map (fun S => (P₁ S, upF k S)) = (ρ₁.map (upF k)).map fun h => (G₁ h, h) :=
      (Measure.map_map hm (meas_up k)).symm
    rw [e1, hup]
    refine (Measure.map_map hm measurable_snd).trans ?_
    refine Eq.trans (Measure.map_congr ?_) Measure.map_id
    filter_upwards [hg₁] with p hp
    exact Prod.ext hp rfl
  have hPm : Measurable fun S => (P₁ S, upF k S) := hP₁m.prodMk (meas_up k)
  have hP₁law : ρ₁.map P₁ = chordal k (wd k a b) := by
    rw [← N4_5ZT.paired_fst hk.1 hw₁.1, ← hpair]
    exact (Measure.map_map measurable_fst hPm).symm
  have hpair₂ : ρ₁.map (fun S => (changeEnds (P₁ S), dnF k (S₂ S))) = paired k (wd k b a) := by
    rw [← hC, ← hpair]
    refine Eq.trans ?_ (Measure.map_map hΨ hPm).symm
    congr 1; funext S
    exact Prod.ext rfl (dn_cen (hEc _) (hEb _) S)
  have hQm : Measurable fun S => (changeEnds (P₁ S), dnF k (S₂ S)) :=
    (hce.comp hP₁m).prodMk ((meas_dn k).comp hS₂m)
  have hS₂law : ρ₁.map S₂ = ρ₂ := by
    obtain ⟨D, hD, hDe⟩ := dn_inj k
    have e0 : ∀ ρ : Measure (Fld Vstrip), (ρ.map (dnF k)).map D = ρ := fun ρ => by
      refine (Measure.map_map hD (meas_dn k)).trans (Eq.trans (Measure.map_congr
        (Eventually.of_forall hDe)) Measure.map_id)
    have e1 : (ρ₁.map S₂).map (dnF k) = ρ₂.map (dnF k) := by
      rw [dn_law hk.1 a b, ← N37_3.paired_snd hk.1 hw₂.1, ← hpair₂]
      exact (Measure.map_map (meas_dn k) hS₂m).trans (Measure.map_map measurable_snd hQm).symm
    rw [← e0 (ρ₁.map S₂), e1, e0]
  have hpath : ∀ᵐ S ∂ρ₁, P₂ (S₂ S) = P₁ S := by
    have h := ae_of_ae_map hQm.aemeasurable (hpair₂ ▸ hg₂)
    filter_upwards [h] with S hS
    show changeEnds (G₂ (dnF k (S₂ S))) = _
    rw [show G₂ (dnF k (S₂ S)) = changeEnds (P₁ S) from hS, N6_5Fin.changeEnds_invol]
  -- densities
  set d₁ : Fld Vstrip → ℝ := fun T =>
    Real.exp ((T - regular Vstrip (verticalMean a b)) f - greenCov (points Vstrip) f f / 2) with hd₁
  set d₂ : Fld Vstrip → ℝ := fun T => Real.exp ((T - regular Vstrip (fun z => -verticalMean a b z)) f -
    greenCov (points Vstrip) f f / 2) with hd₂
  have hv := cont_vert a b
  have hvl : LocallyIntegrableOn (verticalMean a b) (points Vstrip) :=
    hv.locallyIntegrable.locallyIntegrableOn _
  have hvl' : LocallyIntegrableOn (fun z => -verticalMean a b z) (points Vstrip) :=
    hv.neg.locallyIntegrable.locallyIntegrableOn _
  have hd₁e : ∀ T, d₁ T = Real.exp (T f - (∫ z, verticalMean a b z * f z) -
      greenCov (points Vstrip) f f / 2) := fun T => by
    rw [← N25_2.regular_apply hvl]; rfl
  have hd₂e : ∀ T, d₂ T = Real.exp (T f + (∫ z, verticalMean a b z * f z) -
      greenCov (points Vstrip) f f / 2) := fun T => by
    have e : ∫ z, verticalMean a b z * f z = -regular Vstrip (fun z => -verticalMean a b z) f := by
      rw [N25_2.regular_apply hvl']; simp only [neg_mul, integral_neg, neg_neg]
    rw [e, ← sub_eq_add_neg]; rfl
  have hd₁m : Measurable d₁ := by
    simp only [funext hd₁e]
    exact (((N25_2.measurable_eval _).sub_const _).sub_const _).exp
  have hd₂m : Measurable d₂ := by
    simp only [funext hd₂e]
    exact (((N25_2.measurable_eval _).add_const _).sub_const _).exp
  set r : Curve → ℝ := fun c =>
    Real.exp ((∫ z, E c (stripToH z) * f z) - 2 * ∫ z, verticalMean a b z * f z) with hr
  have hrm : Measurable r := by
    have h4 : Measurable fun x : Curve × ℂ => E x.1 (stripToH x.2) * f x.2 :=
      (hEm.comp ((meas_toH.comp measurable_snd).prodMk measurable_fst)).mul
        (f.continuous.measurable.comp measurable_snd)
    exact (h4.stronglyMeasurable.integral_prod_right'.measurable.sub_const _).exp
  have hUp : shiftedUp k a b f = (weight ρ₁ d₁).map P₁ := by
    have e : ρ₁.map (· + greenPotential f) = weight ρ₁ d₁ :=
      N9_5.cm_green_strip (verticalMean a b) hv f (green_spec f)
    rw [← e]
    exact (Measure.map_map hP₁m (N9_5.measurable_add_fld _)).symm
  have hDn : shiftedDown k a b f = (weight ρ₂ d₂).map P₂ := by
    have e : ρ₂.map (· + greenPotential f) = weight ρ₂ d₂ :=
      N9_5.cm_green_strip (fun z => -verticalMean a b z) hv.neg f (green_spec f)
    rw [← e]
    exact (Measure.map_map hP₂m (N9_5.measurable_add_fld _)).symm
  have hmain := N9_5.c3 (Q := ρ₁) (h₁ := id) (h₂ := S₂) measurable_id hS₂m hP₁m hP₂m hd₁m hd₂m hrm
    (fun _ => (Real.exp_pos _).le) (by filter_upwards [hpath] with S hS; exact hS.symm) (by
      filter_upwards [hpath] with S hS
      show d₁ S = r (P₂ (S₂ S)) * d₂ (S₂ S)
      rw [hS, hd₁e, hd₂e, hr, ← Real.exp_add]
      congr 1
      show _ = _ + (cen (E (P₁ S)) S f + _ - _)
      rw [cen_apply (hEc _) (hEb _)]; ring)
  rw [Measure.map_id, hS₂law, ← hUp, ← hDn] at hmain
  rw [hmain]
  -- the frozen response
  have hresp : ∀ᵐ c ∂chordal k (wd k a b), r c = response k a b f c := by
    filter_upwards [hEf, ae_thin hk ha hb] with c h1 h2
    have h3 := strip_null h2.2
    show Real.exp _ = Real.exp (∫ z, (fieldDifference k a b c z - 2 * verticalMean a b z) * f z)
    have i1 : Integrable fun z => E c (stripToH z) * f z :=
      int_test (O := Vstrip) ((loc_E (hEc c) (hEb c)).locallyIntegrableOn _) f.continuous
        f.hasCompactSupport f.tsupport_subset
    have i2 : Integrable fun z => verticalMean a b z * f z :=
      int_test (O := Vstrip) hvl f.continuous f.hasCompactSupport f.tsupport_subset
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul 2)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with z hz
    by_cases hzV : z ∈ points Vstrip
    · rw [h1 z hzV fun h => hz ⟨hzV, h⟩]; ring
    · rw [TestFunction.zero_on_compl _ hzV]; simp
  have hac : shiftedDown k a b f ≪ chordal k (wd k a b) := by
    have e : ρ₂.map P₂ = chordal k (wd k a b) := by
      rw [← hS₂law, ← hP₁law]
      exact (Measure.map_map hP₂m hS₂m).trans (Measure.map_congr hpath)
    rw [hDn, ← e]
    exact (withDensity_absolutelyContinuous _ _).map hP₂m
  refine withDensity_congr_ae ?_
  filter_upwards [hac.ae_le hresp] with c hc
  rw [hc]

end IGBlueprint.Lib.N9_5Fin

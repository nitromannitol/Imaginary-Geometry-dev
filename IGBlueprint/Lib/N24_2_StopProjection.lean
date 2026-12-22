import IGBlueprint.Lib.N24_2_StopFrame

/-! The stopped projection test of a law paired with a disk solution. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem condExp_of_rectangles {Ω β : Type*} {G m0 : MeasurableSpace Ω} [MeasurableSpace β]
    {J : Measure Ω} [IsProbabilityMeasure J] (hGle : G ≤ m0) {R : Ω → β} (hRm : Measurable R)
    {Y : Ω → ℂ} (hYi : Integrable Y J) {S : Set Ω} (hSm : MeasurableSet[G] S) (c : ℂ)
    (hint : ∀ B : Set Ω, MeasurableSet[G] B → ∀ T : Set β, MeasurableSet T →
      (∫ x in (B ∩ S) ∩ R ⁻¹' T, Y x ∂J) = c * (J.real ((B ∩ S) ∩ R ⁻¹' T))) :
    ∀ᵐ x ∂J, x ∈ S → condExp (G ⊔ MeasurableSpace.comap R inferInstance) J Y x = c := by
  have hJle : G ⊔ MeasurableSpace.comap R inferInstance ≤ m0 := sup_le hGle hRm.comap_le
  have hSJ : MeasurableSet[G ⊔ MeasurableSpace.comap R inferInstance] S :=
    (le_sup_left : G ≤ G ⊔ MeasurableSpace.comap R inferInstance) S hSm
  have hS0 : MeasurableSet S := hJle S hSJ
  set F : Ω → ℂ := S.indicator (fun x => Y x - c) with hF
  have hFi : Integrable F J := (hYi.sub (integrable_const c)).indicator hS0
  set sys : Set (Set Ω) :=
    {E | ∃ B T, MeasurableSet[G] B ∧ MeasurableSet T ∧ E = B ∩ R ⁻¹' T} with hsys
  have hbase : ∀ E ∈ sys, ∫ x in E, F x ∂J = 0 := by
    rintro E ⟨B, T, hB, hT, rfl⟩
    have h := hint B hB T hT
    have e : (B ∩ R ⁻¹' T) ∩ S = (B ∩ S) ∩ R ⁻¹' T := inter_right_comm _ _ _
    rw [hF, setIntegral_indicator hS0, e,
      integral_sub hYi.integrableOn (integrable_const c).integrableOn,
      h, setIntegral_const, Complex.real_smul, mul_comm, sub_self]
  have hgen : G ⊔ MeasurableSpace.comap R inferInstance = MeasurableSpace.generateFrom sys := by
    refine le_antisymm (sup_le (fun B hB => ?_) ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom ⟨B, univ, hB, .univ, by simp⟩
    · rintro E ⟨T, hT, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨univ, T, @MeasurableSet.univ Ω G, hT, by simp⟩
    · rintro _ ⟨B, T, hB, hT, rfl⟩
      exact @MeasurableSet.inter Ω (G ⊔ MeasurableSpace.comap R inferInstance) _ _
        ((le_sup_left : G ≤ G ⊔ MeasurableSpace.comap R inferInstance) B hB)
        ((le_sup_right : MeasurableSpace.comap R inferInstance ≤
          G ⊔ MeasurableSpace.comap R inferInstance) _ ⟨T, hT, rfl⟩)
  have hpi : IsPiSystem sys := by
    rintro E ⟨B, T, hB, hT, rfl⟩ E' ⟨B', T', hB', hT', rfl⟩ -
    refine ⟨B ∩ B', T ∩ T', @MeasurableSet.inter Ω G _ _ hB hB', hT.inter hT', ?_⟩
    rw [preimage_inter, inter_inter_inter_comm]
  have htot : ∫ x, F x ∂J = 0 := by
    rw [← setIntegral_univ]
    exact hbase univ ⟨univ, univ, @MeasurableSet.univ Ω G, .univ, by simp⟩
  have hall : ∀ E, MeasurableSet[G ⊔ MeasurableSpace.comap R inferInstance] E →
      ∫ x in E, F x ∂J = 0 := by
    intro E hE
    refine MeasurableSpace.induction_on_inter
      (m := G ⊔ MeasurableSpace.comap R inferInstance)
      (C := fun E _ => ∫ x in E, F x ∂J = 0) hgen hpi (by simp)
      (fun t ht => hbase t ht) (fun t ht h => ?_) (fun f hd hm h => ?_) E hE
    · rw [setIntegral_compl (hJle t ht) hFi, htot, h, sub_zero]
    · rw [integral_iUnion (fun i => hJle _ (hm i)) hd hFi.integrableOn]
      simp only [h, tsum_zero]
  have hzero : (fun _ => (0 : ℂ)) =ᵐ[J] condExp (G ⊔ MeasurableSpace.comap R inferInstance) J F :=
    ae_eq_condExp_of_forall_setIntegral_eq hJle hFi
      (fun s _ _ => integrableOn_const (by finiteness))
      (fun s hs _ => by rw [integral_zero, hall s hs]) aestronglyMeasurable_const
  have h1 : condExp (G ⊔ MeasurableSpace.comap R inferInstance) J F
      =ᵐ[J] S.indicator (condExp (G ⊔ MeasurableSpace.comap R inferInstance) J (fun x => Y x - c)) :=
    condExp_indicator (hYi.sub (integrable_const c)) hSJ
  have h2 : condExp (G ⊔ MeasurableSpace.comap R inferInstance) J (fun x => Y x - c)
      =ᵐ[J] fun x => condExp (G ⊔ MeasurableSpace.comap R inferInstance) J Y x - c := by
    refine (condExp_sub hYi (integrable_const c) _).trans ?_
    rw [condExp_const hJle c]
    exact .of_forall fun _ => rfl
  filter_upwards [hzero, h1, h2] with x h0 h1 h2 hx
  rw [h1, indicator_of_mem hx, h2] at h0
  exact sub_eq_zero.1 h0.symm

theorem stop_projection {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J K : Measure DiskPair} (hj : IsProbabilityMeasure J) (hk : DiskSurvival q b C a K)
    (hl : J.map Prod.fst = K.map Prod.fst)
    [IsProbabilityMeasure (J.map pack)] [IsProbabilityMeasure (K.map pack)]
    (hp : ∀ u : ℚ, pairedAt (J.map pack) (K.map pack) (Real.toNNReal u))
    {τ : Radial → ℝ≥0} (hτ : RecordStop (J.map Prod.fst) Radial.past τ) :
    ProjectionTest J (readSigma J (atRecord a τ)) Prod.snd (a.harmonic q C)
      (fun x => x.1.dom (τ x.1)) := by
  haveI := hj
  intro n v hv u
  obtain ⟨S, hSm, hS, hint⟩ := stop_frame hq ha hj hk hl hp hτ v hv u
  have hfr : ∀ h : DiskField, (∑ i, u i * coefficients v (a.harmonic q C) h i) = osc v u h := by
    intro h
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold coefficients
    rw [sub_apply, disk_regular_dirTest_zero a q C (v i), sub_zero]
  have hY : (fun x : DiskPair => cis (∑ i, u i * coefficients v (a.harmonic q C) x.2 i))
      = fun x => cis (osc v u x.2) := funext fun x => by rw [hfr]
  have hcis : Measurable cis :=
    Complex.continuous_exp.measurable.comp (Complex.measurable_ofReal.mul_const Complex.I)
  have hYm : Measurable fun x : DiskPair => cis (osc v u x.2) :=
    hcis.comp ((measurable_osc v u).comp measurable_snd)
  have hYi : Integrable (fun x : DiskPair => cis (osc v u x.2)) J := by
    refine Integrable.of_bound hYm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    change ‖cis (osc v u x.2)‖ ≤ 1
    rw [cis, Complex.norm_exp_ofReal_mul_I]
  have hRm : Measurable (remainder v (a.harmonic q C) ∘ (Prod.snd : DiskPair → DiskField)) := by
    have h : Measurable (remainder v (a.harmonic q C)) := by
      cases n with
      | zero =>
        have h : remainder v (a.harmonic q C) = id := by
          funext h
          unfold remainder
          simp
        rw [h]
        exact measurable_id
      | succ m => exact (frame_read v u (v 0) a q C).2.1
    exact h.comp measurable_snd
  have key := condExp_of_rectangles (J := J) (G := readSigma J (atRecord a τ))
    (MeasurableSpace.generateFrom_le fun _ h => h.1) hRm hYi hSm
    (charGaussian 0 (∑ i, (u i)^2)) hint
  rw [← hY] at key
  show ∀ᵐ x ∂J, (∀ i, tsupport (⇑(v i)) ⊆ x.1.dom (τ x.1)) →
    condExp (readSigma J (atRecord a τ) ⊔ MeasurableSpace.comap
        (remainder v (a.harmonic q C) ∘ (Prod.snd : DiskPair → DiskField)) inferInstance) J
      (fun x => cis (∑ i, u i * coefficients v (a.harmonic q C) x.2 i)) x
      = charGaussian 0 (∑ i, (u i)^2)
  filter_upwards [key, hS] with x h1 h2 hsub
  exact h1 (h2.2 hsub)

end IGBlueprint.Lib.N24_2

import IGBlueprint.Lib.N30_4FinOwLA
import IGBlueprint.Lib.N25_3FinAdm
import IGBlueprint.Lib.N74_1Cross

/-!
# Node 30.4: an observation whose Green form only changes inside a closed set is local

`exists_closed`: a cut-off with compactly supported gradient gives a closed set which is bounded or has a bounded
complement, with a uniform neighbourhood where the cut-off is one. `far_event`, `event_local`: the events of the
observation do not see the far field, so their conditional probabilities are read near the set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N30_4FinOwL

open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm N25_1Fin

/-- The set where a cut-off is one can be made bounded or cobounded, with a uniform margin. -/
theorem exists_closed {T V : Set ℂ} {χ : ℂ → ℝ} (hT : IsClosed T) (hχ : smooth χ)
    (hχc : HasCompactSupport (fderiv ℝ χ)) (hV : IsOpen V) (hTV : T ⊆ V) (h1 : ∀ z ∈ V, χ z = 1) :
    ∃ (T' : Set ℂ) (ε : ℝ), IsClosed T' ∧ T ⊆ T' ∧ 0 < ε ∧ Metric.thickening ε T' ⊆ tsupport χ ∧
      (Bornology.IsBounded T' ∨ Bornology.IsBounded T'ᶜ) := by
  have hone : ∀ z, χ z = 1 → z ∈ tsupport χ := fun z hz => subset_tsupport χ (by
    rw [Function.mem_support, hz]; exact one_ne_zero)
  by_cases hb : Bornology.IsBounded T
  · obtain ⟨ε, hε, h⟩ := (Metric.isCompact_of_isClosed_isBounded hT hb).exists_thickening_subset_open hV hTV
    exact ⟨T, ε, hT, subset_rfl, hε, fun z hz => hone z (h1 z (h hz)), Or.inl hb⟩
  obtain ⟨R, hR0, hR⟩ := hχc.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  -- the cut-off is one far away
  have hfar : ∀ z ∈ (Metric.closedBall (0 : ℂ) R)ᶜ, χ z = 1 := by
    obtain ⟨z₀, hz₀, hzR⟩ : ∃ z₀ ∈ T, z₀ ∉ Metric.closedBall (0 : ℂ) R := by
      by_contra h
      push Not at h
      exact hb (Metric.isBounded_closedBall.subset h)
    intro z hz
    rw [← h1 z₀ (hTV hz₀)]
    exact Metric.isClosed_closedBall.isOpen_compl.is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (N74_1Cross.isPreconnected_compl_closedBall _ hR0.le) (hχ.differentiable (by simp)).differentiableOn
      (fun w hw => image_eq_zero_of_notMem_tsupport fun h => hw (hR h)) hz hzR
  have hK : IsCompact (T ∩ Metric.closedBall 0 (R + 1)) := (isCompact_closedBall 0 (R + 1)).inter_left hT
  obtain ⟨ε, hε, h⟩ := hK.exists_thickening_subset_open hV (inter_subset_left.trans hTV)
  refine ⟨T ∪ (Metric.ball 0 (R + 1))ᶜ, min ε 1, hT.union Metric.isOpen_ball.isClosed_compl, subset_union_left,
    lt_min hε one_pos, fun z hz => hone z ?_, Or.inr ((Metric.isBounded_ball (x := (0 : ℂ)) (r := R + 1)).subset ?_)⟩
  · obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.1 hz
    by_cases hyR : y ∈ Metric.ball (0 : ℂ) (R + 1)
    · have hyT : y ∈ T := hy.resolve_right fun h => h hyR
      exact h1 z (h (Metric.mem_thickening_iff.2
        ⟨y, ⟨hyT, Metric.ball_subset_closedBall hyR⟩, hzy.trans_le (min_le_left _ _)⟩))
    · refine hfar z fun hzR => hyR ?_
      rw [Metric.mem_ball]
      have a1 := hzy.trans_le (min_le_right ε 1)
      have a2 := Metric.mem_closedBall.1 hzR
      have a3 := dist_triangle_left y 0 z
      linarith
  · intro z hz
    by_contra h
    exact hz (Or.inr h)

theorem restrict_restrict {U B W : Window} (hWB : W ≤ B) (hB : B ≤ U) (g : Fld U) :
    restrictField W (restrictField B g) = restrictField W g := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply hWB, N2_3R.restrictField_apply hB, N2_3R.restrictField_apply (hWB.trans hB),
    N2_3.coe_asTest φ (φ.tsupport_subset.trans hWB)]

variable {U W : Window} {M₀ : Fld U} {E : Type} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
  {κ : Kernel E (Fld U)} [IsMarkovKernel κ] {M : E → Fld U} {A : E → Window} {T : Set ℂ} {S : Set E}

/-- **The events of the observation do not see the far field.** -/
theorem far_event (hWU : W ≤ U) (hT : IsClosed T) {m : ℂ → ℝ}
    (hA : ∀ᵐ f ∂ν, f ∈ S → A f ≤ W ∧ ZBAdmissible (A f) ∧ points W \ T ⊆ points (A f) ∧
      HarmonicDist (M f) (points (A f)) ∧
      ∀ φ : Test U, ∫ h, cis (h φ) ∂κ f = charGaussian (M f φ) (greenCov (points (A f)) φ φ))
    {D : Set E} (hD : MeasurableSet D) (hDS : D ⊆ S) :
    FarW (Background.proper W m) (ν ⊗ₘ κ) (fun x => restrictField W x.2) 0 T hT
      ((Prod.fst ⁻¹' D : Set (E × Fld U)).indicator fun _ => 1) := by
  intro f χ _
  change zsSub (off W T hT : Set ℂ) at f
  change Test W at χ
  let χ' : Test U := asTest U χ
  have hχ' : (χ' : ℂ → ℝ) = χ := N2_3.coe_asTest χ (χ.tsupport_subset.trans hWU)
  let ψ : Test U := cmTestOn (wide hWU (upU f))
  have e1 : ∀ x : E × Fld U, cis (restrictField W x.2 χ) * cis (restrictField W x.2 (cmTestOn (upU f))) =
      cis (x.2 (χ' + ψ)) := fun x => by
    rw [restrict_wide hWU, N2_3R.restrictField_apply hWU, ← cis_add, map_add]
  have e2 : ∀ x : E × Fld U, cis (restrictField W x.2 χ) = cis (x.2 χ') := fun x => by
    rw [N2_3R.restrictField_apply hWU]
  have e3 : ∫ z, extC W χ z * f.1 z = ∫ z, χ' z * f.1 z := by rw [hχ', coe_extC]
  have hDm : MeasurableSet (Prod.fst ⁻¹' D : Set (E × Fld U)) := measurable_fst hD
  have hint : ∀ φ : Test U, ∫ x in Prod.fst ⁻¹' D, cis (x.2 φ) ∂(ν ⊗ₘ κ) = ∫ a in D, ∫ h, cis (h φ) ∂κ a ∂ν :=
    fun φ => by
      have h1 : (Prod.fst ⁻¹' D : Set (E × Fld U)) = D ×ˢ univ := by ext x; simp
      have hi : Integrable (fun x : E × Fld U => cis (x.2 φ)) (ν ⊗ₘ κ) :=
        integrable_cis ((measurable_distOn_apply φ).comp measurable_snd).aemeasurable
      rw [h1, Measure.setIntegral_compProd hD MeasurableSet.univ hi.integrableOn]
      simp
  show ∫ x : E × Fld U, _ * (cis (restrictField W x.2 χ) * cis (restrictField W x.2 (cmTestOn (upU f)))) ∂_ =
    ((Real.exp (-(‖gd (up f)‖ ^ 2 / 2) - ∫ z, extC W χ z * f.1 z) : ℝ) : ℂ) *
      ∫ x : E × Fld U, _ * cis (restrictField W x.2 χ) ∂_
  simp_rw [e1, e2]
  rw [indicator_mul_int hDm, indicator_mul_int hDm, hint, hint, e3, ← integral_const_mul]
  refine setIntegral_congr_ae hD ?_
  filter_upwards [hA] with a ha haD
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha (hDS haD)
  exact char_split (h1.trans hWU) h2 h4 h5 ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans h3⟩ χ'

/-- **The events of the observation are read near the set.** -/
theorem event_local (hWU : W ≤ U) (hW : ZBAdmissible W) (hM : HarmonicDist M₀ (points W))
    (hc : ∀ φ : Test U, ∫ h, cis (h φ) ∂(ν.bind κ) = charGaussian (M₀ φ) (greenCov (points W) φ φ))
    (hT : IsClosed T) {V : Set ℂ} {χ : ℂ → ℝ} (hχ : smooth χ) (hχc : HasCompactSupport (fderiv ℝ χ))
    (hV : IsOpen V) (hTV : T ⊆ V) (h1 : ∀ z ∈ V, χ z = 1) {B : Window} (hB : B ≤ U)
    (hBχ : points U ∩ tsupport χ ⊆ points B)
    (hA : ∀ᵐ f ∂ν, f ∈ S → A f ≤ W ∧ ZBAdmissible (A f) ∧ points W \ T ⊆ points (A f) ∧
      HarmonicDist (M f) (points (A f)) ∧
      ∀ φ : Test U, ∫ h, cis (h φ) ∂κ f = charGaussian (M f φ) (greenCov (points (A f)) φ φ))
    {D : Set E} (hD : MeasurableSet D) (hDS : D ⊆ S) :
    AEStronglyMeasurable[observed fun x : E × Fld U => restrictField B x.2]
      (cp (observed (Prod.snd : E × Fld U → Fld U)) (ν ⊗ₘ κ) (Prod.fst ⁻¹' D)) (ν ⊗ₘ κ) := by
  have hDm : MeasurableSet (Prod.fst ⁻¹' D : Set (E × Fld U)) := measurable_fst hD
  have hh : Measurable (Prod.snd : E × Fld U → Fld U) := measurable_snd
  have hc' : ∀ φ : Test U, ∫ x : E × Fld U, cis (x.2 φ) ∂(ν ⊗ₘ κ) =
      charGaussian (M₀ φ) (greenCov (points W) φ φ) := fun φ => by
    have e : ν.bind κ = (ν ⊗ₘ κ).map Prod.snd := (Measure.snd_compProd ν κ).symm
    have hm : Measurable fun g : Fld U => cis (g φ) := measurable_cis.comp (measurable_distOn_apply φ)
    rw [← hc, e, integral_map hh.aemeasurable hm.aestronglyMeasurable]
  -- the field near the set reads every restriction to a smaller window
  have hsm : ∀ O : Window, O ≤ B → (observed fun x : E × Fld U => restrictField O x.2) ≤
      observed fun x : E × Fld U => restrictField B x.2 := fun O hO => by
    refine measurable_iff_comap_le.1 ?_
    have e : (fun x : E × Fld U => restrictField O x.2) = fun x => restrictField O (restrictField B x.2) :=
      funext fun x => (restrict_restrict hO hB x.2).symm
    rw [e]
    exact (N2_3R.measurable_restrictField hO).comp (comap_measurable _)
  refine AEStronglyMeasurable.congr ?_ (cond_eq hWU hW hM hh hc' hDm).symm
  by_cases hWB : W ≤ B
  · exact (stronglyMeasurable_condExp.mono (hsm W hWB)).aestronglyMeasurable
  have hne : (points W).Nonempty := by
    obtain ⟨z, hz, -⟩ := not_subset.1 hWB
    exact ⟨z, hz⟩
  obtain ⟨m, hm, hr⟩ := hM
  obtain ⟨T', ε, hT', hTT, hε, hεχ, hb⟩ := exists_closed hT hχ hχc hV hTV h1
  have hmi : LocallyIntegrableOn m (points W) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn W.isOpen.measurableSet
  have hG : GFF (ν ⊗ₘ κ) (fun x : E × Fld U => restrictField W x.2) m := by
    refine N26_1Fin.gff_of_char hW hmi ((N2_3R.measurable_restrictField hWU).comp hh) fun φ => ?_
    have e : (asTest U φ : ℂ → ℝ) = φ := N2_3.coe_asTest φ (φ.tsupport_subset.trans hWU)
    have h4 := hc' (asTest U φ)
    rw [hr _ (by rw [e]; exact φ.tsupport_subset), e] at h4
    rw [← h4]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show cis (restrictField W x.2 φ) = _
    rw [N2_3R.restrictField_apply hWU]
  let F : Fd (Background.proper W m) (ν ⊗ₘ κ) (fun x : E × Fld U => restrictField W x.2) 0 :=
    fdProper ⟨hne, hW⟩ hm hG
  have hadm : ZBAdmissible (off W T' hT') := InteractingSLE.GFF.zbAdmissible_mono (off_le W hT') hW
  have hOW : W ⊓ B ≤ W := inf_le_left
  have hfin := local_of_far F (hT := hT') hadm (O := W ⊓ B) hOW (fun φ hφ =>
      F.iso.loc T' hT' ε (tsupport χ) (W ⊓ B) hε hεχ hb hadm
        (fun h => absurd (show ZBAdmissible (⊤ : Opens ℂ) from (show W = ⊤ from h) ▸ hW) N25_3Fin.not_adm_top) hOW
        (fun z hz => ⟨hz.1, hBχ ⟨hWU hz.1, hz.2⟩⟩) φ hφ)
    (W := (Prod.fst ⁻¹' D : Set (E × Fld U)).indicator fun _ => 1) (measurable_const.indicator hDm)
    (fun x => by by_cases hx : x ∈ (Prod.fst ⁻¹' D : Set (E × Fld U)) <;> simp [hx])
    (far_event hWU hT' (hA.mono fun f hf hfS => by
      obtain ⟨a1, a2, a3, a4⟩ := hf hfS
      exact ⟨a1, a2, (sdiff_subset_sdiff_right hTT).trans a3, a4⟩) hD hDS)
  refine AEStronglyMeasurable.mono ?_ hfin
  have e : (fun x : E × Fld U => restrictField (W ⊓ B) (restrictField W x.2)) =
      fun x => restrictField (W ⊓ B) x.2 := funext fun x => restrict_restrict hOW hWU x.2
  show (observed fun x : E × Fld U => restrictField (W ⊓ B) (restrictField W x.2)) ≤ _
  rw [e]
  exact hsm _ inf_le_right

end IGBlueprint.Lib.N30_4FinOwL

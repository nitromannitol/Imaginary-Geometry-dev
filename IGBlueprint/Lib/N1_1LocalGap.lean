import IGBlueprint.Lib.N1_1Assemble

/-! From the martingale problem to the realization in the frozen stage law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1
open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

variable {μ : Measure Curve} [IsProbabilityMeasure μ] {E : Set Curve}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve)}
    {M : ℝ≥0 → Curve → ℝ} {x b σ : ℝ}

theorem vanishes_of_local_square (hc : ∀ c, Continuous (M · c)) (hz : ∀ c, M 0 c = 0)
    (hq : IsLocalMartingale (fun t c => M t c ^ 2) 𝓕 μ) :
    ∀ᵐ c ∂μ, ∀ t, M t c = 0 := by
  have hz' (t : ℝ≥0) := local_nonneg_zero hq
    (Eventually.of_forall fun c => by simp [hz])
    (Eventually.of_forall fun _ _ => sq_nonneg _) t
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => hz' (q : ℝ).toNNReal)] with c h t
  have he : (fun r : ℝ => M r.toNNReal c) = fun _ => 0 :=
    Continuous.ext_on Rat.denseRange_cast ((hc c).comp continuous_real_toNNReal) continuous_const
      (by rintro _ ⟨q,rfl⟩; exact sq_eq_zero_iff.mp (h q))
  simpa only [Real.toNNReal_coe] using congrFun he (t : ℝ)

theorem gapData_of_local (hx : 0 ≤ x) (hb : 0 < b)
    (hg : ∀ᵐ c ∂μ, c ∈ E ∧ GoodD c)
    (hw : Adapted 𝓕 (fun t c => WE E c t)) (hv : Adapted 𝓕 (fun t c => VE E x c t))
    (ha : StronglyAdapted 𝓕 M) (hc : ∀ c, Continuous (M · c)) (hz : ∀ c, M 0 c = 0)
    (hm : IsLocalMartingale M 𝓕 μ)
    (hq : IsLocalMartingale (fun t c => M t c ^ 2 - σ^2 * (t : ℝ)) 𝓕 μ)
    (he : ∀ᵐ c ∂μ, ∀ t : ℝ≥0, VE E x c t - WE E c t =
      x + M t c + ∫ s in (0 : ℝ)..t, b / (VE E x c s.toNNReal - WE E c s.toNNReal)) :
    GapData μ E x σ (b - 2) := by
  by_cases hσ : σ = 0
  · subst σ
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,sub_zero] at hq
    have hvn := vanishes_of_local_square hc hz hq
    have hs : ∀ᵐ c ∂μ, ∀ t : ℝ≥0, (VE E x c t - WE E c t)^2 = x^2 + 2*b*(t : ℝ) := by
      filter_upwards [hg,he,hvn] with c h he' h0
      obtain ⟨hvc,_,hle,hi,_,hnull⟩ := mark_fields_stageE h.1 h.2.1 h.2.2.1 h.2.2.2 hx
      refine sq_of_gap (X := fun t => VE E x c t - WE E c t) hb (hvc.sub (continuous_WE _ _))
        (fun t => sub_nonneg.mpr (hle t)) hi (fun t => ?_) ?_
      · simpa only [h0,add_zero] using he' t
      · refine measure_mono_null ?_ hnull
        intro s hs
        exact ⟨hs.1,(sub_eq_zero.mp hs.2).symm⟩
    exact dummy_gap hb hx hg (deterministic_of_sq (E := E) (b := b) hx
      ((hg.and hs).mono fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩)) hs
  refine ⟨Curve,_,μ,inferInstance,𝓕,id,fun t c => -(σ⁻¹) * M t c,
    measurable_id,Measure.map_id,hw,hv,fun t => stronglyMeasurable_const.mul (ha t),
    fun c => continuous_const.mul (hc c),fun c => by simp [hz],
    local_const_mul hm hc _,?_,?_⟩
  · have hq' := local_const_mul hq (fun c => ((hc c).pow 2).sub
      (continuous_const.mul NNReal.continuous_coe)) (σ⁻¹ ^ 2)
    convert hq' using 1
    funext t c
    field_simp
  · filter_upwards [he] with c h t
    simp only [id_eq,sub_add_cancel]
    rw [h t]
    congr 1
    field_simp
    ring

end IGBlueprint.Lib.N1_1

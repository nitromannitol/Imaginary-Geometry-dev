import IGBlueprint.Lib.N29_4MixedCoefficient
import IGBlueprint.Lib.N29_4PlaneRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

theorem mixedCoefficient_high_continuous_at {a : HalfPath} (ha : a.valid) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R+2 < z.im) :
    ContinuousOn (fun t => mixedCoefficient a W t z) (Iic T) := by
  have hz (t : ℝ≥0) (ht : t ∈ Iic T) : z ∈ a.exterior t :=
    high_survives_at ha hR hK hr ht (mem_closedBall_self zero_le_one)
  have hn (t : ℝ≥0) (ht : t ∈ Iic T) : a.g t z-(W t : ℂ) ≠ 0 := by
    have hg := (actual_mapOut ha t).1.2.mapsTo
      (by rw [←exterior_eq_fill ha]; exact hz t ht : z ∈ H \ fillH (a.track t))
    intro he
    have h := congrArg im he
    simp [sub_im] at h
    exact (ne_of_gt (show 0 < (a.g t z).im from hg)) h
  have h := (continuous_im.comp_continuousOn
    (((high_read_continuous_at ha hR hK (show 8*R < z.im by linarith)).1.sub
      (continuous_ofReal.comp_continuousOn hW.continuousOn)).inv₀ hn)).neg
  refine h.congr fun t ht => ?_
  simp [mixedCoefficient,hz t ht]


theorem mixedCoefficient_high_bound_at {a : HalfPath} (ha : a.valid) (W : ℝ≥0 → ℝ) (t : ℝ≥0)
    {R : ℝ} {z : ℂ} (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R+2 < z.im) :
    |mixedCoefficient a W t z| ≤ 2/z.im := by
  have hz := high_survives_at ha hR hK hr (t := t) le_rfl (mem_closedBall_self zero_le_one)
  have hr0 : 0 < z.im := by linarith
  have hg := high_map_im_at ha t hR hK (by linarith : 8*R < z.im)
  have hn : z.im/2 ≤ ‖a.g t z-(W t : ℂ)‖ := by
    have h := (le_abs_self ((a.g t z-(W t : ℂ)).im)).trans (abs_im_le_norm _)
    rw [sub_im,ofReal_im,sub_zero] at h
    linarith
  rw [mixedCoefficient,if_pos hz,abs_neg]
  refine (abs_im_le_norm _).trans ?_
  rw [norm_inv]
  exact (inv_anti₀ (by positivity) hn).trans_eq (by field_simp)


theorem stopped_mixedCoefficient_version_at {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {W : Ω → ℝ≥0 → ℝ} (hW : ∀ᵐ x ∂P, Continuous (W x))
    (hWa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => W x t) =ᵐ[P] v)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (usualAugmentation F P) τ) (hτfin : ∀ x, τ x ≠ ⊤)
    {R : ℝ} {z : ℂ} (hR : 0 < R) (hr : 8*R+2 < z.im)
    (hgeom : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      fillH ((X x).track t) ⊆ closedBall 0 R) :
    ∃ θ : ℝ≥0 → Ω → ℝ, StronglyAdapted (usualAugmentation F P) θ ∧
      (∀ x, Continuous (θ · x)) ∧ (∀ t x, |θ t x| ≤ 2/z.im) ∧
      ∀ᵐ x ∂P, ∀ t, θ t x = mixedCoefficient (X x) (W x) (cutAt τ t x) z := by
  have hr0 : 0 < z.im := by linarith
  let M := fun t x => mixedCoefficient (X x) (W x) t z
  have hm (t : ℝ≥0) : ∃ Z : Ω → ℝ, Measurable[usualAugmentation F P t] Z ∧ M t =ᵐ[P] Z := by
    obtain ⟨v,hv,hve⟩ := hWa t
    have hg := (@measurable_observedMap Ω mΩ F X hA t z).mono (le_usualAugmentation F P t) le_rfl
    refine ⟨fun x => -((observedMap (X x) t z-(v x : ℂ))⁻¹).im,
      (measurable_im.comp ((hg.sub (measurable_ofReal.comp hv)).inv)).neg,?_⟩
    filter_upwards [hX,hve] with x hx hvx
    by_cases hz : z ∈ (X x).exterior t
    · simp [M,mixedCoefficient,hz,observedMap_eq hx t hz,hvx]
    · simp [M,mixedCoefficient,hz,observedMap_zero_of_not_survives hx t hz,←ofReal_neg]
  have hc : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x → ContinuousOn (M · x) (Iic t) := by
    filter_upwards [hX,hW,hgeom] with x hx hw hg t ht
    exact mixedCoefficient_high_continuous_at hx hw hR (hg t ht) hr
  have hstop := stopped_adapted_version hτ hm hc
  have hcont : ∀ᵐ x ∂P, Continuous (fun t => M (cutAt τ t x) x) := by
    filter_upwards [hc] with x hx
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.1 (hτfin x)
    have he : (fun t => M (cutAt τ t x) x) = fun t => M (min t u) x := by
      funext t
      unfold cutAt
      rw [←hu,←WithTop.coe_min]
      rfl
    rw [he]
    exact (hx u hu.le).comp_continuous (continuous_id.min continuous_const) (fun t => mem_Iic.2 (min_le_right _ _))
  obtain ⟨Y,hY,hYc,hYe⟩ := continuous_adapted_version (F := F) hstop hcont
  let θ := fun t x => max (-(2/z.im)) (min (2/z.im) (Y t x))
  refine ⟨θ,(fun t => ((measurable_const (a := -(2/z.im))).max ((measurable_const (a := 2/z.im)).min (hY t).measurable)).stronglyMeasurable),
    fun x => continuous_const.max (continuous_const.min (hYc x)),fun t x => ?_,?_⟩
  · apply abs_le.2
    exact ⟨le_max_left _ _,max_le (neg_le_self (by positivity)) (min_le_left _ _)⟩
  · filter_upwards [hYe,hX,hgeom] with x hx hvalid hg t
    have ht : (cutAt τ t x : WithTop ℝ≥0) ≤ τ x := by rw [coe_cutAt]; exact min_le_right _ _
    have hb := abs_le.1 (mixedCoefficient_high_bound_at hvalid (W x) (cutAt τ t x) hR (hg _ ht) hr)
    dsimp [θ]
    rw [hx t,min_eq_right hb.2,max_eq_right hb.1]


end IGBlueprint.Lib.N29_4

import IGBlueprint.Lib.N29_4StoppedAdapted
import IGBlueprint.Lib.N29_4ObservedMark
import IGBlueprint.Lib.N29_4HighRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- The continuous martingale coefficient in the mean read, expressed
relative to the normalized first sine martingale. -/
def mixedCoefficient (a : HalfPath) (W : ℝ≥0 → ℝ) (t : ℝ≥0) (z : ℂ) : ℝ :=
  if z ∈ a.exterior t then -((a.g t z-(W t : ℂ))⁻¹).im else 0

theorem observedMap_zero_of_not_survives {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {z : ℂ}
    (hz : z ∉ a.exterior t) : observedMap a t z = 0 := by
  have he : decodedPrefix a t '' Icc 0 t = a.track t := by
    unfold HalfPath.track
    rw [decodedPrefix_eq ha]
    apply image_congr
    intro u hu
    rw [min_eq_left hu.2]
  rw [exterior_eq_fill ha] at hz
  unfold observedMap
  dsimp only
  rw [he,if_neg hz]

theorem mixedCoefficient_high_continuous {a : HalfPath} (ha : a.valid) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R+2 < r) :
    ContinuousOn (fun t => mixedCoefficient a W t (r*I)) (Iic T) := by
  have hz (t : ℝ≥0) (ht : t ∈ Iic T) : (r : ℂ)*I ∈ a.exterior t :=
    highBump_survives ha hR hK hr ht (mem_closedBall_self zero_le_one)
  have hn (t : ℝ≥0) (ht : t ∈ Iic T) : a.g t (r*I)-(W t : ℂ) ≠ 0 := by
    have hg := (actual_mapOut ha t).1.2.mapsTo
      (by rw [←exterior_eq_fill ha]; exact hz t ht : (r : ℂ)*I ∈ H \ fillH (a.track t))
    intro he
    have h := congrArg im he
    simp [sub_im] at h
    exact (ne_of_gt (show 0 < (a.g t (r*I)).im from hg)) h
  have h := (continuous_im.comp_continuousOn
    (((high_read_continuous ha hR hK (show 8*R < r by linarith)).1.sub
      (continuous_ofReal.comp_continuousOn hW.continuousOn)).inv₀ hn)).neg
  refine h.congr fun t ht => ?_
  simp [mixedCoefficient,hz t ht]

theorem mixedCoefficient_high_bound {a : HalfPath} (ha : a.valid) (W : ℝ≥0 → ℝ) (t : ℝ≥0)
    {R r : ℝ} (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R+2 < r) :
    |mixedCoefficient a W t (r*I)| ≤ 2/r := by
  have hz := highBump_survives ha hR hK hr (t := t) le_rfl (mem_closedBall_self zero_le_one)
  have hr0 : 0 < r := by linarith
  have hg := (actual_mapOut ha t).norm_sub_le_of_four_mul_le (prefix_hull ha t) (x := 0) hR
    (by simpa using hK) (show (r : ℂ)*I ∈ H by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr0)
    (by simp [abs_of_pos hr0]; linarith)
  have hi := abs_im_le_norm (a.g t (r*I)-(r : ℂ)*I)
  simp only [sub_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,zero_mul,add_zero] at hi
  have hn : r/2 ≤ ‖a.g t (r*I)-(W t : ℂ)‖ := by
    have h := abs_im_le_norm (a.g t (r*I)-(W t : ℂ))
    rw [sub_im,ofReal_im,sub_zero] at h
    linarith [abs_le.1 (hi.trans hg),le_abs_self ((a.g t (r*I)).im)]
  rw [mixedCoefficient,if_pos hz,abs_neg]
  refine (abs_im_le_norm _).trans ?_
  rw [norm_inv]
  exact (inv_anti₀ (by positivity) hn).trans_eq (by field_simp)

theorem usualAugmentation_idem {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : usualAugmentation (usualAugmentation F P) P = usualAugmentation F P := by
  rw [usualAugmentation_eq_rightCont,nullAugmented_usualAugmentation]
  exact Filtration.IsRightContinuous.eq

/-- On a bounded safe stop, the high mixed coefficient is represented
by an everywhere continuous bounded adapted scalar. -/
theorem stopped_mixedCoefficient_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {W : Ω → ℝ≥0 → ℝ} (hW : ∀ᵐ x ∂P, Continuous (W x))
    (hWa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => W x t) =ᵐ[P] v)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (usualAugmentation F P) τ) (hτfin : ∀ x, τ x ≠ ⊤)
    {R r : ℝ} (hR : 0 < R) (hr : 8*R+2 < r)
    (hgeom : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x →
      fillH ((X x).track t) ⊆ closedBall 0 R) :
    ∃ θ : ℝ≥0 → Ω → ℝ, StronglyAdapted (usualAugmentation F P) θ ∧
      (∀ x, Continuous (θ · x)) ∧ (∀ t x, |θ t x| ≤ 2/r) ∧
      ∀ᵐ x ∂P, ∀ t, θ t x = mixedCoefficient (X x) (W x) (cutAt τ t x) (r*I) := by
  have hr0 : 0 < r := by linarith
  let M := fun t x => mixedCoefficient (X x) (W x) t (r*I)
  have hm (t : ℝ≥0) : ∃ Z : Ω → ℝ, Measurable[usualAugmentation F P t] Z ∧ M t =ᵐ[P] Z := by
    obtain ⟨v,hv,hve⟩ := hWa t
    have hg := (@measurable_observedMap Ω mΩ F X hA t (r*I)).mono (le_usualAugmentation F P t) le_rfl
    refine ⟨fun x => -((observedMap (X x) t (r*I)-(v x : ℂ))⁻¹).im,
      (measurable_im.comp ((hg.sub (measurable_ofReal.comp hv)).inv)).neg,?_⟩
    filter_upwards [hX,hve] with x hx hvx
    by_cases hz : (r : ℂ)*I ∈ (X x).exterior t
    · simp [M,mixedCoefficient,hz,observedMap_eq hx t hz,hvx]
    · simp [M,mixedCoefficient,hz,observedMap_zero_of_not_survives hx t hz,←ofReal_neg]
  have hc : ∀ᵐ x ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x → ContinuousOn (M · x) (Iic t) := by
    filter_upwards [hX,hW,hgeom] with x hx hw hg t ht
    exact mixedCoefficient_high_continuous hx hw hR (hg t ht) hr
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
  let θ := fun t x => max (-(2/r)) (min (2/r) (Y t x))
  refine ⟨θ,(fun t => ((measurable_const (a := -(2/r))).max ((measurable_const (a := 2/r)).min (hY t).measurable)).stronglyMeasurable),
    fun x => continuous_const.max (continuous_const.min (hYc x)),fun t x => ?_,?_⟩
  · apply abs_le.2
    exact ⟨le_max_left _ _,max_le (neg_le_self (by positivity)) (min_le_left _ _)⟩
  · filter_upwards [hYe,hX,hgeom] with x hx hvalid hg t
    have ht : (cutAt τ t x : WithTop ℝ≥0) ≤ τ x := by rw [coe_cutAt]; exact min_le_right _ _
    have hb := abs_le.1 (mixedCoefficient_high_bound hvalid (W x) (cutAt τ t x) hR (hg _ ht) hr)
    dsimp [θ]
    rw [hx t,min_eq_right hb.2,max_eq_right hb.1]

end IGBlueprint.Lib.N29_4

import IGBlueprint.Lib.N5_3LiftArc

/-! The sum of inclusion lifts at an end pair identifies the sum of derivative lifts on
all of the normalized gap, independently of the two intermediate domains. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_3LiftComposition

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftBase
open IGBlueprint.Lib.N5_3LiftDivide IGBlueprint.Lib.N5_3LiftTransport

/-- At a distinct closure pair the argument of a composed divided difference has limit the
sum of the two extended inclusion lifts. -/
theorem composite_dd_limit {D U : Set ℂ} (hD : Convex ℝ D) (hDo : IsOpen D)
    (hU : Convex ℝ U) (hUo : IsOpen U)
    {g f : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) (hf : DifferentiableOn ℂ f U)
    (hgc : ContinuousOn g (closure D)) (hfc : ContinuousOn f (closure U))
    (hgi : InjOn g (closure D)) (hfi : InjOn f (closure U))
    (hgu : MapsTo g D U) (hgu' : MapsTo g (closure D) (closure U))
    {bG bF : ℂ × ℂ → ℝ} (hbG : ContinuousOn bG (D ×ˢ D)) (hbF : ContinuousOn bF (U ×ˢ U))
    (hG : ∀ p ∈ D ×ˢ D, ArgOf (bG p) (dd g p.1 p.2))
    (hF : ∀ p ∈ U ×ˢ U, ArgOf (bF p) (dd f p.1 p.2))
    {x y : ℂ} (hx : x ∈ closure D) (hy : y ∈ closure D) (hne : x ≠ y) :
    Tendsto (fun p : ℂ × ℂ => bF (g p.1, g p.2) + bG p) (𝓝[D ×ˢ D] (x,y))
      (𝓝 (extendFrom (U ×ˢ U) bF (g x,g y) + extendFrom (D ×ˢ D) bG (x,y))) := by
  have hpD : (x,y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  have hpU : (g x,g y) ∈ closure (U ×ˢ U) := by rw [closure_prod_eq]; exact ⟨hgu' hx,hgu' hy⟩
  have hgxy : g x ≠ g y := fun h => hne (hgi hx hy h)
  obtain ⟨A, -, hA⟩ := dd_boundary_limit hD hDo hg hgc hbG hG hx hy hne hgxy
  obtain ⟨B, -, hB⟩ := dd_boundary_limit hU hUo hf hfc hbF hF (hgu' hx) (hgu' hy) hgxy
    (fun h => hgxy (hfi (hgu' hx) (hgu' hy) h))
  have h1 : ContinuousWithinAt (fun p : ℂ × ℂ => g p.1) (D ×ˢ D) (x,y) :=
    ((hgc x hx).mono subset_closure).comp continuous_fst.continuousWithinAt fun _ hp => hp.1
  have h2 : ContinuousWithinAt (fun p : ℂ × ℂ => g p.2) (D ×ˢ D) (x,y) :=
    ((hgc y hy).mono subset_closure).comp continuous_snd.continuousWithinAt fun _ hp => hp.2
  have ht : Tendsto (fun p : ℂ × ℂ => (g p.1,g p.2)) (𝓝[D ×ˢ D] (x,y))
      (𝓝[U ×ˢ U] (g x,g y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(h1.prodMk h2).tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact ⟨hgu hp.1,hgu hp.2⟩
  rw [extendFrom_eq hpD hA, extendFrom_eq hpU hB]
  exact (hB.comp ht).add hA

/-- The divided difference is determined by the chart's restriction to an open domain. -/
theorem dd_eq_of_eqOn {D : Set ℂ} (hDo : IsOpen D) {f g : ℂ → ℂ} (he : EqOn f g D) :
    ∀ p ∈ D ×ˢ D, dd f p.1 p.2 = dd g p.1 p.2 := by
  intro p hp
  by_cases h : p.1 = p.2
  · simp only [dd, h, if_true]
    exact (Filter.eventuallyEq_iff_exists_mem.2 ⟨D,hDo.mem_nhds hp.2,he⟩ : f =ᶠ[𝓝 p.2] g).deriv_eq
  · simp only [dd, if_neg h, he hp.1, he hp.2]

/-- Two factorizations of a single conformal chart have identical summed derivative lifts
if the sums of their divided-difference arguments agree at a distinct boundary pair. -/
theorem composed_derivative_lifts_eq {D U₁ U₂ : Set ℂ} (hD : Convex ℝ D) (hDo : IsOpen D)
    (hU₁ : Convex ℝ U₁) (hU₁o : IsOpen U₁) (hU₂ : Convex ℝ U₂) (hU₂o : IsOpen U₂)
    {g₁ g₂ f₁ f₂ : ℂ → ℂ}
    (hg₁ : DifferentiableOn ℂ g₁ D) (hg₂ : DifferentiableOn ℂ g₂ D)
    (hf₁ : DifferentiableOn ℂ f₁ U₁) (hf₂ : DifferentiableOn ℂ f₂ U₂)
    (hgc₁ : ContinuousOn g₁ (closure D)) (hgc₂ : ContinuousOn g₂ (closure D))
    (hfc₁ : ContinuousOn f₁ (closure U₁)) (hfc₂ : ContinuousOn f₂ (closure U₂))
    (hgi₁ : InjOn g₁ (closure D)) (hgi₂ : InjOn g₂ (closure D))
    (hfi₁ : InjOn f₁ (closure U₁)) (hfi₂ : InjOn f₂ (closure U₂))
    (hgu₁ : MapsTo g₁ D U₁) (hgu₂ : MapsTo g₂ D U₂)
    (hgu₁' : MapsTo g₁ (closure D) (closure U₁)) (hgu₂' : MapsTo g₂ (closure D) (closure U₂))
    (he : EqOn (f₁ ∘ g₁) (f₂ ∘ g₂) D)
    {bG₁ bG₂ bF₁ bF₂ : ℂ × ℂ → ℝ}
    (hbG₁ : ContinuousOn bG₁ (D ×ˢ D)) (hbG₂ : ContinuousOn bG₂ (D ×ˢ D))
    (hbF₁ : ContinuousOn bF₁ (U₁ ×ˢ U₁)) (hbF₂ : ContinuousOn bF₂ (U₂ ×ˢ U₂))
    (hG₁ : ∀ p ∈ D ×ˢ D, ArgOf (bG₁ p) (dd g₁ p.1 p.2))
    (hG₂ : ∀ p ∈ D ×ˢ D, ArgOf (bG₂ p) (dd g₂ p.1 p.2))
    (hF₁ : ∀ p ∈ U₁ ×ˢ U₁, ArgOf (bF₁ p) (dd f₁ p.1 p.2))
    (hF₂ : ∀ p ∈ U₂ ×ˢ U₂, ArgOf (bF₂ p) (dd f₂ p.1 p.2))
    {x y : ℂ} (hx : x ∈ closure D) (hy : y ∈ closure D) (hne : x ≠ y)
    (hEnd : extendFrom (U₁ ×ˢ U₁) bF₁ (g₁ x,g₁ y) + extendFrom (D ×ˢ D) bG₁ (x,y) =
      extendFrom (U₂ ×ˢ U₂) bF₂ (g₂ x,g₂ y) + extendFrom (D ×ˢ D) bG₂ (x,y)) :
    ∀ z ∈ D, bF₁ (g₁ z,g₁ z) + bG₁ (z,z) = bF₂ (g₂ z,g₂ z) + bG₂ (z,z) := by
  let B₁ := fun p : ℂ × ℂ => bF₁ (g₁ p.1,g₁ p.2) + bG₁ p
  let B₂ := fun p : ℂ × ℂ => bF₂ (g₂ p.1,g₂ p.2) + bG₂ p
  have hcont {g : ℂ → ℂ} (hg : ContinuousOn g D) {U : Set ℂ} (hgu : MapsTo g D U)
      {bF bG : ℂ × ℂ → ℝ} (hF : ContinuousOn bF (U ×ˢ U)) (hG : ContinuousOn bG (D ×ˢ D)) :
      ContinuousOn (fun p : ℂ × ℂ => bF (g p.1,g p.2) + bG p) (D ×ˢ D) :=
    (hF.comp ((hg.comp continuous_fst.continuousOn fun _ hp => hp.1).prodMk
      (hg.comp continuous_snd.continuousOn fun _ hp => hp.2)) fun _ hp => ⟨hgu hp.1,hgu hp.2⟩).add hG
  have hc₁ : ContinuousOn B₁ (D ×ˢ D) := hcont hg₁.continuousOn hgu₁ hbF₁ hbG₁
  have hc₂ : ContinuousOn B₂ (D ×ˢ D) := hcont hg₂.continuousOn hgu₂ hbF₂ hbG₂
  have hB₁ := composite_dd_arg hDo hU₁o hg₁ hf₁ hgu₁ (hgi₁.mono subset_closure) hG₁ hF₁
  have hB₂ := composite_dd_arg hDo hU₂o hg₂ hf₂ hgu₂ (hgi₂.mono subset_closure) hG₂ hF₂
  have hL₁ := composite_dd_limit hD hDo hU₁ hU₁o hg₁ hf₁ hgc₁ hfc₁ hgi₁ hfi₁ hgu₁ hgu₁'
    hbG₁ hbF₁ hG₁ hF₁ hx hy hne
  have hL₂ := composite_dd_limit hD hDo hU₂ hU₂o hg₂ hf₂ hgc₂ hfc₂ hgi₂ hfi₂ hgu₂ hgu₂'
    hbG₂ hbF₂ hG₂ hF₂ hx hy hne
  rw [← hEnd] at hL₂
  exact diagonal_eq_of_dd_boundary_eq hD hc₁ hc₂ hB₁
    (fun p hp => by rw [dd_eq_of_eqOn hDo he p hp]; exact hB₂ p hp) hx hy hL₁ hL₂

/-- A change of source and target coordinates transports the divided-difference lift by
adding the target coordinate argument and subtracting the source coordinate argument.
The commuting diagram may be specified only on the open source domain. -/
theorem coordinate_dd_arg {D : Set ℂ} (hD : IsOpen D) {f c c' F : ℂ → ℂ}
    {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (hf : DifferentiableAt ℂ f w) (hc : DifferentiableAt ℂ c w)
    (hc' : DifferentiableAt ℂ c' (f w)) (hF : DifferentiableAt ℂ F (c w))
    (hfi : InjOn f D) (hci : InjOn c D) (he : EqOn (F ∘ c) (c' ∘ f) D)
    {a b d : ℝ} (ha : ArgOf a (dd c z w)) (hb : ArgOf b (dd f z w))
    (hd : ArgOf d (dd c' (f z) (f w))) :
    ArgOf (d+b-a) (dd F (c z) (c w)) := by
  have h := dd_eq_of_eqOn hD he (z,w) ⟨hz,hw⟩
  rw [dd_comp hc hF (fun h e => h (hci hz hw e)),
    dd_comp hf hc' (fun h e => h (hfi hz hw e))] at h
  have hquot := argOf_quotient (N4_5X.argOf_mul hd hb) ha
  rw [← h, mul_div_cancel_right₀ _ ha.1] at hquot
  exact hquot

end IGBlueprint.Lib.N5_3LiftComposition

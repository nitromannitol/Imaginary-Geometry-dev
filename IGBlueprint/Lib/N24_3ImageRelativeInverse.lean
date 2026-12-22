import IGBlueprint.Lib.N24_3MappedRadialInverse
import IGBlueprint.Lib.N24_3RadialZero

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The exact actual relative inverse, with both boundary charts
included, is conjugate to the source radial inverse. The equality
is obtained by the genuine mapped ODE on all physical survivors. -/
theorem image_relative_inverse {e y : PlaneRay} {E E' : ℝ}
    (he : e.geometricTo E) (hη : ContinuousOn y.η (Iic E'))
    (hη₀ : Tendsto y.η atBot (𝓝 0))
    (hrec : ∀ u≤E',reciprocalDisk (y.trace u) u (y.inv u))
    (hUy : Continuous y.U) (σ : ℝ≃oℝ) (hσE : σ E=E')
    (H : Sph≃ₜSph) (hdom : ∀ u≤E,H '' e.domain u=y.domain (σ u))
    {A B : ℝ→ℂ→ℂ}
    (hAD : ∀ u≤E,BijOn (A u) D D) (hBD : ∀ u≤E,BijOn (B u) D D)
    (hAc : ∀ u≤E,ContinuousOn (A u) (closure D))
    (hBc : ∀ u≤E,ContinuousOn (B u) (closure D))
    (hAB : ∀ u≤E,InvOn (A u) (B u) (closure D) (closure D))
    (hEq : ∀ u≤E,∀ z∈D,y.inv (σ u) (pt (A u z))=H (e.inv u (pt z)))
    (hTip : ∀ u≤E,A u (cis ((e.inward u).W 0))=cis (-y.U (σ u)))
    {s t : ℝ} (hst : s< t) (ht : t≤E) :
    let S := (t-s).toNNReal
    let T := (σ t-σ s).toNNReal
    let f := fun z=>A s (radialInv (e.inward s).W S (B t z))
    radialDomain (y.inward (σ s)).W T=A s '' radialDomain (e.inward s).W S ∧
      EqOn (radialInv (y.inward (σ s)).W T) f (closure D) ∧
      deriv (radialMap (y.inward (σ s)).W T) 0=(Real.exp T:ℂ) ∧
      DifferentiableOn ℂ f D ∧ ContinuousOn f (closure D) ∧
      (∀ z∈closure D,y.inv (σ s) (pt (f z))=y.inv (σ t) (pt z)) := by
  intro S T f
  have hs := hst.le.trans ht
  have hs' : σ s≤E' := hσE ▸ σ.monotone hs
  have ht' : σ t≤E' := hσE ▸ σ.monotone ht
  have hst' := σ.strictMono hst
  have hS : (S:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hT : (T:ℝ)=σ t-σ s := Real.coe_toNNReal _ (sub_nonneg.2 hst'.le)
  have hstep := (he.2.2.2 s hs).2.2.2 S (by rw [hS];linarith)
  have hgen := hstep.1
  have hfS (z : ℂ) (hz : z∈D) : radialInv (e.inward s).W S z∈D :=
    N20_2.mem_D_of_mem (N20_2.radialInv_mem hgen hz)
  have hfD : MapsTo f D D := fun z hz=>(hAD s hs).mapsTo (hfS _ ((hBD t ht).mapsTo hz))
  have hfread (z : ℂ) (hz : z∈D) : y.inv (σ s) (pt (f z))=y.inv (σ t) (pt z) := by
    have h := hstep.2.2 (B t z) (subset_closure ((hBD t ht).mapsTo hz))
    rw [hS,show s+(t-s)=t by ring] at h
    change y.inv (σ s) (pt (A s (radialInv (e.inward s).W S (B t z))))=y.inv (σ t) (pt z)
    rw [hEq s hs _ (hfS _ ((hBD t ht).mapsTo hz))]
    change H (e.inv s (pt ((e.inward s).inv S (B t z))))=_
    rw [←h,
      ←hEq t ht (B t z) ((hBD t ht).mapsTo hz),(hAB t ht).1 (subset_closure hz)]
  have hsub : unboundedComp (y.trace (σ t))⊆unboundedComp (y.trace (σ s)) :=
    unboundedComp_anti (trace_mono y hst'.le)
  obtain ⟨F,hFd,hFi,hFD,hF0,hFder,hFread⟩ := actual_normalized_increment
    (mem_insert _ _) (mem_insert _ _) (hrec _ hs') (hrec _ ht') (by
      change recipChart (y.inv (σ t)) '' D⊆recipChart (y.inv (σ s)) '' D
      rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,image_recipChart (hrec _ ht') (mem_insert _ _),
        image_recipChart (hrec _ hs') (mem_insert _ _)]
      exact preimage_mono hsub)
  have hfEq : EqOn f F D := by
    intro z hz
    apply OnePoint.coe_injective
    exact (hrec _ hs').1.1.2.2.1.injOn (mem_image_of_mem pt (hfD hz))
      (mem_image_of_mem pt (hFD hz)) ((hfread z hz).trans (hFread z hz).symm)
  have hfDiff : DifferentiableOn ℂ f D := hFd.congr hfEq
  have hfInj : InjOn f D := hFi.congr hfEq.symm
  have hf0 : f 0=0 := (hfEq (mem_ball_self one_pos)).trans hF0
  have hfder : deriv f 0=Complex.exp (-((σ t-σ s:ℝ):ℂ)) := (hfEq.deriv isOpen_ball (mem_ball_self one_pos)).trans hFder
  have hfcont : ContinuousOn f (closure D) :=
    (hAc s hs).comp (hgen.1.comp (hBc t ht) (mapsTo_closedDisk (hBc t ht) (hBD t ht).mapsTo))
      ((mapsTo_closedDisk hgen.1 hfS).comp (mapsTo_closedDisk (hBc t ht) (hBD t ht).mapsTo))
  have hWc : Continuous (y.inward (σ s)).W := by
    change Continuous (fun u : ℝ≥0=> -fracTurn (y.U (σ s))-(y.U (σ s+(u:ℝ))-y.U (σ s)))
    exact continuous_const.sub ((hUy.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hODE := fun (z : Sph) (hz : z∈y.domain (σ t))=>image_radial_ode_of_survival he hη hη₀ hrec hUy σ hσE H hdom
    (fun u hu=>(hAD u hu).mapsTo) hEq
    (fun u hu=>(hAc u hu _ (N20_2.mem_closure_D (norm_cis _))).mono subset_closure)
    hTip hst ht hz
  obtain ⟨hD,hInv,hder⟩ := radial_inverse_of_physical_ode hst' (hrec _ hs') (hrec _ ht')
    hWc hfDiff hfInj hfD hf0 hfder hfcont hfread hODE
  refine ⟨?_,hInv,by rw [hT];exact hder,hfDiff,hfcont,?_⟩
  · rw [hD,show f=(A s)∘(radialInv (e.inward s).W S)∘(B t) from rfl,
      Set.image_comp,Set.image_comp,(hBD t ht).image_eq,hgen.2.2.1.image_eq]
  · have hcl₁ : ContinuousOn (fun z : ℂ=>y.inv (σ s) (pt (f z))) (closure D) := by
      apply (hrec _ hs').1.2.comp (OnePoint.continuous_coe.continuousOn.comp hfcont
        (mapsTo_closedDisk hfcont hfD))
      intro z hz
      rw [N20_0.closure_disc_eq_image]
      exact mem_image_of_mem pt (mapsTo_closedDisk hfcont hfD hz)
    have hcl₂ : ContinuousOn (fun z : ℂ=>y.inv (σ t) (pt z)) (closure D) :=
      (hrec _ ht').1.2.comp OnePoint.continuous_coe.continuousOn
        (fun z hz=>by rw [N20_0.closure_disc_eq_image];exact mem_image_of_mem pt hz)
    exact (show EqOn (fun z : ℂ=>y.inv (σ s) (pt (f z))) (fun z=>y.inv (σ t) (pt z)) D from hfread).of_subset_closure
      hcl₁ hcl₂ subset_closure Subset.rfl

end IGBlueprint.Lib.N24_3

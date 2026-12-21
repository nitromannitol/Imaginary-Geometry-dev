import IGBlueprint.Lib.N6_3Arg
import IGBlueprint.Lib.N62_4SectorTransition
import IGBlueprint.Lib.N62_4FieldTransition
import IGBlueprint.Lib.N62_4TransitionLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N62_4
open N5_3LiftDivide N4_5X
open QuantumZipper (H)

/-- Ground the exterior chart's physical derivative lift at a common
genuine real root, and transport the given common reference field
to the actual physical exterior coordinate. -/
theorem sector_exterior_field {k δ r : ℝ} (hδ : 0<δ)
    {F G R T : ℂ→ℂ} {a b θ : ℂ→ℝ} {h₁ h₂ : HField}
    (hFd : DifferentiableOn ℂ F (halfDisk r)) (hFi : InjOn F (halfDisk r))
    (hFm : MapsTo F (halfDisk r) QuantumZipper.H) (ha : Lift (halfDisk r) F a)
    (hGd : DifferentiableOn ℂ G (halfDisk r)) (hGi : InjOn G (halfDisk r))
    (hGm : MapsTo G (halfDisk r) QuantumZipper.H) (hb : Lift (halfDisk r) G b)
    (hRd : DifferentiableOn ℂ R (exterior δ))
    (hRi : InjOn R (exterior δ∩QuantumZipper.H)) (hRm : MapsTo R (exterior δ∩QuantumZipper.H) (halfDisk r))
    (hTd : DifferentiableOn ℂ T (exterior δ)) (hTi : InjOn T (exterior δ∩QuantumZipper.H))
    (hTm : MapsTo T (exterior δ∩QuantumZipper.H) H) (hθ : Lift (exterior δ) T θ)
    (hIR : EqOn (F ∘ R) id (exterior δ∩QuantumZipper.H))
    (hTR : EqOn (G ∘ R) T (exterior δ∩QuantumZipper.H))
    {x p : ℝ} (hx : (x:ℂ)∈exterior δ) (hp : R x=(p:ℂ))
    (ha0 : Tendsto a (𝓝[halfDisk r] (p:ℂ)) (𝓝 0))
    (hb0 : Tendsto b (𝓝[halfDisk r] (p:ℂ)) (𝓝 0))
    (hθ0 : ContinuousAt θ x) (hθx : θ x=0)
    (hfield : coordField (hCap r) F a (chi k) h₁=coordField (hCap r) G b (chi k) h₂) :
    let W : Window := ⟨exterior δ∩QuantumZipper.H,(exterior_open δ).inter QuantumZipper.isOpen_H⟩
    restrictField W h₁=pullAdd W T (fun z=>-chi k*θ z) h₂ := by
  let D := exterior δ∩QuantumZipper.H
  have hDo : IsOpen D := (exterior_open δ).inter QuantumZipper.isOpen_H
  have hDc : IsPreconnected D := exterior_upper_preconnected hδ
  have harg (z : ℂ) (hz : z∈D) : ArgOf (b (R z)-a (R z)) (deriv T z) := by
    have hRder := (hRd.differentiableAt ((exterior_open δ).mem_nhds hz.1)).hasDerivAt
    have hFder := (hFd.differentiableAt ((N26_2.isOpen_halfDisk r).mem_nhds (hRm hz))).hasDerivAt
    have hGder := (hGd.differentiableAt ((N26_2.isOpen_halfDisk r).mem_nhds (hRm hz))).hasDerivAt
    have he := hIR.deriv hDo hz
    rw [(hFder.comp z hRder).deriv,deriv_id] at he
    have hTder := hTR.deriv hDo hz
    rw [(hGder.comp z hRder).deriv] at hTder
    have harg' := argOf_quotient (hb.2 _ (hRm hz)) (ha.2 _ (hRm hz))
    have hFne := (ha.2 _ (hRm hz)).1
    have hEq : deriv G (R z)/deriv F (R z)=deriv T z := by
      rw [←hTder,div_eq_mul_inv]
      congr 1
      exact (eq_inv_of_mul_eq_one_right he).symm
    rwa [hEq] at harg'
  have hxcl : (x:ℂ)∈closure D := by
    have hH : (x:ℂ)∈closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; simp [QuantumZipper.Hbar]
    exact (exterior_open δ).inter_closure ⟨hx,hH⟩
  have hRlim : Tendsto R (𝓝[D] (x:ℂ)) (𝓝[halfDisk r] (p:ℂ)) := by
    rw [←hp]
    refine tendsto_nhdsWithin_iff.2 ⟨?_,eventually_nhdsWithin_of_forall hRm⟩
    exact (hRd.continuousOn.continuousAt ((exterior_open δ).mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  have hθlim : Tendsto θ (𝓝[D] (x:ℂ)) (𝓝 0) := by
    rw [←hθx]
    exact hθ0.tendsto.mono_left nhdsWithin_le_nhds
  have hEq := arg_lifts_eq_of_boundary_limit hDc
    ((hb.1.comp (hRd.continuousOn.mono inter_subset_left) hRm).sub
      (ha.1.comp (hRd.continuousOn.mono inter_subset_left) hRm))
    (hθ.1.mono inter_subset_left) harg (fun z hz=>hθ.2 z hz.1) hxcl
    (by change Tendsto (fun z=>b (R z)-a (R z)) (𝓝[D] (x:ℂ)) (𝓝 0); simpa using (hb0.comp hRlim).sub (ha0.comp hRlim)) hθlim
  let W : Window := ⟨D,hDo⟩
  have hWH : W≤hWin := inter_subset_right
  have hVeq : points (hCap r)=halfDisk r := N6_3Arg.points_hCap _
  have hRd' : DifferentiableOn ℂ R (points W) := hRd.mono inter_subset_left
  unfold coordField at hfield
  apply pullAdd_inverse_transition (V:=hCap r) hWH
    (by rwa [hVeq]) (by rwa [hVeq]) (by rwa [hVeq])
    (by rwa [hVeq]) (by rwa [hVeq]) (by rwa [hVeq])
    hRd' hRi (by rwa [hVeq])
    (by rw [hVeq]; exact ha.1.const_mul (-chi k))
    (by rw [hVeq]; exact hb.1.const_mul (-chi k))
    hIR hTR ?_ hfield
  intro z hz
  change -chi k*b (R z)-(-chi k*a (R z))= -chi k*θ z
  have he := hEq hz
  change b (R z)-a (R z)=θ z at he
  rw [←he]
  ring

end IGBlueprint.Lib.N62_4

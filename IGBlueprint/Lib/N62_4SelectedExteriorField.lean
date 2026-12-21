import IGBlueprint.Lib.N62_4EndChartGerm
import IGBlueprint.Lib.N62_4SectorField

set_option autoImplicit false
noncomputable section
open Set Topology Complex
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)

/-- At an actual common listed root the original sector arguments
ground the physical exterior comparison field with the correct real lift. -/
theorem selected_exterior_field {k r δ : ℝ} (hδ : 0<δ)
    {F G : EndChart} {s : Side} (hF : F.sector r s pole) (hG : G.sector r s pole)
    {R T : ℂ→ℂ}
    (hRd : DifferentiableOn ℂ R (exterior δ)) (hRi : InjOn R (exterior δ))
    (hRm : MapsTo R (exterior δ∩H) (halfDisk r))
    (hTd : DifferentiableOn ℂ T (exterior δ)) (hTi : InjOn T (exterior δ))
    (hTm : MapsTo T (exterior δ∩H) H)
    (hLift : Lift (exterior δ) T (arg ∘ deriv T))
    (hGround : ∀ y : ℝ,(y:ℂ)∈exterior δ → ContinuousAt (arg ∘ deriv T) y ∧ (arg ∘ deriv T) y=0)
    (hRead : ∀ z∈exterior δ∩Hbar,pt (R z)∈EndChart.base r ∧
      F.f (pt (R z))=pt z ∧ G.f (pt (R z))=pt (T z) ∧
      F.inv r (pt z)=pt (R z) ∧ G.inv r (pt (T z))=pt (R z))
    {x y q : ℝ} (hx : (x:ℂ)∈exterior δ) (hq : q∈Ioo 0 r)
    (hFx : F.f (realPt (s.sign*q))=realPt x)
    (hGy : G.f (realPt (s.sign*q))=realPt y)
    {h₁ h₂ : HField} (hField : F.pull k r h₁=G.pull k r h₂) :
    T x=(y:ℂ) ∧
    let W : Window := ⟨exterior δ∩H,(exterior_open δ).inter QuantumZipper.isOpen_H⟩
    restrictField W h₁=pullAdd W T (fun z=>-chi k*(arg ∘ deriv T) z) h₂ := by
  have hxbar : (x:ℂ)∈Hbar := by simp [Hbar]
  obtain ⟨hRbase,hFroot,hGroot,hInvF,hInvG⟩ := hRead x ⟨hx,hxbar⟩
  have hqbase : realPt (s.sign*q)∈EndChart.base r := by
    refine ⟨(s.sign*q:ℝ),N6_3Nest.cdisk_sub_closure hF.1 ⟨by simp,?_⟩,rfl⟩
    rw [norm_real,Real.norm_eq_abs]
    cases s <;> simp [Side.sign,abs_of_pos hq.1,hq.2.le]
  have hRoot : R x=(s.sign*q:ℝ) :=
    OnePoint.coe_injective (hF.2.2.2.1 hRbase hqbase (hFroot.trans hFx.symm))
  have hTxy : T x=(y:ℂ) := by
    apply OnePoint.coe_injective
    change pt (T (x:ℂ))=pt (y:ℂ)
    rw [←hGroot,hRoot]
    exact hGy
  obtain ⟨hFi,hFm,A,hAd,hA0,hAE,hAs,hAp⟩ := end_chart_germ hF
  obtain ⟨hGi,hGm,B,hBd,hB0,hBE,hBs,hBp⟩ := end_chart_germ hG
  have hIR : EqOn (F.coord ∘ R) id (exterior δ∩H) := by
    intro z hz
    change value (F.f (pt (R z)))=z
    rw [(hRead z ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩).2.1,N4_1.value_pt]
  have hTR : EqOn (G.coord ∘ R) T (exterior δ∩H) := by
    intro z hz
    change value (G.f (pt (R z)))=T z
    rw [(hRead z ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩).2.2.1,N4_1.value_pt]
  refine ⟨hTxy,?_⟩
  exact sector_exterior_field hδ hF.2.2.2.2.2.1 hFi hFm hF.2.2.2.2.2.2.2.1
    hG.2.2.2.2.2.1 hGi hGm hG.2.2.2.2.2.2.2.1 hRd
    (hRi.mono inter_subset_left) hRm hTd (hTi.mono inter_subset_left) hTm hLift hIR hTR
    hx hRoot (hF.2.2.2.2.2.2.2.2 q hq).2.2 (hG.2.2.2.2.2.2.2.2 q hq).2.2
    (hGround x hx).1 (hGround x hx).2 hField

end IGBlueprint.Lib.N62_4

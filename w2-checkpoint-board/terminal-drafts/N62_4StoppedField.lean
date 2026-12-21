import IGBlueprint.Lib.N62_4StoppedLift

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal
namespace IGBlueprint.Lib.N62_4
open N4_6FieldCompose N4_6FieldRead
open QuantumZipper (H fwdMap fwdMapInv)

/-- The common exterior physical field identity survives the actual
two stopped coordinate maps with the continued argument correction. -/
theorem stopped_common_field {a b : Stage} (haW : Continuous a.W) (ha0 : a.W 0=0)
    (hbW : Continuous b.W) (hb0 : b.W 0=0)
    {t u : ℝ≥0} {k : ℝ} {D V : Window} (hDH : D≤hWin) (hVH : V≤hWin)
    {T G : ℂ→ℂ} {θ μ : ℂ→ℝ} {h₁ h₂ : HField}
    (hTd : DifferentiableOn ℂ T (points V)) (hTi : InjOn T (points V))
    (hTm : MapsTo T (points V) (points hWin)) (hθ : ContinuousOn θ (points V))
    (hGd : DifferentiableOn ℂ G (points D)) (hGi : InjOn G (points D))
    (hGm : MapsTo G (points D) (points hWin)) (hμ : ContinuousOn μ (points D))
    (hAM : MapsTo (a.unzip t) (points D) (points V))
    (hRead : EqOn (b.unzip u ∘ G) (T ∘ a.unzip t) (points D))
    (harg : ∀ z∈points D,μ z= -N37_3.logTerm a.toDrive.realDriver t z+
      θ (a.unzip t z)+N37_3.logTerm b.toDrive.realDriver u (G z))
    (hfield : restrictField V h₁=pullAdd V T (fun z=>-chi k*θ z) h₂) :
    restrictField D (a.active k h₁ t)=coordField D G μ (chi k) (b.active k h₂ u) := by
  let W₁ := a.toDrive.realDriver
  let W₂ := b.toDrive.realDriver
  have hW₁ : Continuous W₁ := haW.comp continuous_real_toNNReal
  have hW₂ : Continuous W₂ := hbW.comp continuous_real_toNNReal
  have h10 : W₁ 0=0 := by simpa [W₁,Drive.realDriver] using ha0
  have h20 : W₂ 0=0 := by simpa [W₂,Drive.realDriver] using hb0
  have hd₁ : DifferentiableOn ℂ (a.unzip t) (points hWin) := QuantumZipper.RS.differentiableOn_fwdMapInv hW₁ h10 t.coe_nonneg
  have hd₂ : DifferentiableOn ℂ (b.unzip u) (points hWin) := QuantumZipper.RS.differentiableOn_fwdMapInv hW₂ h20 u.coe_nonneg
  have hi₁ : InjOn (a.unzip t) (points hWin) := QuantumZipper.RS.injOn_fwdMapInv_H hW₁ h10 t.coe_nonneg
  have hi₂ : InjOn (b.unzip u) (points hWin) := QuantumZipper.RS.injOn_fwdMapInv_H hW₂ h20 u.coe_nonneg
  have hm₁ : MapsTo (a.unzip t) (points hWin) (points hWin) := fun z hz=>
    QuantumZipper.RS.fwdMapInv_mem_H hW₁ h10 t.coe_nonneg hz
  have hm₂ : MapsTo (b.unzip u) (points hWin) (points hWin) := fun z hz=>
    QuantumZipper.RS.fwdMapInv_mem_H hW₂ h20 u.coe_nonneg hz
  let α := fun z=>chi k*N37_3.logTerm W₁ t z
  let β := fun z=>chi k*N37_3.logTerm W₂ u z
  have hα : ContinuousOn α (points hWin) := (N37_3.continuousOn_logTerm hW₁ h10 t.coe_nonneg).const_mul _
  have hβ : ContinuousOn β (points hWin) := (N37_3.continuousOn_logTerm hW₂ h20 u.coe_nonneg).const_mul _
  have hleft : pullAdd D (a.unzip t) α (restrictField V h₁)=pullAdd D (a.unzip t) α h₁ := by
    rw [←N21_2.pullAdd_id_restrict hVH,pullAdd_comp differentiableOn_id (injOn_id _) hVH continuousOn_const
      (hd₁.mono hDH) (hi₁.mono hDH) hAM (hα.mono hDH)]
    exact pullAdd_congr_on h₁ (fun _ _=>rfl) (fun z hz=>by simp)
  have he := congrArg (pullAdd D (a.unzip t) α) hfield
  rw [hleft,pullAdd_comp hTd hTi hTm (hθ.const_mul (-chi k)) (hd₁.mono hDH)
    (hi₁.mono hDH) hAM (hα.mono hDH)] at he
  unfold Stage.active coordField
  change restrictField D (pullAdd hWin (a.unzip t) α h₁)=
    pullAdd D G (fun z=>-chi k*μ z) (pullAdd hWin (b.unzip u) β h₂)
  rw [N21_2.restrictField_pullAdd hDH hd₁ hi₁ hm₁ hα,
    pullAdd_comp hd₂ hi₂ hm₂ hβ hGd hGi hGm (hμ.const_mul (-chi k)),he]
  apply pullAdd_congr_on h₂ hRead.symm
  intro z hz
  change -chi k*θ (a.unzip t z)+α z=β (G z)+ -chi k*μ z
  rw [harg z hz]
  dsimp [α,β,W₁,W₂]
  ring

end IGBlueprint.Lib.N62_4

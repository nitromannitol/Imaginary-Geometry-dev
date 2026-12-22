import IGBlueprint.Lib.N25_6AimedInverseRead
import IGBlueprint.Lib.N25_6SimpleSlit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE

/-- Every bounded initial portion of the fresh tail, in its original
Aimed coordinate, is a genuine simple half-plane slit starting at
the specified zero access. -/
theorem aimed_slit_arc {F : SphereMap} {c : Sph} {x S : ℝ}
    (hS : 0<S) (hChord : ChordChart F (F '' half) c (realPt x))
    (hUpper : F '' half⊆half)
    {η : ℝ→ℂ} (hc : ContinuousOn η (Icc 0 S)) (hi : InjOn η (Icc 0 S))
    (hTail : ∀ u∈Ioc 0 S,pt (η u)∈F '' half)
    (hLaunch : Tendsto (fun u=>InverseOn F half (pt (η u))) (𝓝[>] (0:ℝ)) (𝓝 (pt 0))) :
    let γ (u:ℝ):=if u=0 then 0 else Function.invFunOn (localCoord F) H (η u)
    ContinuousOn γ (Icc 0 S)∧InjOn γ (Icc 0 S)∧γ 0=0∧
      MapsTo γ (Ioc 0 S) H∧(∀ u∈Ioc 0 S,localCoord F (γ u)=η u) := by
  intro γ
  let f:=localCoord F
  have hFin (w:ℂ) (hw:w∈H) : F (pt w)≠pole :=
    fun h=>N17_2Comp.pole_not_mem_half (h ▸ hUpper ⟨pt w,N1_1.pt_mem_half_iff.2 hw,rfl⟩)
  have hfd : DifferentiableOn ℂ f H := fun w hw=>
    (hChord.1.1.2.2.2.2 w (N1_1.pt_mem_half_iff.2 hw) (hFin w hw)).differentiableWithinAt
  have hfi : InjOn f H := by
    intro w hw v hv h
    apply OnePoint.coe_injective
    apply hChord.1.1.2.2.1.injOn (N1_1.pt_mem_half_iff.2 hw) (N1_1.pt_mem_half_iff.2 hv)
    exact ((N4_5.pt_value' (hFin w hw)).symm.trans (congrArg pt h)).trans (N4_5.pt_value' (hFin v hv))
  have hConf : SupercriticalConformalCovariance.IsConformalBijection f H (f '' H):=⟨hfd,hfi.bijOn_image⟩
  have hIc := (isConformalBijection_invFunOn isOpen_H hConf).1.continuousOn
  have hRead (u:ℝ) (hu:u∈Ioc 0 S) := aimed_inverse_coord hChord hUpper (hTail u hu)
  have hImg (u:ℝ) (hu:u∈Ioc 0 S) : η u∈f '' H :=
    ⟨_,(hRead u hu).1,(hRead u hu).2.2⟩
  have hγe (u:ℝ) (hu:u∈Ioc 0 S) : γ u=Function.invFunOn f H (η u) := by simp [γ,hu.1.ne',f]
  have hγH (u:ℝ) (hu:u∈Ioc 0 S) : γ u∈H := by rw [hγe u hu];exact (hRead u hu).1
  have hγEq (u:ℝ) (hu:u∈Ioc 0 S) : f (γ u)=η u := by rw [hγe u hu];exact (hRead u hu).2.2
  have hγ0 : γ 0=0:=by simp [γ]
  have hcc : ContinuousOn γ (Ioc 0 S) := (hIc.comp (hc.mono Ioc_subset_Icc_self) hImg).congr hγe
  have hStart := aimed_inverse_launch hChord hUpper
    ((show ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Ioc 0 S from Ioc_mem_nhdsGT hS).mono fun u hu=>hTail u hu) hLaunch
  have hγStart : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 0) :=
    hStart.congr' (eventually_mem_nhdsWithin.mono fun u hu=>by simp [γ,show u≠0 from hu.ne'])
  refine ⟨?_,?_,hγ0,hγH,hγEq⟩
  · intro u hu
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0]
      have h : ContinuousWithinAt γ (Ioc (0:ℝ) S) 0 := by
        rw [ContinuousWithinAt,hγ0]
        exact hγStart.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
      exact (continuousWithinAt_insert_self.2 h).mono (fun v hv=>
        hv.1.eq_or_lt.elim (fun he=>Or.inl he.symm) (fun hlt=>Or.inr ⟨hlt,hv.2⟩))
    · exact (hcc u ⟨h0,hu.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨Ioi 0,isOpen_Ioi,h0,fun v hv=>⟨hv.1,hv.2.2⟩⟩)
  · intro u hu v hv he
    rcases hu.1.eq_or_lt with h0|h0 <;> rcases hv.1.eq_or_lt with h0'|h0'
    · exact h0.symm.trans h0'
    · have h:=hγH v ⟨h0',hv.2⟩
      rw [←he,←h0,hγ0] at h
      change 0<Complex.im _ at h;simp at h
    · have h:=hγH u ⟨h0,hu.2⟩
      rw [he,←h0',hγ0] at h
      change 0<Complex.im _ at h;simp at h
    · exact hi hu hv (by rw [←hγEq u ⟨h0,hu.2⟩,←hγEq v ⟨h0',hv.2⟩,he])

end IGBlueprint.Lib.N25_6

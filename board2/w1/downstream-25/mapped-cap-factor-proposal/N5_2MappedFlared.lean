import IGBlueprint.Lib.N5_2MappedCap
import IGBlueprint.Lib.N4_6FlaredCap
import IGBlueprint.Lib.N4_1ClosedCurveMap

set_option autoImplicit false
noncomputable section
open Set Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_6FlaredCap

/-- An analytic embedding of a smooth crosscut supplies a smooth
image edge including the transverse real endpoints. -/
theorem mapped_smooth_edge {γ : ℝ→ℂ} (hγd : ContDiff ℝ ⊤ γ)
    (hγi : InjOn γ unitInterval)
    (hγ0 : (derivWithin γ unitInterval 0).im≠0)
    (hγ1 : (derivWithin γ unitInterval 1).im≠0)
    {g : ℂ→ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hγ : MapsTo γ unitInterval U)
    (hi : InjOn g (γ '' unitInterval))
    (hH : ∀ t∈Ioo (0:ℝ) 1,0<(g (γ t)).im)
    (h0 : (g (γ 0)).im=0) (h1 : (g (γ 1)).im=0)
    (hd0 : ∃ R:ℝ,0<R ∧ deriv g (γ 0)=R)
    (hd1 : ∃ R:ℝ,0<R ∧ deriv g (γ 1)=R) :
    PieceSmoothCrosscut (Curve.ofFun (pt∘g∘γ)) := by
  let f := g ∘ γ
  have hfd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f unitInterval :=
    ((hg.contDiffOn hU).restrict_scalars ℝ).comp (hγd.of_le le_top).contDiffOn hγ
  have hfi : InjOn f unitInterval := fun s hs t ht he=>hγi hs ht (hi (mem_image_of_mem _ hs) (mem_image_of_mem _ ht) he)
  let p : RawCurve := ⟨fun u=>pt (f u),OnePoint.continuous_coe.comp (continuousOn_iff_continuous_restrict.1 hfd.continuousOn)⟩
  have hp : Function.Injective p := fun s t he=>Subtype.ext (hfi s.2 t.2 (OnePoint.coe_injective he))
  have he : Curve.ofFun (pt ∘ f)=Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _=>rfl
  have hderiv (s : ℝ) (hs : s∈unitInterval) (hds : ∃ R : ℝ,0<R ∧ deriv g (γ s)=R)
      (hγs : (derivWithin γ unitInterval s).im≠0) : (derivWithin f unitInterval s).im≠0 := by
    obtain ⟨R,hR,he⟩ := hds
    have hg' := (hg.differentiableAt (hU.mem_nhds (hγ hs))).hasDerivAt
    have hγ' := (hγd.differentiable (by simp) s).hasDerivAt
    have hf' := hg'.scomp s hγ'
    rw [hf'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs),he]
    rw [hγ'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)] at hγs
    change (deriv γ s*(R:ℂ)).im≠0
    rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    exact mul_ne_zero hγs hR.ne'
  refine ⟨⟨?_,?_,?_,?_⟩,f,hfd.continuousOn,hfi,rfl,
    ⟨1,fun i=>(i:ℝ),Nat.strictMono_cast,Nat.cast_zero,Nat.cast_one,?_⟩,?_,?_⟩
  · rw [he]; exact N4_5B.simple_ofRaw hp
  · rw [he,N4_5B.openTrace_ofRaw hp]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨f t,hH t ht,rfl⟩
  · rw [he,N4_3Rep.start_ofRaw]
    have he0 : f 0=((f 0).re:ℂ) := Complex.ext rfl (by exact h0)
    change pt (f 0)∈frontier half
    rw [he0]
    exact N17_2Far.pt_real_mem _
  · rw [he,N4_3Rep.finish_ofRaw]
    have he1 : f 1=((f 1).re:ℂ) := Complex.ext rfl (by exact h1)
    change pt (f 1)∈frontier half
    rw [he1]
    exact N17_2Far.pt_real_mem _
  · intro i hi
    have hi0 : i=0 := Nat.lt_one_iff.1 hi
    subst i
    simpa using hfd
  · exact hderiv 0 ⟨le_rfl,zero_le_one⟩ hd0 hγ0
  · exact hderiv 1 ⟨zero_le_one,le_rfl⟩ hd1 hγ1

/-- A conformal embedding regular on the closed flared cap supplies a
smooth image edge, including transverse real endpoints. -/
theorem mapped_flared_edge {c m h ρ : ℝ} (hm : 0 ≤ m) (hh : 0<h) (hρ : 0<ρ)
    {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hγ : MapsTo (flaredArcF c m h ρ) unitInterval U)
    (hi : InjOn g (flaredArcF c m h ρ '' unitInterval))
    (hH : ∀ t∈Ioo (0:ℝ) 1,0<(g (flaredArcF c m h ρ t)).im)
    (h0 : (g (flaredArcF c m h ρ 0)).im=0)
    (h1 : (g (flaredArcF c m h ρ 1)).im=0)
    (hd0 : ∃ R : ℝ,0<R ∧ deriv g (flaredArcF c m h ρ 0)=R)
    (hd1 : ∃ R : ℝ,0<R ∧ deriv g (flaredArcF c m h ρ 1)=R) :
    PieceSmoothCrosscut (Curve.ofFun (pt ∘ g ∘ flaredArcF c m h ρ)) := by
  have hγi : InjOn (flaredArcF c m h ρ) unitInterval := by
    intro s hs t ht he
    exact congrArg Subtype.val (flaredRaw_inj hm hh hρ
      (show flaredRaw c m h ρ ⟨s,hs⟩=flaredRaw c m h ρ ⟨t,ht⟩ from congrArg pt he))
  apply mapped_smooth_edge (contDiff_flaredArcF c m h ρ) hγi _ _
    hU hg hγ hi hH h0 h1 hd0 hd1
  · rw [flaredArc_deriv_im c m h ρ 0 ⟨le_rfl,zero_le_one⟩,
      N6_3Nest.derivWithin_arcF ρ ⟨le_rfl,zero_le_one⟩,N6_3Nest.arcF_zero]
    simp [hh.ne',hρ.ne',Real.pi_ne_zero]
  · rw [flaredArc_deriv_im c m h ρ 1 ⟨zero_le_one,le_rfl⟩,
      N6_3Nest.derivWithin_arcF ρ ⟨zero_le_one,le_rfl⟩,N6_3Nest.arcF_one]
    simp [hh.ne',hρ.ne',Real.pi_ne_zero]

end IGBlueprint.Lib.N5_2

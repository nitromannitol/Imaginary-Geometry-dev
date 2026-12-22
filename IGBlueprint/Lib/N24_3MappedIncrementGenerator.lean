import IGBlueprint.Lib.N24_3ActualIncrementGenerator
import IGBlueprint.Lib.N24_3SourceCapLimit
import IGBlueprint.Lib.N24_3TraceKernelContinuity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- A physical reciprocal coordinate transition is onto the disk,
by the actual bijective exterior chart relation. -/
theorem physical_transition_bijOn {K L : Set ℂ} {s t : ℝ}
    {f g : SphereMap} (hf : reciprocalDisk K s f) (hg : reciprocalDisk L t g)
    (H : Sph≃ₜSph) (hAB : H '' unboundedComp K=unboundedComp L)
    {A : ℂ→ℂ} (hAD : MapsTo A D D)
    (he : ∀ z∈D,g (pt (A z))=H (f (pt z))) : BijOn A D D := by
  refine ⟨hAD,?_,?_⟩
  · intro z hz w hw hzw
    have h := (he z hz).symm.trans ((congrArg (g∘pt) hzw).trans (he w hw))
    exact OnePoint.coe_injective (hf.1.1.2.2.1.injOn
      (mem_image_of_mem pt hz) (mem_image_of_mem pt hw) (H.injective h))
  · intro w hw
    have hwL := hg.1.1.2.2.1.mapsTo (mem_image_of_mem pt hw)
    rw [←hAB] at hwL
    obtain ⟨z,hz,heq⟩ := hwL
    obtain ⟨v,⟨u,hu,rfl⟩,hev⟩ := hf.1.1.2.2.1.surjOn hz
    refine ⟨u,hu,?_⟩
    exact OnePoint.coe_injective (hg.1.1.2.2.1.injOn
      (mem_image_of_mem pt (hAD hu)) (mem_image_of_mem pt hw)
      ((he u hu).trans ((congrArg H hev).trans heq)))

/-- The actual target increment generators are forced by the
source's genuine shrinking radial cap, and converge at the mapped
driving access. No generating ODE of the target ray is presupposed. -/
theorem mapped_increment_generators {e y : PlaneRay} {E E' : ℝ}
    (he : e.geometricTo E)
    (hy : ∀ u≤E',reciprocalDisk (y.trace u) u (y.inv u))
    {θ : ℝ→ℝ} (hθc : ContinuousOn θ (Iic E)) (hθm : StrictMonoOn θ (Iic E))
    (hθmap : MapsTo θ (Iic E) (Iic E'))
    (H : Sph≃ₜSph) (hdom : ∀ u≤E,H '' e.domain u=y.domain (θ u))
    {A : ℝ→ℂ→ℂ} (hAD : ∀ u≤E,MapsTo (A u) D D)
    (hEq : ∀ u≤E,∀ z∈D,y.inv (θ u) (pt (A u z))=H (e.inv u (pt z)))
    {s : ℝ} (hs : s<E)
    (hAc : ContinuousWithinAt (A s) D (cis ((e.inward s).W 0)))
    (hunit : ‖A s (cis ((e.inward s).W 0))‖=1)
    {u : ℕ→ℝ} (hu : ∀ n,u n∈Ioc s E)
    (hulim : Tendsto u atTop (𝓝 s)) :
    ∃ F Q : ℕ→ℂ→ℂ,
      (∀ n,InjOn (F n) D) ∧ (∀ n,MapsTo (F n) D D) ∧
      (∀ n z,z∈D→ y.inv (θ s) (pt (F n z))=y.inv (θ (u n)) (pt z)) ∧
      TendstoLocallyUniformlyOn Q
        (fun z=>herglotzRieszKernel 0 z (A s (cis ((e.inward s).W 0)))) atTop D ∧
      ∀ n z,z∈D→ F n z=z*Complex.exp (-((θ (u n)-θ s:ℝ):ℂ)*Q n z) := by
  have hrec (v : ℝ) (hv : v≤E) : reciprocalDisk (e.trace v) v (e.inv v) :=
    ((he.2.2.2 v hv).2.1).1
  have hbij (v : ℝ) (hv : v≤E) : BijOn (A v) D D :=
    physical_transition_bijOn (hrec v hv) (hy _ (hθmap hv)) H (hdom v hv) (hAD v hv) (hEq v hv)
  have hstrict (n : ℕ) : θ s<θ (u n) := hθm hs.le (hu n).2 (hu n).1
  have hsub (n : ℕ) : unboundedComp (y.trace (θ (u n)))⊆unboundedComp (y.trace (θ s)) :=
    unboundedComp_anti (trace_mono y (hstrict n).le)
  have hinc (n : ℕ) := actual_normalized_increment
    (show (0:ℂ)∈y.trace (θ s) from mem_insert _ _)
    (show (0:ℂ)∈y.trace (θ (u n)) from mem_insert _ _)
    (hy _ (hθmap hs.le)) (hy _ (hθmap (hu n).2)) (by
      change recipChart (y.inv (θ (u n))) '' D⊆recipChart (y.inv (θ s)) '' D
      rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,image_recipChart (hy _ (hθmap (hu n).2)) (mem_insert _ _),
        image_recipChart (hy _ (hθmap hs.le)) (mem_insert _ _)]
      exact preimage_mono (hsub n))
  choose F hFd hFi hFD hF0 hFder hFread using hinc
  let τ := fun n=>(u n-s).toNNReal
  let τmax := (E-s).toNNReal
  let W := (e.inward s).W
  have hτ (n : ℕ) : τ n≤τmax := Real.toNNReal_le_toNNReal (sub_le_sub_right (hu n).2 _)
  have hτlim : Tendsto τ atTop (𝓝 0) := by
    have h := continuous_real_toNNReal.continuousAt.tendsto.comp (hulim.sub (tendsto_const_nhds (x:=s)))
    rw [sub_self,Real.toNNReal_zero] at h
    exact h
  have hgen (t : ℝ≥0) (ht : t≤τmax) : diskGenerated W t := by
    apply ((he.2.2.2 s hs.le).2.2.2 t ?_).1
    have h' := NNReal.coe_le_coe.2 ht
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hs.le)] at h'
    linarith
  have hWc : ContinuousOn W (Icc 0 τmax) := by
    change ContinuousOn (fun t : ℝ≥0=> -fracTurn (e.U s)-(e.U (s+(t:ℝ))-e.U s)) _
    apply continuousOn_const.sub
    apply (he.2.1.comp (continuous_const.add NNReal.continuous_coe).continuousOn ?_).sub continuousOn_const
    intro t ht
    have hh := NNReal.coe_le_coe.2 ht.2
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hs.le)] at hh
    exact (by linarith : s+(t:ℝ)≤E)
  have hsource (n : ℕ) : ∀ z∈D,e.inv s (pt (radialInv W (τ n) z))=e.inv (u n) (pt z) := by
    have heq : s+(τ n:ℝ)=u n := by dsimp [τ];rw [max_eq_left (sub_nonneg.2 (hu n).1.le)];ring
    have hstep := (he.2.2.2 s hs.le).2.2.2 (τ n) (by rw [heq];exact (hu n).2)
    intro z hz
    have h := (hstep.2.2 z (subset_closure hz)).symm
    rwa [heq] at h
  have hcap (n : ℕ) : D\(F n '' D)=A s '' (D\radialDomain W (τ n)) := by
    have hmap : MapsTo (radialInv W (τ n)) D D := fun z hz=>
      N20_2.mem_D_of_mem (N20_2.radialInv_mem (hgen _ (hτ n)) hz)
    have he := nested_increment_conjugacy hmap (hFD n) (hbij s hs.le) (hbij (u n) (hu n).2)
      (hy _ (hθmap hs.le)).1.1.2.2.1.injOn (hsource n) (hFread n)
      (hEq s hs.le) (hEq (u n) (hu n).2)
    simpa only [(hgen _ (hτ n)).2.2.1.image_eq] using he.2.2
  have hsrc := radial_cap_shrinks hWc hgen hτ hτlim
  have hsmall := image_cap_shrinks hAc (fun n=>sdiff_subset) hsrc
  have hsmall' : ∀ ε>0,∀ᶠ n in atTop,D\(F n '' D)⊆ball (A s (cis (W 0))) ε := by
    intro ε hε
    filter_upwards [hsmall ε hε] with n hn
    rwa [hcap n]
  have hθlim : Tendsto (fun n=>θ (u n)) atTop (𝓝 (θ s)) :=
    (hθc s hs.le).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hulim,Eventually.of_forall fun n=>(hu n).2⟩)
  obtain ⟨Q,hQlim,hQ⟩ := actual_increment_generator (hy _ (hθmap hs.le))
    (fun n=>hy _ (hθmap (hu n).2)) hsub hFd hFi hFD hF0 hFder hFread
    hstrict hθlim hunit hsmall'
  exact ⟨F,Q,hFi,hFD,hFread,hQlim,hQ⟩

end IGBlueprint.Lib.N24_3

import IGBlueprint.Lib.N27_5SelectedOpenings
import IGBlueprint.Lib.N27_5CommonInverseRead

/-! The actual protected opening has a full physical boundary read
on the entire real collar. The Borel common inverse access then
lands at the correct point of the extended normalized disk map. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5OpeningBoundaryRead
open N21_3 N29_1 N27_5PhysicalOpening N27_5CommonInverseRead N27_5DistinctAccess

/-- The literal opening Möbius map sends every finite real argument
to the unit circle with its actual access. -/
theorem f_real_norm (w v ρ : ℝ) (z : ℂ) (R x t : ℝ) (hz : 0<z.im) :
    ‖(PlaneTurn.before w v ρ z R x).f (t:ℂ)‖=1 := by
  let o := PlaneTurn.before w v ρ z R x
  have hz0 : z≠0 := fun h=>by simp [h] at hz
  have hden : (t:ℂ)-star z≠0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  have hPole : ‖o.poleImage‖=1 := by
    change ‖cis w*star z/z‖=1
    rw [norm_div,norm_mul,IGBlueprint.Lib.norm_cis,norm_star,one_mul,div_self (norm_ne_zero_iff.2 hz0)]
  have hConj : star ((t:ℂ)-z)=(t:ℂ)-star z := by simp
  have hNorm : ‖(t:ℂ)-z‖=‖(t:ℂ)-star z‖ := by rw [←hConj,norm_star]
  rw [show o.f (t:ℂ)=o.poleImage*((t:ℂ)-z)/((t:ℂ)-star z) from rfl,norm_div,norm_mul,hPole,one_mul,
    hNorm,div_self (norm_ne_zero_iff.2 hden)]

/-- Every finite real bank value in the actual earlier opening has
a genuine full approach to the old compact physical history. -/
theorem physical_real_limit {e : PlaneRay} {q : ℝ} (hf : reciprocalDisk (e.trace q) q (e.inv q))
    (hK : IsCompact (e.trace q)) (z₀ : ℂ)
    (w v ρ : ℝ) (z : ℂ) (R x t : ℝ) (hz : 0<z.im) :
    let o := PlaneTurn.before w v ρ z R x
    ∃ y∈(fun a : ℂ=>a+z₀) '' e.trace q,
      Tendsto (physical e q z₀ o) (𝓝[H] (t:ℂ)) (𝓝 y) := by
  intro o
  let ξ := o.f (t:ℂ)
  have hξ : pt ξ∈unitCircle := ⟨ξ,mem_sphere_zero_iff_norm.2 (f_real_norm w v ρ z R x t hz),rfl⟩
  have hComp : IsComp (pt '' e.trace q)ᶜ (unboundedComp (e.trace q)) :=
    ⟨pole,fun ⟨a,_,ha⟩=>OnePoint.coe_ne_infty a ha,rfl⟩
  obtain ⟨y,hy,hY⟩ := ArcNonconstancy.mapsTo_of_isComp
    (hK.image OnePoint.continuous_coe).isClosed hComp hf.1 hξ
  have hξD := ArcNonconstancy.unitCircle_subset hξ
  have hDen : (t:ℂ)-star z≠0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi;linarith
  have hfD := opening_full_disk w v ρ z R x hz
  let F (u : ℂ) := pt (o.f u)
  have hMap : MapsTo F H (closure disc) := by
    intro u hu
    apply subset_closure
    refine ⟨o.f u,?_,rfl⟩
    have h := hfD.2.mapsTo hu
    rwa [show points dWin=D from isOpen_ball.interior_eq] at h
  have hC : ContinuousAt F (t:ℂ) := OnePoint.continuous_coe.continuousAt.comp
    (PlaneTurn.hasDerivAt_f w v ρ z R x hDen).continuousAt
  have hLim := (hf.1.2 _ hξD).comp hC.continuousWithinAt hMap
  have hVal : ContinuousAt value (e.inv q (F t)) := hY ▸ SphereRiemann.continuousAt_value y
  refine ⟨y+z₀,⟨y,hy,rfl⟩,?_⟩
  have h := (hVal.comp_continuousWithinAt hLim).add continuousWithinAt_const
  change Tendsto (physical e q z₀ o) (𝓝[H] (t:ℂ)) (𝓝 (value (e.inv q (F t))+z₀)) at h
  rwa [show F t=pt ξ from rfl,←hY,N21_3.value_pt] at h

/-- The protected earlier opening provides the true boundary limits
required for a common disk inverse. Every bank point is on the old
history, which is outside the actual common surviving domain. -/
theorem protected_real_limits {e : PlaneRay} {q ρ : ℝ} {z₀ : ℂ} {S : Set ℂ}
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (hK : IsCompact (e.trace q))
    (P : Protected e q z₀ ρ S) (hOwn : Disjoint ((fun a : ℂ=>a+z₀) '' e.trace q) S) :
    ∀ t : ℝ,(t:ℂ)∈ball (0:ℂ) (3*P.o.R)→
      ∃ y∉S,Tendsto (physical e q z₀ P.o) (𝓝[H] (t:ℂ)) (𝓝 y) := by
  have hz : 0<P.target.im := by
    rcases P.target_mem with h|h
    · rw [h];simp
    · rw [mem_singleton_iff] at h;rw [h];simp
  intro t _
  obtain ⟨y,hy,hY⟩ := physical_real_limit hf hK z₀ (-e.U q) (-(e.U q+e.X q)) ρ
    P.target (N27_5SmallOpening.radius P.index) P.anchor t hz
  exact ⟨y,fun h=>Set.disjoint_left.1 hOwn hy h,P.o_eq.symm ▸ hY⟩

/-- The Borel common inverse read at an actual protected launch has
unit modulus and reads exactly the physical starting point through
the continuous extended normalized disk map. -/
theorem access_read_launch {e : PlaneRay} {q ρ : ℝ} {z₀ : ℂ} {S : Window}
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (hK : IsCompact (e.trace q))
    (P : Protected e q z₀ ρ (points S)) (hOwn : Disjoint ((fun a : ℂ=>a+z₀) '' e.trace q) (points S))
    {F g : ℂ→ℂ} {G : ℂ→Sph} (hF : IsConformalBijection F D (points S)) (hg : LeftInvOn g F D)
    (hG : ContinuousOn G (closedBall (0:ℂ) 1)) (hGE : EqOn G (pt∘F) D) :
    let ξ := accessRead (g∘physical e q z₀ P.o) 0
    ‖ξ‖=1 ∧ G ξ=pt (e.η q+z₀) := by
  intro ξ
  have hR : 0<3*P.o.R := by linarith [P.valid.2.1]
  obtain ⟨s,hs,hsr,A,hA,hEq,hUnit,hAccess⟩ := protected_accessRead hR hF hg P.diff P.inj P.maps
    (protected_real_limits hf hK P hOwn)
  have hξ : ‖ξ‖=1 := hAccess.symm ▸ hUnit 0 (mem_ball_self hs) (by simp)
  have hSub : halfDisk s⊆halfDisk (3*P.o.R) := fun z hz=>⟨hz.1,ball_subset_ball hsr.le hz.2⟩
  have hInv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hF
  have hEqInv := inverse_eq hF hg
  let B := g∘physical e q z₀ P.o
  have hBall : ∀ᶠ z in 𝓝[H] (0:ℂ),z∈halfDisk s :=
    self_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hs))
  have hD : ∀ᶠ z in 𝓝[H] (0:ℂ),B z∈D := by
    filter_upwards [hBall] with z hz
    have hM := P.maps (hSub hz)
    change g (physical e q z₀ P.o z)∈D
    rw [hEqInv hM]
    exact hInv.2.mapsTo hM
  have hT : Tendsto B (𝓝[H] (0:ℂ)) (𝓝 ξ) := by
    rw [show ξ=A 0 from hAccess]
    refine (((hA.differentiableAt (ball_mem_nhds _ hs)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    exact hBall.mono fun z hz=>hEq hz
  have hY : Tendsto (F∘B) (𝓝[H] (0:ℂ)) (𝓝 (e.η q+z₀)) := by
    refine P.launch_limit.congr' ?_
    filter_upwards [hBall] with z hz
    have hM := P.maps (hSub hz)
    change physical e q z₀ P.o z=F (g (physical e q z₀ P.o z))
    rw [hEqInv hM,Function.invFunOn_eq (hF.2.image_eq.symm ▸ hM)]
  haveI : (𝓝[H] (0:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [InteractingSLE.closure_H];simp [QuantumZipper.Hbar])
  exact ⟨hξ,extension_reads_access hG hGE hξ hD hT hY⟩

end IGBlueprint.Lib.N27_5OpeningBoundaryRead

#print axioms IGBlueprint.Lib.N27_5OpeningBoundaryRead.f_real_norm
#print axioms IGBlueprint.Lib.N27_5OpeningBoundaryRead.physical_real_limit
#print axioms IGBlueprint.Lib.N27_5OpeningBoundaryRead.protected_real_limits
#print axioms IGBlueprint.Lib.N27_5OpeningBoundaryRead.access_read_launch

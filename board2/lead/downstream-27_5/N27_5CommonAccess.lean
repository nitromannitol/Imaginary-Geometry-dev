import IGBlueprint.Lib.N27_5DiskAccess
import IGBlueprint.Lib.N27_5CommonUniformization
import IGBlueprint.Lib.N27_5MeasurableUniformization
import SupercriticalConformalCovariance.Reversal.Inverse
import InteractingSLE.Foundations.Complex.RiemannMap

/-! The normalized Borel disk map and its actual extended
uniformization have the same boundary accesses. An individual
protected collar in the common component lifts through the
normalized disk map and extends across the bank by its unit-modulus
limit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical
open SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N27_5CommonAccess
open N27_5DiskAccess

/-- The finite coordinate of an actual extended disk chart is the
conformal bijection onto its real plane domain. -/
theorem localCoord_bij {S : Window} {F : SphereMap}
    (hF : Extended F disc (pt '' points S)) :
    IsConformalBijection (localCoord F) D (points S) := by
  have hMap (w : ℂ) (hw : w∈D) : F (pt w)∈pt '' points S :=
    hF.1.2.2.1.mapsTo ⟨w,hw,rfl⟩
  have hPt (w : ℂ) (hw : w∈D) : pt (localCoord F w)=F (pt w) := by
    obtain ⟨y,hy,he⟩ := hMap w hw
    rw [←he]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw
    exact (hF.1.2.2.2.2 _ ⟨w,hw,rfl⟩ (by rw [←hPt w hw];exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  · intro w hw
    obtain ⟨y,hy,he⟩ := hMap w hw
    have hEq : localCoord F w=y := by rw [←he];rfl
    exact hEq.symm ▸ hy
  · intro u hu v hv he
    apply OnePoint.coe_injective
    apply hF.1.2.2.1.injOn ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    rw [←hPt u hu,←hPt v hv,he]
  · intro y hy
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := hF.1.2.2.1.surjOn ⟨y,hy,rfl⟩
    exact ⟨w,hw,OnePoint.coe_injective ((hPt w hw).trans he)⟩

/-- The normalized map chosen by the Borel reader has a continuous
extension to the actual compact closed disk: its change from any
already extended uniformizer is a genuine disk automorphism. -/
theorem exists_normalized_extension {S : Window} {F : SphereMap} {f : ℂ→ℂ}
    (hF : Extended F disc (pt '' points S))
    (hf : IsConformalBijection f D (points S)) :
    ∃ G : ℂ→Sph,ContinuousOn G (closedBall 0 1) ∧
      EqOn G (pt∘f) D := by
  let f₀ := localCoord F
  have h₀ := localCoord_bij hF
  let g := invFunOn f₀ D
  have hg := InteractingSLE.isConformalBijection_invFunOn isOpen_ball h₀
  have hAuto := InteractingSLE.isConformalBijection_comp hg hf
  obtain ⟨u,a,hu,ha,hEq⟩ := InteractingSLE.exists_eqOn_mul_diskMobius_of_isConformalBijection hAuto
  let T (w : ℂ) := u*QuantumZipper.CA.diskMobius a w
  have ha' := mem_ball_zero_iff.1 ha
  have hTc : ContinuousOn T (closedBall 0 1) :=
    (QuantumZipper.CA.differentiableOn_diskMobius ha').continuousOn.const_mul _
  have hTmap : MapsTo T (closedBall 0 1) (closedBall 0 1) := by
    intro w hw
    have h := QuantumZipper.CA.one_sub_sq_norm_diskMobius ha' (mem_closedBall_zero_iff.1 hw)
    rw [mem_closedBall_zero_iff,T,norm_mul,hu,one_mul]
    have hNon : 0≤(1-‖a‖^2)*(1-‖w‖^2)/normSq (1-conj a*w) :=
      div_nonneg (mul_nonneg (by nlinarith [norm_nonneg a])
        (by nlinarith [norm_nonneg w,mem_closedBall_zero_iff.1 hw])) (normSq_nonneg _)
    nlinarith [norm_nonneg (QuantumZipper.CA.diskMobius a w)]
  have hTpt : MapsTo (fun w=>pt (T w)) (closedBall 0 1) (closure disc) := by
    intro w hw
    rw [N20_0.closure_disc_eq_image,closure_ball _ one_ne_zero]
    exact mem_image_of_mem pt (hTmap hw)
  let G (w : ℂ) := F (pt (T w))
  refine ⟨G,hF.2.comp (OnePoint.continuous_coe.comp_continuousOn hTc) hTpt,?_⟩
  intro w hw
  have hTw : T w=g (f w) := (hEq hw).symm
  have hW : g (f w)∈D := hg.2.mapsTo (hf.2.mapsTo hw)
  have hInv : f₀ (g (f w))=f w := Function.invFunOn_eq (h₀.2.image_eq.symm ▸ hf.2.mapsTo hw)
  change F (pt (T w))=pt (f w)
  rw [hTw,←hInv]
  obtain ⟨y,hy,he⟩ := hF.1.2.2.1.mapsTo (show pt (g (f w))∈disc from ⟨_,hW,rfl⟩)
  rw [←he]
  rfl

/-- A protected individual bank in the common component has an
inverse disk coordinate whose modulus must approach one on the
entire real collar. Every smaller closed disk has compact image
strictly inside the common component. -/
theorem inverse_norm_limit {S : Window} {F f : ℂ→ℂ} {r : ℝ}
    (hF : IsConformalBijection F D (points S)) (hMap : MapsTo f (halfDisk r) (points S))
    (hLim : ∀ x : ℝ,(x:ℂ)∈ball (0:ℂ) r→∃ y∉points S,Tendsto f (𝓝[H] (x:ℂ)) (𝓝 y)) :
    ∀ x : ℝ,(x:ℂ)∈ball (0:ℂ) r→
      Tendsto (fun w=>‖invFunOn F D (f w)‖) (𝓝[H] (x:ℂ)) (𝓝 1) := by
  intro x hx
  let g := invFunOn F D∘f
  have hNear : ∀ᶠ w in 𝓝[H] (x:ℂ),w∈halfDisk r := by
    exact Filter.Eventually.and self_mem_nhdsWithin
      (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx))
  have hg : MapsTo g (halfDisk r) D := fun w hw=>Function.invFunOn_mem (hF.2.image_eq.symm ▸ hMap hw)
  obtain ⟨y,hy,hfy⟩ := hLim x hx
  apply Metric.tendsto_nhds.2
  intro ε hε
  let ρ := 1-min (ε/2) (1/2)
  have hρ : ρ<1 := by dsimp [ρ];linarith [lt_min (half_pos hε) (by norm_num : (0:ℝ)<1/2)]
  let K := F '' closedBall (0:ℂ) ρ
  have hKsub : closedBall (0:ℂ) ρ⊆D := closedBall_subset_ball hρ
  have hK : IsCompact K := isCompact_closedBall.image_of_continuousOn (hF.1.continuousOn.mono hKsub)
  have hyK : y∉K := by
    rintro ⟨w,hw,rfl⟩
    exact hy (hF.2.mapsTo (hKsub hw))
  filter_upwards [hNear,hfy.eventually (hK.isClosed.isOpen_compl.mem_nhds hyK)] with w hw hAvoid
  have hgn : ‖g w‖<1 := mem_ball_zero_iff.1 (hg hw)
  have hgt : ρ<‖g w‖ := by
    by_contra! h
    exact hAvoid ⟨g w,mem_closedBall_zero_iff.2 h,Function.invFunOn_eq (hF.2.image_eq.symm ▸ hMap hw)⟩
  change dist ‖g w‖ 1<ε
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hgn.le)]
  dsimp [ρ] at hgt
  linarith [min_le_left (ε/2) (1/2)]

/-- A protected individual collar lifts into the actual normalized
disk map and has a genuine analytic extension at its start. -/
theorem exists_lifted_access {S : Window} {F f : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hF : IsConformalBijection F D (points S))
    (hf : DifferentiableOn ℂ f (halfDisk r)) (hi : InjOn f (halfDisk r))
    (hMap : MapsTo f (halfDisk r) (points S))
    (hLim : ∀ x : ℝ,(x:ℂ)∈ball (0:ℂ) r→∃ y∉points S,Tendsto f (𝓝[H] (x:ℂ)) (𝓝 y)) :
    ∃ s>0,s<r ∧ ∃ G : ℂ→ℂ,
      DifferentiableOn ℂ G (ball (0:ℂ) s) ∧
      EqOn G (invFunOn F D∘f) (halfDisk s) ∧
      (∀ w∈ball (0:ℂ) s,w.im=0→‖G w‖=1) ∧
      MapsTo (invFunOn F D∘f) (halfDisk s) D ∧
      InjOn (invFunOn F D∘f) (halfDisk s) := by
  let g := invFunOn F D∘f
  have hInv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hF
  have hd := hInv.1.comp hf hMap
  have hg : MapsTo g (halfDisk r) D := hInv.2.mapsTo.comp hMap
  have hj : InjOn g (halfDisk r) := hInv.2.injOn.comp hi hMap
  have hNorm := inverse_norm_limit hF hMap hLim
  have hEvent := (hNorm 0 (by simpa using mem_ball_self hr)).eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))
  obtain ⟨ε,hε,hεg⟩ := Metric.mem_nhdsWithin_iff.1 hEvent
  let s := min r ε/2
  have hs : 0<s := by dsimp [s];positivity
  have hsr : s<r := by dsimp [s];linarith [min_le_left r ε]
  have hse : s<ε := by dsimp [s];linarith [min_le_right r ε]
  have hsub : halfDisk s⊆halfDisk r := fun w hw=>⟨hw.1,ball_subset_ball hsr.le hw.2⟩
  have h0 (w : ℂ) (hw : w∈halfDisk s) : g w≠0 :=
    norm_pos_iff.1 ((by norm_num : (0:ℝ)<1/2).trans (hεg ⟨ball_subset_ball hse.le hw.2,hw.1⟩))
  obtain ⟨G,hG,he,hReal⟩ := extension_of_norm_limit hs (hd.mono hsub) h0
    (fun x hx=>hNorm x (ball_subset_ball hsr.le hx))
  exact ⟨s,hs,hsr,G,hG,he,hReal,hg.mono_left hsub,hj.mono hsub⟩

end IGBlueprint.Lib.N27_5CommonAccess

#print axioms IGBlueprint.Lib.N27_5CommonAccess.localCoord_bij
#print axioms IGBlueprint.Lib.N27_5CommonAccess.exists_normalized_extension
#print axioms IGBlueprint.Lib.N27_5CommonAccess.inverse_norm_limit
#print axioms IGBlueprint.Lib.N27_5CommonAccess.exists_lifted_access

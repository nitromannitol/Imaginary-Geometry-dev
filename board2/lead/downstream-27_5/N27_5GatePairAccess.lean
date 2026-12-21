import IGBlueprint.Lib.N27_5OpeningBoundaryRead
import IGBlueprint.Lib.N27_5GateNormalization

/-! At both actual protected launches the Borel normalized inverse
has its true real basepoint (0 or 1). Both pole choices come from
one countable rational list on the same common disk chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical
open QuantumZipper.CA

namespace IGBlueprint.Lib.N27_5GatePairAccess
open N27_5GatePole N27_5GateNormalization N27_5CommonInverseRead N27_5OpeningBoundaryRead
open N27_5PhysicalOpening

/-- The normalized disk coordinate is continuous at every access
which is different from the chosen rational circle pole. -/
theorem diskRead_continuousAt {a : ℝ} {u v ξ : ℂ} (hp : ξ≠cis a) :
    ContinuousAt (diskRead a u v) ξ := by
  have hc : cis a≠0 := exp_ne_zero _
  have hNe : (cis a)⁻¹*ξ≠1 := by
    intro h
    apply hp
    calc
      ξ=cis a*((cis a)⁻¹*ξ) := by rw [←mul_assoc,mul_inv_cancel₀ hc,one_mul]
      _=cis a := by rw [h,mul_one]
  unfold diskRead
  exact (((differentiableAt_cayleyInv hNe).continuousAt.comp (continuous_const.mul continuous_id).continuousAt).sub_const _).div_const _

/-- The analytic normalized access extends to the actual disk-read
value at the Borel access itself. This is the full upper-coordinate
identity with the correct finite real basepoint. -/
theorem normalized_access_base {F g f : ℂ→ℂ} {S : Window} {r a : ℝ} {u v : ℂ}
    (hr : 0<r) (hF : IsConformalBijection F D (points S)) (hg : LeftInvOn g F D)
    (hf : DifferentiableOn ℂ f (halfDisk r)) (hi : InjOn f (halfDisk r))
    (hMap : MapsTo f (halfDisk r) (points S))
    (hLim : ∀ x : ℝ,(x:ℂ)∈ball (0:ℂ) r→∃ y∉points S,Tendsto f (𝓝[H] (x:ℂ)) (𝓝 y))
    (ho : realCoord a u<realCoord a v)
    (hp : accessRead (g∘f) 0≠cis a) :
    ∃ s>0,s<r ∧ ∃ T : ℂ→ℂ,
      DifferentiableOn ℂ T (ball (0:ℂ) s) ∧
      EqOn T (diskRead a u v∘g∘f) (halfDisk s) ∧
      EqOn ((F∘diskChart a u v)∘T) f (halfDisk s) ∧
      MapsTo T (halfDisk s) H ∧ InjOn T (halfDisk s) ∧
      (∀ z∈ball (0:ℂ) s,z.im=0→(T z).im=0) ∧ 0<(deriv T 0).re ∧
      T 0=diskRead a u v (accessRead (g∘f) 0) := by
  obtain ⟨s,hs,hsr,T,hT,hEq,hChart,hTM,hReal,hPos⟩ :=
    normalized_access hr hF hg hf hi hMap hLim ho hp
  obtain ⟨δ,hδ,hδr,A,hA,hAeq,_,hAccess⟩ := protected_accessRead hr hF hg hf hi hMap hLim
  have hNear (t : ℝ) (ht : 0<t) : ∀ᶠ z in 𝓝[H] (0:ℂ),z∈halfDisk t :=
    self_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ ht))
  have hRead : Tendsto (g∘f) (𝓝[H] (0:ℂ)) (𝓝 (accessRead (g∘f) 0)) := by
    rw [hAccess]
    refine (((hA.differentiableAt (ball_mem_nhds _ hδ)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    exact (hNear δ hδ).mono fun z hz=>hAeq hz
  have hL := (diskRead_continuousAt (u:=u) (v:=v) hp).tendsto.comp hRead
  have hTL : Tendsto T (𝓝[H] (0:ℂ)) (𝓝 (diskRead a u v (accessRead (g∘f) 0))) := by
    refine hL.congr' ?_
    exact (hNear s hs).mono fun z hz=>(hEq hz).symm
  haveI : (𝓝[H] (0:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [InteractingSLE.closure_H];simp [QuantumZipper.Hbar])
  have hBase : T 0=diskRead a u v (accessRead (g∘f) 0) := tendsto_nhds_unique
    (((hT.differentiableAt (ball_mem_nhds _ hs)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds) hTL
  have hSub : halfDisk s⊆halfDisk r := fun z hz=>⟨hz.1,ball_subset_ball hsr.le hz.2⟩
  have hTI : InjOn T (halfDisk s) := by
    intro z hz w hw he
    apply hi (hSub hz) (hSub hw)
    rw [←hChart hz,←hChart hw,Function.comp_apply,Function.comp_apply,he]
  exact ⟨s,hs,hsr,T,hT,hEq,hChart,hTM,hTI,hReal,hPos,hBase⟩

/-- The two selected finite accesses have the exact real normalized
coordinates zero and one. -/
theorem diskRead_endpoints {a : ℝ} {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (ho : realCoord a u<realCoord a v) : diskRead a u v u=0 ∧ diskRead a u v v=1 := by
  have hW : (width a u v:ℂ)≠0 := Complex.ofReal_ne_zero.2 (sub_pos.2 ho).ne'
  constructor
  · rw [diskRead,←realCoord_eq hu,sub_self,zero_div]
  · rw [diskRead,←realCoord_eq hv,←Complex.ofReal_sub,show realCoord a v-realCoord a u=width a u v from rfl,div_self hW]

/-- Both transitions at the prescribed ordered pair of protected
physical launches. The chosen rational pole and physical access
pair fix one common normalized chart. -/
structure PairTransition (F g f₁ f₂ : ℂ→ℂ) (r₁ r₂ : ℝ) where
  pole : ℚ
  u : ℂ
  v : ℂ
  access₁ : u=accessRead (g∘f₁) 0
  access₂ : v=accessRead (g∘f₂) 0
  order : realCoord pole u<realCoord pole v
  s₁ : ℝ
  s₂ : ℝ
  small₁ : 0<s₁ ∧ s₁<r₁
  small₂ : 0<s₂ ∧ s₂<r₂
  T₁ : ℂ→ℂ
  T₂ : ℂ→ℂ
  analytic₁ : DifferentiableOn ℂ T₁ (ball (0:ℂ) s₁)
  analytic₂ : DifferentiableOn ℂ T₂ (ball (0:ℂ) s₂)
  map₁ : MapsTo T₁ (halfDisk s₁) H
  map₂ : MapsTo T₂ (halfDisk s₂) H
  inj₁ : InjOn T₁ (halfDisk s₁)
  inj₂ : InjOn T₂ (halfDisk s₂)
  real₁ : ∀ z∈ball (0:ℂ) s₁,z.im=0→(T₁ z).im=0
  real₂ : ∀ z∈ball (0:ℂ) s₂,z.im=0→(T₂ z).im=0
  positive₁ : 0<(deriv T₁ 0).re
  positive₂ : 0<(deriv T₂ 0).re
  base₁ : T₁ 0=0
  base₂ : T₂ 0=1
  read₁ : EqOn T₁ (diskRead pole u v∘g∘f₁) (halfDisk s₁)
  read₂ : EqOn T₂ (diskRead pole u v∘g∘f₂) (halfDisk s₂)
  chart₁ : EqOn ((F∘diskChart pole u v)∘T₁) f₁ (halfDisk s₁)
  chart₂ : EqOn ((F∘diskChart pole u v)∘T₂) f₂ (halfDisk s₂)

/-- Distinct Borel accesses yield an actual rational pole and full
reflected transitions on both starts of the normalized chart. -/
theorem exists_pair_transition {S : Window} {F g f₁ f₂ : ℂ→ℂ} {r₁ r₂ : ℝ}
    (hF : IsConformalBijection F D (points S)) (hg : LeftInvOn g F D)
    (hr₁ : 0<r₁) (hr₂ : 0<r₂) (hf₁ : DifferentiableOn ℂ f₁ (halfDisk r₁)) (hf₂ : DifferentiableOn ℂ f₂ (halfDisk r₂))
    (hi₁ : InjOn f₁ (halfDisk r₁)) (hi₂ : InjOn f₂ (halfDisk r₂))
    (hMap₁ : MapsTo f₁ (halfDisk r₁) (points S)) (hMap₂ : MapsTo f₂ (halfDisk r₂) (points S))
    (hLim₁ : ∀ x : ℝ,(x:ℂ)∈ball (0:ℂ) r₁→∃ y∉points S,Tendsto f₁ (𝓝[H] (x:ℂ)) (𝓝 y))
    (hLim₂ : ∀ x : ℝ,(x:ℂ)∈ball (0:ℂ) r₂→∃ y∉points S,Tendsto f₂ (𝓝[H] (x:ℂ)) (𝓝 y))
    (hu : ‖accessRead (g∘f₁) 0‖=1) (hv : ‖accessRead (g∘f₂) 0‖=1)
    (hNe : accessRead (g∘f₁) 0≠accessRead (g∘f₂) 0) :
    Nonempty (PairTransition F g f₁ f₂ r₁ r₂) := by
  let u := accessRead (g∘f₁) 0
  let v := accessRead (g∘f₂) 0
  obtain ⟨a,ha,hb,ho⟩ := exists_rational_pole hu hv hNe
  have hPole (ξ : ℂ) (h : (cis (a:ℝ))⁻¹*ξ≠1) : ξ≠cis a := by
    intro he;apply h;rw [he,inv_mul_cancel₀ (exp_ne_zero _)]
  obtain ⟨s,hs,hsr,T,hT,hRead,hChart,hM,hI,hR,hP,hB⟩ := normalized_access_base hr₁ hF hg
    hf₁ hi₁ hMap₁ hLim₁ ho (hPole u ha)
  obtain ⟨t,ht,htr,U,hU,hRead',hChart',hM',hI',hR',hP',hB'⟩ := normalized_access_base hr₂ hF hg
    hf₂ hi₂ hMap₂ hLim₂ ho (hPole v hb)
  obtain ⟨h0,h1⟩ := diskRead_endpoints hu hv ho
  exact ⟨⟨a,u,v,rfl,rfl,ho,s,t,⟨hs,hsr⟩,⟨ht,htr⟩,T,U,hT,hU,hM,hM',hI,hI',hR,hR',hP,hP',
    hB.trans h0,hB'.trans h1,hRead,hRead',hChart,hChart'⟩⟩

end IGBlueprint.Lib.N27_5GatePairAccess

#print axioms IGBlueprint.Lib.N27_5GatePairAccess.normalized_access_base
#print axioms IGBlueprint.Lib.N27_5GatePairAccess.diskRead_endpoints
#print axioms IGBlueprint.Lib.N27_5GatePairAccess.exists_pair_transition

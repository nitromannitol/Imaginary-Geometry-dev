import IGBlueprint.Lib.N4_1ReflectionOrientation
import IGBlueprint.Lib.N24_1ProjApprox

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper ConformalImage

/-- A protected real point of any hull has a holomorphic local inverse
on a full disk. Its upper-half portion equals the actual chart inverse. -/
theorem protected_inverse {E : Set ℂ} (hE : IsHPHull E) {k F : ℂ→ℂ}
    (hk : IsMapOut E k) (hFk : ∀ z∈H\E,F (k z)=z)
    {x ρ : ℝ} (hρ : 0<ρ) (hd : Disjoint (ball (x:ℂ) ρ) E) :
    let w₀ := reflectMapOut k (x:ℂ)
    ∃ δ>0,∃ V : ℂ→ℂ,
      DifferentiableOn ℂ V (ball w₀ δ) ∧ V w₀=(x:ℂ) ∧
      EqOn V F (ball w₀ δ∩H) ∧
      ∀ w∈ball w₀ δ,w.im=0→(V w).im=0 := by
  intro w₀
  obtain ⟨G,hGd,hGS,hGconj,hGx,-,hGinj,hGup,hGlo,hGreal⟩ :=
    ConformalImageFull.IsMapOut.exists_reflection_full hE hk hρ hd
  let r := ρ/2
  have hr : 0<r := half_pos hρ
  have hGx_eq : G (x:ℂ)=w₀ := hGx.trans (by rw [←reflectMapOut_of_eq k (by simp)])
  have hGdnz : deriv G (x:ℂ)≠0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hGinj (mem_ball_self hr)
  have hstrict : HasStrictDerivAt G (deriv G (x:ℂ)) (x:ℂ) :=
    (hGd.analyticOnNhd isOpen_ball (x:ℂ) (mem_ball_self hr)).hasStrictDerivAt
  let φ : OpenPartialHomeomorph ℂ ℂ :=
    (hstrict.hasStrictFDerivAt_equiv hGdnz).toOpenPartialHomeomorph G
  let V : ℂ→ℂ := φ.symm
  have hw : w₀∈φ.target := by
    rw [←hGx_eq]
    exact (hstrict.hasStrictFDerivAt_equiv hGdnz).image_mem_toOpenPartialHomeomorph_target
  have hV0 : V w₀=(x:ℂ) := by
    rw [←hGx_eq]
    exact (hstrict.hasStrictFDerivAt_equiv hGdnz).localInverse_apply_image
  have hVc : ContinuousAt V w₀ := φ.continuousAt_symm hw
  have hev : ∀ᶠ w in 𝓝 w₀,w∈φ.target ∧ V w∈ball (x:ℂ) r ∧ deriv G (V w)≠0 := by
    have h1 := φ.open_target.mem_nhds hw
    have h2 : ∀ᶠ w in 𝓝 w₀,V w∈ball (x:ℂ) r :=
      hVc.eventually (by rw [hV0];exact ball_mem_nhds _ hr)
    have h3 : ∀ᶠ w in 𝓝 w₀,deriv G (V w)≠0 := by
      have hne := ((hGd.deriv isOpen_ball).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hr))).eventually_ne hGdnz
      rw [←hV0] at hne
      exact hVc.eventually hne
    filter_upwards [h1,h2,h3] with w h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hGV : ∀ w∈ball w₀ δ,G (V w)=w := fun w hw=>φ.right_inv (hball hw).1
  have hVd : DifferentiableOn ℂ V (ball w₀ δ) := by
    intro w hw
    obtain ⟨hwt,hwb,hwd⟩ := hball hw
    have hG := (hGd.differentiableAt (isOpen_ball.mem_nhds hwb)).hasDerivAt
    exact (φ.hasDerivAt_symm hwt hwd hG).differentiableAt.differentiableWithinAt
  refine ⟨δ,hδ,V,hVd,hV0,?_,?_⟩
  · intro w ⟨hwB,hwH⟩
    have hwb := (hball hwB).2.1
    have hGw := hGV w hwB
    have hp : 0<(V w).im := by
      rcases lt_trichotomy (V w).im 0 with hn|hz|hp
      · have h := hGlo (V w) hwb hn;rw [hGw] at h;linarith [show 0<w.im from hwH]
      · have h := hGreal (V w) hwb hz;rw [hGw] at h;linarith [show 0<w.im from hwH]
      · exact hp
    have hzD : V w∈H\E :=
      ⟨hp,fun hm=>Set.disjoint_left.1 hd (ball_subset_ball (by dsimp [r];linarith) hwb) hm⟩
    have hkEq : k (V w)=w := by rw [←hGS ⟨hwb,hp⟩,hGw]
    rw [←hFk (V w) hzD,hkEq]
  · intro w hw hwi
    have hwb := (hball hw).2.1
    have hGw := hGV w hw
    rcases lt_trichotomy (V w).im 0 with hn|hz|hp
    · have h := hGlo (V w) hwb hn;rw [hGw,hwi] at h;linarith
    · exact hz
    · have h := hGup (V w) hwb hp;rw [hGw,hwi] at h;linarith

/-- Protected real boundary points of a conformal map-out have
distinct images, even when they lie in different real intervals. -/
theorem protected_real_injective {E : Set ℂ} (hE : IsHPHull E) {k F : ℂ→ℂ}
    (hk : IsMapOut E k) (hFk : ∀ z∈H\E,F (k z)=z)
    {x y ρ σ : ℝ} (hρ : 0<ρ) (hσ : 0<σ)
    (hdx : Disjoint (ball (x:ℂ) ρ) E) (hdy : Disjoint (ball (y:ℂ) σ) E)
    (he : reflectMapOut k (x:ℂ)=reflectMapOut k (y:ℂ)) : x=y := by
  obtain ⟨δ,hδ,V,hVd,hV0,hVF,-⟩ := protected_inverse hE hk hFk hρ hdx
  obtain ⟨ε,hε,U,hUd,hU0,hUF,-⟩ := protected_inverse hE hk hFk hσ hdy
  let w := reflectMapOut k (x:ℂ)
  have hwim : w.im=0 :=
    (N4_1.reflectMapOut_protected hE hk hρ hdx).2.2.2.2 _ (mem_ball_self (half_pos hρ)) (by simp)
  haveI hbot : (𝓝[H] w).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]
    exact hwim.ge
  have hVt : Tendsto V (𝓝[H] w) (𝓝 (x:ℂ)) := by
    rw [←hV0]
    exact (hVd.continuousOn.continuousAt (ball_mem_nhds w hδ)).continuousWithinAt
  have hUt : Tendsto U (𝓝[H] w) (𝓝 (y:ℂ)) := by
    rw [show w=reflectMapOut k (y:ℂ) from he,←hU0]
    exact (hUd.continuousOn.continuousAt (ball_mem_nhds _ hε)).continuousWithinAt
  have huv : V=ᶠ[𝓝[H] w] U := by
    have h1 : ∀ᶠ z in 𝓝[H] w,z∈ball w δ ∧ z∈H :=
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hδ)).and self_mem_nhdsWithin
    have h2 : ∀ᶠ z in 𝓝[H] w,z∈ball (reflectMapOut k (y:ℂ)) ε :=
      mem_nhdsWithin_of_mem_nhds (by rw [←he];exact ball_mem_nhds w hε)
    filter_upwards [h1,h2] with z hz hz'
    exact (hVF hz).trans (hUF ⟨hz',hz.2⟩).symm
  exact ofReal_injective (tendsto_nhds_unique (hVt.congr' huv) hUt)

end IGBlueprint.Lib.N25_6

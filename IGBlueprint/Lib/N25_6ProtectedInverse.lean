import IGBlueprint.Lib.N4_1ReflectionOrientation
import IGBlueprint.Lib.N4_6ReflectedInverse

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
  let G:=reflectMapOut k
  let r:=ρ/2
  have hr : 0<r:=half_pos hρ
  obtain ⟨hGd,hGi,_,_,hGr⟩:=N4_1.reflectMapOut_protected hE hk hρ hd
  have hDom : ball (x:ℂ) r∩H⊆H\E := by
    intro z hz
    exact ⟨hz.2,fun h=>Set.disjoint_left.1 hd
      (ball_subset_ball (by dsimp [r];linarith) hz.1) h⟩
  have hGm : MapsTo G (ball (x:ℂ) r∩H) H := by
    intro z hz
    change reflectMapOut k z∈H
    rw [reflectMapOut_of_pos k hz.2]
    exact hk.1.2.mapsTo (hDom hz)
  have hGF (z:ℂ) (hz:z∈ball (x:ℂ) r∩H) : F (G z)=z := by
    change F (reflectMapOut k z)=z
    rw [reflectMapOut_of_pos k hz.2]
    exact hFk z (hDom hz)
  obtain ⟨δ,hδ,V,hVd,hV0,hVe,hVr,_⟩ :=
    N4_6ReflectedInverse.reflected_inverse hr hGd hGr hGm
      (hGi.mono inter_subset_left) hGF
  exact ⟨δ,hδ,V,hVd,hV0,hVe,hVr⟩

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
    rw [show closure H=Hbar from QuantumZipper.CA.Car.closure_H_eq_Hbar]
    exact hwim.ge
  have hVt : Tendsto V (𝓝[H] w) (𝓝 (x:ℂ)) := by
    rw [←hV0]
    exact (hVd.continuousOn.continuousAt (ball_mem_nhds w hδ)).continuousWithinAt
  have hUt : Tendsto U (𝓝[H] w) (𝓝 (y:ℂ)) := by
    have h : ContinuousAt U (reflectMapOut k (y:ℂ)) :=
      hUd.continuousOn.continuousAt (ball_mem_nhds _ hε)
    have h' : ContinuousAt U w := by rw [show w=reflectMapOut k (y:ℂ) from he];exact h
    have hw : U w=(y:ℂ) := by rw [show w=reflectMapOut k (y:ℂ) from he];exact hU0
    rw [←hw]
    exact h'.continuousWithinAt
  have huv : V=ᶠ[𝓝[H] w] U := by
    have h1 : ∀ᶠ z in 𝓝[H] w,z∈ball w δ ∧ z∈H :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hδ)) self_mem_nhdsWithin
    have h2 : ∀ᶠ z in 𝓝[H] w,z∈ball (reflectMapOut k (y:ℂ)) ε :=
      mem_nhdsWithin_of_mem_nhds (by rw [←he];exact ball_mem_nhds w hε)
    filter_upwards [h1,h2] with z hz hz'
    exact (hVF hz).trans (hUF ⟨hz',hz.2⟩).symm
  exact ofReal_injective (tendsto_nhds_unique (hVt.congr' huv) hUt)

end IGBlueprint.Lib.N25_6

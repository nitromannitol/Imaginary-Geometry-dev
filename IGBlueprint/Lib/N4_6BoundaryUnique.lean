import IGBlueprint.Lib.N4_6CommonRotation
import IGBlueprint.Lib.N4_6ActualRotation
import InteractingSLE.Foundations.Loewner.Capacity

/-! Two regular accesses to the same boundary value of a conformal disk map
land at the same physical point. The proof uses arbitrarily small image
collars and injectivity of the disk coordinate inside the domain. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function

namespace IGBlueprint.Lib.N4_6BoundaryUnique

open SupercriticalConformalCovariance InteractingSLE IGBlueprint.Lib.N4_6RoundCollar
open IGBlueprint.Lib.N4_6ActualRotation
open QuantumZipper (Hbar)
open QuantumZipper.CA (cayleyInv)

/-- The image collar can be obtained inside any physical neighborhood of the
point landed at by a continuous regular access. -/
theorem access_image_near {U : Set ℂ} (hU : IsOpen U) {ψ F : ℂ → ℂ}
    (hψ : IsConformalBijection ψ U (ball 0 1)) {r : ℝ} (hr : 0 < r)
    (hFc : ContinuousOn F (ball (0 : ℂ) r ∩ Hbar))
    (hFd : DifferentiableOn ℂ F (ball (0 : ℂ) r ∩ QuantumZipper.H))
    (hFm : MapsTo F (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    (hFb : ∀ p : ℝ, (p : ℂ) ∈ ball (0 : ℂ) r → F p ∉ U)
    {g : ℂ} (hlim : Tendsto (ψ ∘ F) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 g))
    {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, δ < r ∧ (∀ z ∈ ball (0 : ℂ) δ ∩ QuantumZipper.H, dist (F z) (F 0) < e) ∧
      ∃ β : ℂ, ‖β‖ = 1 ∧ β*g = -1 ∧ ∃ ε > 0,
        ball (0 : ℂ) ε ∩ QuantumZipper.H ⊆ (fun z => cayleyInv (β*ψ (F z))) '' (ball (0 : ℂ) δ ∩ QuantumZipper.H) := by
  have hc0 := hFc 0 ⟨mem_ball_self hr,by simp [Hbar]⟩
  obtain ⟨d,hd,hdF⟩ := Metric.continuousWithinAt_iff.1 hc0 e he
  let R := min r d / 2
  have hR : 0 < R := div_pos (lt_min hr hd) (by norm_num)
  have hRr : R < r := by dsimp [R]; linarith [min_le_left r d]
  have hRd : R < d := by dsimp [R]; linarith [min_le_right r d]
  have hsub : ball (0 : ℂ) R ∩ QuantumZipper.H ⊆ ball (0 : ℂ) r ∩ QuantumZipper.H := inter_subset_inter (ball_subset_ball hRr.le) subset_rfl
  have hb (p : ℝ) (hp : (p : ℂ) ∈ ball (0 : ℂ) R) : ∃ y ∉ U, Tendsto F (𝓝[QuantumZipper.H] (p : ℂ)) (𝓝 y) := by
    have hp' := ball_subset_ball hRr.le hp
    refine ⟨F p,hFb p hp',?_⟩
    have hwithin : ∀ᶠ z in 𝓝[QuantumZipper.H] (p : ℂ), z ∈ ball (0 : ℂ) r ∩ Hbar := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp'),self_mem_nhdsWithin] with z hz hzH
      exact ⟨hz,le_of_lt (show 0 < z.im from hzH)⟩
    exact (hFc p ⟨hp',by simp [Hbar]⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hwithin))
  obtain ⟨δ,hδ,hδR,G,hG,hEq,hreal,hlim',β,hβ,hβG,-,ε,hε,hεsub⟩ :=
    round_collar hU hψ hR (hFd.mono hsub) (hFm.mono hsub subset_rfl) hb
  have hcl : (0 : ℂ) ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; simp [Hbar]
  haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hGg : G 0 = g := tendsto_nhds_unique hlim' hlim
  rw [hGg] at hβG
  refine ⟨δ,hδ,hδR.trans hRr,?_,β,hβ,hβG,ε,hε,hεsub⟩
  intro z hz
  exact hdF ⟨ball_subset_ball (hδR.trans hRr).le hz.1,le_of_lt (show 0 < z.im from hz.2)⟩
    (ball_subset_ball (hδR.trans hRd).le hz.1)

/-- Equal disk-map limits along two regular accesses force equal physical
boundary landings. -/
theorem physical_value_eq {U : Set ℂ} (hU : IsOpen U) {ψ F G : ℂ → ℂ}
    (hψ : IsConformalBijection ψ U (ball 0 1)) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hFc : ContinuousOn F (ball (0 : ℂ) r ∩ Hbar)) (hGc : ContinuousOn G (ball (0 : ℂ) R ∩ Hbar))
    (hFd : DifferentiableOn ℂ F (ball (0 : ℂ) r ∩ QuantumZipper.H)) (hGd : DifferentiableOn ℂ G (ball (0 : ℂ) R ∩ QuantumZipper.H))
    (hFm : MapsTo F (ball (0 : ℂ) r ∩ QuantumZipper.H) U) (hGm : MapsTo G (ball (0 : ℂ) R ∩ QuantumZipper.H) U)
    (hFb : ∀ p : ℝ, (p : ℂ) ∈ ball (0 : ℂ) r → F p ∉ U)
    (hGb : ∀ p : ℝ, (p : ℂ) ∈ ball (0 : ℂ) R → G p ∉ U)
    {g : ℂ} (hF0 : Tendsto (ψ ∘ F) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 g))
    (hG0 : Tendsto (ψ ∘ G) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 g)) : F 0 = G 0 := by
  by_contra he
  let e := dist (F 0) (G 0) / 3
  have hep : 0 < e := div_pos (dist_pos.2 he) (by norm_num)
  obtain ⟨δ,hδ,hδr,hFnear,β,hβ,hβg,ε,hε,hεsub⟩ := access_image_near hU hψ hr hFc hFd hFm hFb hF0 hep
  obtain ⟨D,hD,hDR,hGnear,β',hβ',hβ'g,E,hE,hEsub⟩ := access_image_near hU hψ hR hGc hGd hGm hGb hG0 hep
  have hgn : g ≠ 0 := by intro h; simp [h] at hβg
  have hβeq : β = β' := mul_right_cancel₀ hgn (hβg.trans hβ'g.symm)
  subst β'
  let u := min ε E / 2
  have hu : 0 < u := div_pos (lt_min hε hE) (by norm_num)
  let z := (u : ℂ)*I
  have hzH : z ∈ QuantumZipper.H := by change 0 < z.im; simp [z,hu]
  have hzN : ‖z‖ = u := by dsimp [z]; rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hu]
  have hze : z ∈ ball (0 : ℂ) ε ∩ QuantumZipper.H := ⟨mem_ball_zero_iff.2 (by rw [hzN]; dsimp [u]; linarith [min_le_left ε E]),hzH⟩
  have hzE : z ∈ ball (0 : ℂ) E ∩ QuantumZipper.H := ⟨mem_ball_zero_iff.2 (by rw [hzN]; dsimp [u]; linarith [min_le_right ε E]),hzH⟩
  obtain ⟨w,hw,hwe⟩ := hεsub hze
  obtain ⟨w',hw',hwe'⟩ := hEsub hzE
  have hwU := hFm ⟨ball_subset_ball hδr.le hw.1,hw.2⟩
  have hwU' := hGm ⟨ball_subset_ball hDR.le hw'.1,hw'.2⟩
  have hψnorm (v : ℂ) (hv : v ∈ U) : β*ψ v ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,hβ,one_mul]
    exact mem_ball_zero_iff.1 (hψ.2.mapsTo hv)
  have hEq := isConformalBijection_cayleyInv.2.injOn (hψnorm _ hwU) (hψnorm _ hwU') (hwe.trans hwe'.symm)
  have hβn : β ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ]; norm_num)
  have hphys := hψ.2.injOn hwU hwU' (mul_left_cancel₀ hβn hEq)
  have hdist := dist_triangle (F 0) (F w) (G 0)
  rw [dist_comm (F 0) (F w),hphys] at hdist
  have h1 := hFnear w hw
  have h2 := hGnear w' hw'
  rw [hphys] at h1
  dsimp [e] at h1 h2 hep
  linarith

end IGBlueprint.Lib.N4_6BoundaryUnique

import IGBlueprint.Lib.N25_6LowStripLog

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper ConformalImage

/-- The pre- and post-cap target branches give the exact normalized
divided-difference logarithm throughout the surviving cap. -/
theorem post_cap_log_difference {E : Set ℂ} (hE : IsHPHull E) {k F : ℂ→ℂ}
    (hk : IsMapOut E k) (hF : ContinuousOn F H)
    (hFD : MapsTo F H (H\E)) (hFk : ∀ z∈H\E,F (k z)=z)
    (hkF : ∀ w∈H,k (F w)=w)
    {C U : Set ℂ} (hUc : IsConnected U) (hUH : U⊆H)
    (hFace : ∀ w∈H,F w∈C↔w∈U)
    {a : ℂ} (ha : a∈H\E) (haC : a∉closure C)
    {L P Q : ℂ→ℂ}
    (hL : ContinuousOn L (H\E)) (hLe : ∀ z∈H\E,Complex.exp (L z)=dslope k a z)
    (hP : ContinuousOn P (closure U)) (hPe : ∀ z∈closure U,Complex.exp (P z)=I*(z-k a))
    (hQ : ContinuousOn Q (closure C)) (hQe : ∀ z∈closure C,Complex.exp (Q z)=I*(z-a))
    {z₀ : ℂ} (hz₀ : z₀∈C∩(H\E))
    (hAnchor : L z₀=P (k z₀)-Q z₀) :
    EqOn L (fun z=>P (k z)-Q z) (C∩(H\E)) := by
  have hImage : F '' U=C∩(H\E) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(hFace w (hUH hw)).2 hw,hFD (hUH hw)⟩
    · intro hz
      exact ⟨k z,(hFace (k z) (hk.1.2.mapsTo hz.2)).1 (by rw [hFk z hz.2];exact hz.1),hFk z hz.2⟩
  have hconn : IsPreconnected (C∩(H\E)) := by
    rw [←hImage]
    exact hUc.isPreconnected.image _ (hF.mono hUH)
  have hkU : MapsTo k (C∩(H\E)) U := fun z hz=>
    (hFace (k z) (hk.1.2.mapsTo hz.2)).1 (by rw [hFk z hz.2];exact hz.1)
  let f (z : ℂ) := I*(k z-k a)
  let g (z : ℂ) := I*(z-a)
  have hratio (z : ℂ) : f z/g z=(k z-k a)/(z-a) := by
    dsimp [f,g];rw [mul_div_mul_left _ _ Complex.I_ne_zero]
  exact log_difference_of_anchor hconn hz₀ (hL.mono inter_subset_right)
    (hP.comp (hk.1.1.continuousOn.mono inter_subset_right) (fun z hz=>subset_closure (hkU hz)))
    (hQ.mono (inter_subset_left.trans subset_closure))
    (fun z hz=>by
      rw [hLe z hz.2,hratio,dslope_of_ne _ (fun he=>haC (by rw [←he];exact subset_closure hz.1)),slope_def_field])
    (fun z hz=>hPe (k z) (subset_closure (hkU hz)))
    (fun z hz=>hQe z (subset_closure hz.1)) hAnchor

/-- The logarithm of the lower target needs no cap continuation. Together
with the matched numerator this yields the exact compact projection
cancellation on the full surviving outer cap. -/
theorem target_diff_on_residual_cap {E : Set ℂ} {k : ℂ→ℂ} {C U : Set ℂ} {a : ℂ}
    (ha : a∈H) (haC : a∉closure C) (ha' : k a∈H) (haU : k a∉closure U)
    (hkU : MapsTo k (C∩(H\E)) U)
    (hCH : C⊆H) (hUH : U⊆H)
    {L₁ L₂ P Q : ℂ→ℂ} {d : ℂ→ℝ} {u b : ℝ}
    (h₁ : EqOn L₁ (fun z=>P (k z)-Q z) (C∩(H\E)))
    (h₂ : EqOn L₂ (fun z=>lowerTargetLog (k a) (k z)-lowerTargetLog a z) (H\E))
    (hP : ∀ z∈closure U,Complex.exp (P z)=I*(z-k a))
    (hQ : ∀ z∈closure C,Complex.exp (Q z)=I*(z-a))
    (hd : ∀ z∈H\E,d z=u*((L₁ z).im+(L₂ z).im)+b*((L₁ z).re-(L₂ z).re)) :
    EqOn (fun z=>tubeTargetDiff u b a Q z+d z)
      (fun z=>tubeTargetDiff u b (k a) P (k z)) (C∩(H\E)) := by
  have hnorm {V : Set ℂ} {a : ℂ} {Q : ℂ→ℂ} (ha : a∈H)
      (haV : a∉closure V) (hVH : V⊆H)
      (hQ : ∀ z∈closure V,Complex.exp (Q z)=I*(z-a)) (z : ℂ) (hz : z∈V) :
      Real.log (‖z-a‖/‖z-star a‖)=(Q z).re-(lowerTargetLog a z).re := by
    have hza : z-a≠0 := sub_ne_zero.2 fun he=>haV (he ▸ subset_closure hz)
    have hzst : z-star a≠0 := by
      intro h
      have he := congrArg Complex.im h
      simp at he
      linarith [show 0<z.im from hVH hz,show 0<a.im from ha]
    have hre := congrArg norm (hQ z (subset_closure hz))
    rw [Complex.norm_exp,norm_mul,Complex.norm_I,one_mul] at hre
    have hQre := congrArg Real.log hre
    rw [Real.log_exp] at hQre
    have hMre : (lowerTargetLog a z).re=Real.log ‖z-star a‖ := by
      simp [lowerTargetLog,Complex.log_re,norm_mul]
    rw [Real.log_div (norm_ne_zero_iff.2 hza) (norm_ne_zero_iff.2 hzst),hQre,hMre]
  intro z hz
  dsimp only
  rw [hd z hz.2,h₁ hz,h₂ hz.2]
  unfold tubeTargetDiff
  rw [hnorm ha haC hCH hQ z hz.1,hnorm ha' haU hUH hP (k z) (hkU hz)]
  simp only [Complex.sub_im,Complex.sub_re]
  ring

end IGBlueprint.Lib.N25_6

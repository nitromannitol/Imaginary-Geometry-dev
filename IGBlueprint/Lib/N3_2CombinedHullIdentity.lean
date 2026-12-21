import IGBlueprint.Lib.N3_2CombinedComplexFlow
import InteractingSLE.Spec.Zhan.TargetChangeProcessPullHull

set_option autoImplicit false
noncomputable section
open Set Complex
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- The positive real-coefficient normalization is a bijection on
the upper half-plane, at every surviving time. -/
theorem combined_retarget_bijOn {α β O : ℝ} (hα : 0<α) :
    BijOn (fun z : ℂ=>(β:ℂ)+(α:ℂ)/((O:ℂ)-z)) H H := by
  let M (z : ℂ) := (β:ℂ)+(α:ℂ)/((O:ℂ)-z)
  have hPole (z : ℂ) (hz : z∈H) : (O:ℂ)-z≠0 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    exact (show 0<z.im from hz).ne' hi
  have hαc : (α:ℂ)≠0 := by exact_mod_cast hα.ne'
  refine ⟨fun z hz=>combined_retarget_im hα hz,?_,?_⟩
  · intro z hz w hw he
    change M z=M w at he
    dsimp [M] at he
    have hh : (α:ℂ)/((O:ℂ)-z)=(α:ℂ)/((O:ℂ)-w) := add_left_cancel he
    field_simp [hPole z hz,hPole w hw] at hh
    have hsub : (O:ℂ)-w=(O:ℂ)-z := mul_left_cancel₀ hαc hh
    linear_combination hsub
  · intro w hw
    have hw' : 0<w.im := hw
    have hne : w-(β:ℂ)≠0 := by
      intro he
      have hi := congrArg Complex.im he
      simp at hi
      linarith
    refine ⟨(O:ℂ)-(α:ℂ)/(w-β),?_,?_⟩
    · show 0<((O:ℂ)-(α:ℂ)/(w-β)).im
      simp only [sub_im,ofReal_im,zero_sub,div_im,ofReal_re,sub_zero]
      have hn := Complex.normSq_pos.2 hne
      have he : -(0*(w-(β:ℂ)).re/Complex.normSq (w-β)-α*w.im/Complex.normSq (w-β)) =
          α*w.im/Complex.normSq (w-β) := by ring
      rw [he]
      positivity
    · change (β:ℂ)+(α:ℂ)/((O:ℂ)-((O:ℂ)-(α:ℂ)/(w-β)))=w
      rw [sub_sub_cancel]
      field_simp [hne,hαc]
      ring

/-- Exact hull identification follows from the surviving-point flow
identity and surjectivity of the two genuine mapping-out charts.
The equality simultaneously proves the converse survival criterion. -/
theorem combined_hull_of_forward_identity {U D : ℝ→ℝ} {s r : ℝ}
    (hU : Continuous U) (hD : Continuous D) (hD0 : D 0=0)
    (hs : 0≤s) (hr : 0≤r) {M₀ M₁ : ℂ→ℂ} (hM₀ : BijOn M₀ H H) (hM₁ : BijOn M₁ H H)
    (hFlow : ∀ z∈H\fwdHull U s,M₀ z∈H\fwdHull D r ∧
      fwdMap D r (M₀ z)+(D r:ℂ)=M₁ (fwdMap U s z+(U s:ℂ))) :
    fwdHull D r=M₀ '' fwdHull U s := by
  have hUmap := isMapOut_fwdMap_gen hU hs
  have hDmap := isMapOut_fwdMap hD hD0 hr
  have hSurv : ∀ w∈H\fwdHull D r,∃ z∈H\fwdHull U s,M₀ z=w := by
    intro w hw
    have hTarget := hDmap.1.2.mapsTo hw
    obtain ⟨ζ,hζ,hζeq⟩ := hM₁.surjOn hTarget
    obtain ⟨z,hz,hzeq⟩ := hUmap.1.2.surjOn hζ
    obtain ⟨hMz,hMzeq⟩ := hFlow z hz
    refine ⟨z,hz,hDmap.1.2.injOn hMz hw ?_⟩
    simp only at hzeq ⊢
    rw [hMzeq,hzeq,hζeq]
  ext w
  constructor
  · intro hw
    obtain ⟨z,hz,he⟩ := hM₀.surjOn hw.1
    refine ⟨z,?_,he⟩
    by_contra hn
    apply (hFlow z ⟨hz,hn⟩).1.2
    rwa [he]
  · rintro ⟨z,hz,rfl⟩
    by_contra hn
    obtain ⟨u,hu,he⟩ := hSurv (M₀ z) ⟨hM₀.mapsTo hz.1,hn⟩
    apply hu.2
    rwa [hM₀.injOn hu.1 hz.1 he]

end IGBlueprint.Lib.N3_2

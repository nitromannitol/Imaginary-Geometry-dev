import IGBlueprint.Lib.N4_6ActualRotation

/-! From the common boundary value of a normalized disk map we obtain a
half-plane coordinate whose opening is zero. A further unit rotation chooses
the pole before translating the opening back to zero. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function

namespace IGBlueprint.Lib.N4_6ReceiveCoord

open SupercriticalConformalCovariance InteractingSLE
open QuantumZipper (H)
open QuantumZipper.CA (cayleyInv)

/-- The normalized common physical receiving coordinate with an adjustable
pole on the disk's boundary. -/
def receiveCoord (β γ : ℂ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  cayleyInv (γ*(β*ψ z)) - cayleyInv (-γ)

/-- Rotation of a disk conformal coordinate by a unit complex number is
conformal and onto the same disk. -/
theorem disk_rotate {U : Set ℂ} {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball (0 : ℂ) 1))
    {β : ℂ} (hβ : ‖β‖ = 1) : IsConformalBijection (fun z => β*ψ z) U (ball (0 : ℂ) 1) := by
  have hn : β ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ]; norm_num)
  refine ⟨hψ.1.const_mul _,?_,?_,?_⟩
  · intro z hz
    rw [mem_ball_zero_iff,norm_mul,hβ,one_mul]
    exact mem_ball_zero_iff.1 (hψ.2.mapsTo hz)
  · intro z hz w hw he
    exact hψ.2.injOn hz hw (mul_left_cancel₀ hn he)
  · intro z hz
    have hz' : β⁻¹*z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_mul,norm_inv,hβ,inv_one,one_mul]
      exact mem_ball_zero_iff.1 hz
    obtain ⟨w,hw,he⟩ := hψ.2.surjOn hz'
    refine ⟨w,hw,?_⟩
    change β*ψ w = z
    rw [he,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

/-- Subtracting a real constant from the standard Cayley chart keeps a
conformal bijection to the half-plane. -/
theorem receiveCoord_conformal {U : Set ℂ} {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball (0 : ℂ) 1))
    {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) : IsConformalBijection (receiveCoord β γ ψ) U H := by
  have h := isConformalBijection_comp isConformalBijection_cayleyInv (disk_rotate (disk_rotate hψ hβ) hγ)
  let d := cayleyInv (-γ)
  have hd : d.im = 0 := by
    dsimp [d]
    rw [QuantumZipper.CA.im_cayleyInv,norm_neg,hγ]
    norm_num
  refine ⟨h.1.sub_const d,?_,?_,?_⟩
  · intro z hz
    have he := h.2.mapsTo hz
    change 0 < (cayleyInv (γ*(β*ψ z))).im at he
    change 0 < (cayleyInv (γ*(β*ψ z))-d).im
    rw [sub_im,hd,sub_zero]
    exact he
  · intro z hz w hw he
    exact h.2.injOn hz hw (sub_left_inj.1 he)
  · intro z hz
    have hz' : z+d ∈ H := by change 0 < (z+d).im; rw [add_im,hd,add_zero]; exact hz
    obtain ⟨w,hw,he⟩ := h.2.surjOn hz'
    refine ⟨w,hw,?_⟩
    change cayleyInv (γ*(β*ψ w))-d = z
    change cayleyInv (γ*(β*ψ w)) = z+d at he
    rw [he,add_sub_cancel_right]

/-- A common disk opening value becomes zero for every admissible pole
choice. The post-stop access only needs a boundary limit. -/
theorem receiveCoord_tendsto {α : Type*} {L : Filter α} {f : α → ℂ} {ψ : ℂ → ℂ} {g β γ : ℂ}
    (hlim : Tendsto (ψ ∘ f) L (𝓝 g)) (hβ : β*g = -1) (hγ : -γ ≠ 1) :
    Tendsto (receiveCoord β γ ψ ∘ f) L (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x := γ)).mul ((tendsto_const_nhds (x := β)).mul hlim)
  rw [hβ,mul_neg_one] at h1
  have h2 := (QuantumZipper.CA.differentiableAt_cayleyInv hγ).continuousAt.tendsto.comp h1
  have h3 := h2.sub_const (cayleyInv (-γ))
  rw [sub_self] at h3
  exact h3

end IGBlueprint.Lib.N4_6ReceiveCoord

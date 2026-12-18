import IGBlueprint.Lib.N4_6ReceiveCoord
import IGBlueprint.Lib.N4_6PrefixInverse

/-! The inverse of the normalized adjustable-pole receiving coordinate is
an explicit composition with the normalized disk inverse. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function MeasureTheory

namespace IGBlueprint.Lib.N4_6ReceiveInverse

open InteractingSLE SupercriticalConformalCovariance IGBlueprint.Lib.N4_6ReceiveCoord
open QuantumZipper (H)
open QuantumZipper.CA

/-- Recover a physical point from its normalized half-plane coordinate. -/
def receiveInverse (β γ : ℂ) (Ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Ψ (β⁻¹*(γ⁻¹*cayley (z+cayleyInv (-γ))))

theorem receiveInverse_conformal {U : Set ℂ} {Ψ : ℂ → ℂ}
    (hΨ : IsConformalBijection Ψ (ball (0 : ℂ) 1) U)
    {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) :
    IsConformalBijection (receiveInverse β γ Ψ) H U := by
  let d := cayleyInv (-γ)
  have hd : d.im = 0 := by dsimp [d]; rw [im_cayleyInv,norm_neg,hγ]; norm_num
  have hT : IsConformalBijection (fun z : ℂ => z+d) H H := by
    refine ⟨differentiableOn_id.add_const d,?_,?_,?_⟩
    · intro z hz
      change 0 < (z+d).im
      rw [add_im,hd,add_zero]
      exact hz
    · intro z hz w hw he
      exact add_right_cancel he
    · intro z hz
      refine ⟨z-d,?_,sub_add_cancel _ _⟩
      change 0 < (z-d).im
      rw [sub_im,hd,sub_zero]
      exact hz
  have hcay : IsConformalBijection cayley H (ball (0 : ℂ) 1) :=
    ⟨differentiableOn_cayley_Hbar.mono QuantumZipper.H_subset_Hbar,bijOn_cayley_H⟩
  have hQ := isConformalBijection_comp hcay hT
  have hRn (u : ℂ) (hu : ‖u‖ = 1) : IsConformalBijection (fun z : ℂ => u*z) (ball 0 1) (ball 0 1) :=
    disk_rotate ⟨differentiableOn_id,bijOn_id _⟩ hu
  have hγ' : ‖γ⁻¹‖ = 1 := by rw [norm_inv,hγ,inv_one]
  have hβ' : ‖β⁻¹‖ = 1 := by rw [norm_inv,hβ,inv_one]
  exact isConformalBijection_comp hΨ
    (isConformalBijection_comp (hRn _ hβ') (isConformalBijection_comp (hRn _ hγ') hQ))

/-- The physical inverse is the inverse of the normalized coordinate on
the whole receiving domain. -/
theorem receiveInverse_receiveCoord {U : Set ℂ} {ψ Ψ : ℂ → ℂ}
    (hψ : IsConformalBijection ψ U (ball 0 1))
    (he : ∀ z ∈ U, Ψ (ψ z) = z) {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1)
    {z : ℂ} (hz : z ∈ U) : receiveInverse β γ Ψ (receiveCoord β γ ψ z) = z := by
  have hβn : β ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ]; norm_num)
  have hγn : γ ≠ 0 := norm_ne_zero_iff.1 (by rw [hγ]; norm_num)
  have hball := (disk_rotate (disk_rotate hψ hβ) hγ).2.mapsTo hz
  have hn : γ*(β*ψ z) ≠ 1 := by
    intro he'
    change γ*(β*ψ z) ∈ ball (0 : ℂ) 1 at hball
    rw [he',mem_ball_zero_iff,norm_one] at hball
    exact (lt_irrefl _ hball)
  unfold receiveInverse receiveCoord
  rw [sub_add_cancel,cayley_cayleyInv hn,← mul_assoc γ⁻¹,inv_mul_cancel₀ hγn,one_mul,
    ← mul_assoc β⁻¹,inv_mul_cancel₀ hβn,one_mul]
  exact he z hz

/-- Inverse evaluation is Borel for Borel disk-inverse and rotation
parameters. -/
theorem measurable_receiveInverse {Ω : Type*} [MeasurableSpace Ω] {Ψ : Ω → ℂ → ℂ}
    (hΨ : Measurable fun p : Ω × ℂ => Ψ p.1 p.2)
    {β γ : Ω → ℂ} (hβ : Measurable β) (hγ : Measurable γ) :
    Measurable fun p : Ω × ℂ => receiveInverse (β p.1) (γ p.1) (Ψ p.1) p.2 := by
  have hmC : Measurable cayley := by unfold cayley; fun_prop
  have hmI : Measurable cayleyInv := by unfold cayleyInv; fun_prop
  exact hΨ.comp (measurable_fst.prodMk (((hβ.comp measurable_fst).inv).mul
    (((hγ.comp measurable_fst).inv).mul (hmC.comp (measurable_snd.add
      (hmI.comp ((hγ.comp measurable_fst).neg)))))))

end IGBlueprint.Lib.N4_6ReceiveInverse

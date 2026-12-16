import InteractingSLE.Foundations.Loewner.HullKernel
import QuantumZipper.Proofs.Complex.BasicsCayley

/-!
# Conformal self-maps of `H` fixing infinity

A standard textbook fact used to compare charts in step 1 of node 1.1: a conformal bijection of the
upper half space `H` onto itself that tends to infinity at infinity is `z ↦ a z + b` with `a > 0`
real and `b` real (`affine_of_aut_H`).

Proof: normalize so that `i` is fixed, conjugate by the Cayley map to a disc map fixing `0`, apply
the Schwarz lemma to it and its inverse (Leo's `isConformalBijection_invFunOn`) and the equality
case (`Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`) to get a rotation, and read the
rotation angle at the boundary point `1`, the image of infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex Bornology
open QuantumZipper (H Hbar)
open QuantumZipper.CA (cayley cayleyInv)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N1_1

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- A disc self-map fixing `0` with a left inverse of the same kind is a rotation. -/
theorem rot_of_disc {Θ Ψ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ (ball 0 1))
    (hΘm : MapsTo Θ (ball 0 1) (ball 0 1)) (hΘ0 : Θ 0 = 0)
    (hΨ : DifferentiableOn ℂ Ψ (ball 0 1)) (hΨm : MapsTo Ψ (ball 0 1) (ball 0 1)) (hΨ0 : Ψ 0 = 0)
    (hinv : ∀ w ∈ ball (0 : ℂ) 1, Ψ (Θ w) = w) :
    ∃ l : ℂ, ∀ w ∈ ball (0 : ℂ) 1, Θ w = l * w := by
  have hΘc : MapsTo Θ (ball 0 1) (closedBall 0 1) := fun w hw => ball_subset_closedBall (hΘm hw)
  have hΨc : MapsTo Ψ (ball 0 1) (closedBall 0 1) := fun w hw => ball_subset_closedBall (hΨm hw)
  have hle : ∀ w ∈ ball (0 : ℂ) 1, ‖Θ w‖ ≤ ‖w‖ := fun w hw =>
    Complex.norm_le_norm_of_mapsTo_ball hΘ hΘc hΘ0 (mem_ball_zero_iff.1 hw)
  have hle' : ∀ w ∈ ball (0 : ℂ) 1, ‖Ψ w‖ ≤ ‖w‖ := fun w hw =>
    Complex.norm_le_norm_of_mapsTo_ball hΨ hΨc hΨ0 (mem_ball_zero_iff.1 hw)
  have heq : ∀ w ∈ ball (0 : ℂ) 1, ‖Θ w‖ = ‖w‖ := fun w hw => by
    refine le_antisymm (hle w hw) ?_
    have := hle' (Θ w) (hΘm hw)
    rwa [hinv w hw] at this
  have hz₀ : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hslope : ‖dslope Θ 0 (1 / 2)‖ = 1 / 1 := by
    rw [dslope_of_ne _ (by norm_num), slope_def_module, norm_smul, norm_inv, sub_zero, hΘ0,
      sub_zero, heq _ hz₀]
    have : ‖(1 / 2 : ℂ)‖ ≠ 0 := by norm_num
    field_simp
  have hmaps : MapsTo Θ (ball 0 1) (closedBall (Θ 0) 1) := by rw [hΘ0]; exact hΘc
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hΘ hmaps hz₀ hslope
  refine ⟨dslope Θ 0 (1 / 2), fun w hw => ?_⟩
  rw [haff hw]
  simp [hΘ0, mul_comm]

theorem tendsto_affine_cobounded {u v : ℝ} (hv : 0 < v) :
    Tendsto (fun w : ℂ => (w - u) / v) (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hlow : Tendsto (fun w : ℂ => (‖w‖ - |u|) / v) (cobounded ℂ) atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop).atTop_div_const hv
  refine tendsto_atTop_mono (fun w => ?_) hlow
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
  gcongr
  have := norm_sub_norm_le w (u : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  linarith

/-- **Conformal self-maps of `H` fixing infinity are affine.** -/
theorem affine_of_aut_H {θ : ℂ → ℂ} (hθ : IsConformalBijection θ H H)
    (hinf : Tendsto θ (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z ∈ H, θ z = a * z + b := by
  have hI : (I : ℂ) ∈ H := by show (0 : ℝ) < I.im; simp
  set w₀ := θ I with hw₀def
  have hw₀ : w₀ ∈ H := hθ.2.mapsTo hI
  set u := w₀.re
  set v := w₀.im
  have hv : 0 < v := hw₀
  -- the normalized map
  set θ₁ : ℂ → ℂ := fun z => (θ z - u) / v with hθ₁
  have hvne : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have him : ∀ w : ℂ, ((w - u) / v).im = w.im / v := fun w => by
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hθ₁d : DifferentiableOn ℂ θ₁ H :=
    (hθ.1.sub (differentiableOn_const _)).div_const _
  have hθ₁m : MapsTo θ₁ H H := fun z hz => by
    show (0 : ℝ) < ((θ z - u) / v).im
    rw [him]
    exact div_pos (hθ.2.mapsTo hz) hv
  have hθ₁i : InjOn θ₁ H := fun z hz z' hz' h => by
    apply hθ.2.injOn hz hz'
    have h2 : θ z - u = θ z' - u := (div_left_inj' hvne).1 h
    exact sub_left_injective h2
  have hθ₁s : SurjOn θ₁ H H := fun y hy => by
    have hy' : y * v + u ∈ H := by
      show (0 : ℝ) < (y * v + u).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
        add_zero]
      have := mul_pos (show (0 : ℝ) < y.im from hy) hv
      linarith
    obtain ⟨z, hz, hzy⟩ := hθ.2.surjOn hy'
    refine ⟨z, hz, ?_⟩
    show (θ z - u) / v = y
    rw [hzy]
    field_simp
    ring
  have hθ₁b : IsConformalBijection θ₁ H H := ⟨hθ₁d, hθ₁m, hθ₁i, hθ₁s⟩
  have hθ₁I : θ₁ I = I := by
    show (w₀ - u) / v = I
    rw [div_eq_iff hvne]
    apply Complex.ext <;> simp [u, v]
  -- its inverse
  set θ₂ := Function.invFunOn θ₁ H
  have hθ₂b : IsConformalBijection θ₂ H H :=
    InteractingSLE.isConformalBijection_invFunOn isOpen_H hθ₁b
  have hθ₂θ₁ : ∀ z ∈ H, θ₂ (θ₁ z) = z := fun z hz => hθ₁i.leftInvOn_invFunOn hz
  have hθ₂I : θ₂ I = I := by
    have := hθ₂θ₁ I hI
    rwa [hθ₁I] at this
  -- disc maps
  have hball_ne : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 1 := fun w hw h => by
    rw [h, mem_ball_zero_iff, norm_one] at hw
    exact lt_irrefl _ hw
  have hIne : ∀ z ∈ H, z + I ≠ 0 := fun z hz =>
    QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
  have hdisc : ∀ φ : ℂ → ℂ, IsConformalBijection φ H H →
      DifferentiableOn ℂ (fun w => cayley (φ (cayleyInv w))) (ball 0 1) ∧
      MapsTo (fun w => cayley (φ (cayleyInv w))) (ball 0 1) (ball 0 1) := by
    intro φ hφ
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have h1 := QuantumZipper.CA.differentiableAt_cayleyInv (hball_ne w hw)
      have hm : cayleyInv w ∈ H := QuantumZipper.CA.cayleyInv_mem_H hw
      have h2 : DifferentiableAt ℂ φ (cayleyInv w) :=
        hφ.1.differentiableAt (isOpen_H.mem_nhds hm)
      have h3 := QuantumZipper.CA.differentiableAt_cayley (hIne _ (hφ.2.mapsTo hm))
      exact (h3.comp w (h2.comp w h1)).differentiableWithinAt
    · exact QuantumZipper.CA.cayley_mem_ball (hφ.2.mapsTo (QuantumZipper.CA.cayleyInv_mem_H hw))
  have hci0 : cayleyInv 0 = I := by simp [cayleyInv]
  have hcI : cayley I = 0 := by simp [cayley]
  obtain ⟨hΘd, hΘm⟩ := hdisc θ₁ hθ₁b
  obtain ⟨hΨd, hΨm⟩ := hdisc θ₂ hθ₂b
  obtain ⟨l, hl⟩ := rot_of_disc hΘd hΘm (by simp only [hci0, hθ₁I, hcI]) hΨd hΨm
    (by simp only [hci0, hθ₂I, hcI]) (fun w hw => by
      have hm : cayleyInv w ∈ H := QuantumZipper.CA.cayleyInv_mem_H hw
      rw [QuantumZipper.CA.cayleyInv_cayley (hIne _ (hθ₁m hm)), hθ₂θ₁ _ hm,
        QuantumZipper.CA.cayley_cayleyInv (hball_ne w hw)])
  -- the boundary point `1` is fixed, so the rotation is trivial
  have hlim : Tendsto (fun w => cayley (θ₁ (cayleyInv w))) (𝓝[ball 0 1] 1) (𝓝 1) := by
    have h1 : Tendsto cayleyInv (𝓝[ball 0 1] 1) (cobounded ℂ ⊓ 𝓟 H) := by
      refine tendsto_inf.2 ⟨QuantumZipper.CA.tendsto_cayleyInv_nhdsNE_one.mono_left
        (nhdsWithin_mono _ fun w hw => hball_ne w hw), tendsto_principal.2 ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact QuantumZipper.CA.cayleyInv_mem_H hw
    have h2 : Tendsto θ₁ (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ) :=
      (tendsto_affine_cobounded hv).comp hinf
    exact QuantumZipper.CA.tendsto_cayley_cobounded.comp (h2.comp h1)
  have hlim' : Tendsto (fun w => l * w) (𝓝[ball 0 1] 1) (𝓝 1) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hl w hw
  have hne : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball 0 one_ne_zero, mem_closedBall_zero_iff,
      norm_one]
  have hl1 : l = 1 := by
    have hc : Tendsto (fun w => l * w) (𝓝[ball 0 1] 1) (𝓝 (l * 1)) :=
      ((continuous_const.mul continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [mul_one] at hc
    exact tendsto_nhds_unique hc hlim'
  -- conclusion
  refine ⟨v, u, hv, fun z hz => ?_⟩
  have hcz : cayley z ∈ ball (0 : ℂ) 1 := QuantumZipper.CA.cayley_mem_ball hz
  have h := hl _ hcz
  rw [hl1, one_mul] at h
  rw [QuantumZipper.CA.cayleyInv_cayley (hIne z hz)] at h
  have h' := congrArg cayleyInv h
  rw [QuantumZipper.CA.cayleyInv_cayley (hIne _ (hθ₁m hz)),
    QuantumZipper.CA.cayleyInv_cayley (hIne z hz)] at h'
  have : θ z = θ₁ z * v + u := by
    simp only [hθ₁]
    field_simp
    ring
  rw [this, h']
  ring

end IGBlueprint.Lib.N1_1

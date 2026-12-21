import LQGMetric.Complex.JordanMap
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import IGBlueprint.Lib.N8_2C3

/-! # Node 8.2, row 15 (C3): normalized closed-disk maps and the domain premises

This file reduces the map premises of `N8_2C3.tendstoUniformlyOn_far` to properties of the
domains.

* `exists_rotation`: a map injective and holomorphic on the disk, rotated, has positive
  derivative at `0` (Leo's `deriv_ne_zero_of_injOn`).
* `exists_normalized_closedDisc`: a bounded domain `U ∋ 0` with a holomorphic square root, a
  ULC frontier and no cut points has a map continuous and injective on the closed disk,
  holomorphic inside, with `φ 0 = 0`, `0 < φ' 0`, `φ '' ball 0 1 = U` and
  `φ '' sphere 0 1 = frontier U`. This combines Leo's `jm_exists_closedDisc_extension` with a
  rotation.
* `open_connected_image`: the image of the disk under an injective holomorphic map is open
  (Leo's `isOpen_image_of_injOn`) and connected.
* `tendstoUniformlyOn_far'`: `N8_2C3.tendstoUniformlyOn_far` without the premises "`G n` and `D`
  open and connected", which follow from the maps.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ComplexOrder

namespace IGBlueprint.Lib.N8_2Normal

open QuantumZipper.CA.Kernel (KernelConvergesTo)

/-- A rotation maps a set defined through the norm onto itself. -/
theorem image_mul_of_norm {u : ℂ} (hu : ‖u‖ = 1) {S : Set ℂ}
    (hS : ∀ z w : ℂ, ‖z‖ = ‖w‖ → (z ∈ S ↔ w ∈ S)) : (fun z => u * z) '' S = S := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hS z (u * z) (by rw [norm_mul, hu, one_mul])).1 hz
  · intro hw
    refine ⟨u⁻¹ * w, (hS w (u⁻¹ * w) (by rw [norm_mul, norm_inv, hu, inv_one, one_mul])).1 hw, ?_⟩
    exact mul_inv_cancel_left₀ hu0 w

theorem image_mul_ball {u : ℂ} (hu : ‖u‖ = 1) (r : ℝ) :
    (fun z => u * z) '' ball 0 r = ball 0 r :=
  image_mul_of_norm hu fun z w h => by rw [mem_ball_zero_iff, mem_ball_zero_iff, h]

theorem image_mul_closedBall {u : ℂ} (hu : ‖u‖ = 1) (r : ℝ) :
    (fun z => u * z) '' closedBall 0 r = closedBall 0 r :=
  image_mul_of_norm hu fun z w h => by rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, h]

theorem image_mul_sphere {u : ℂ} (hu : ‖u‖ = 1) (r : ℝ) :
    (fun z => u * z) '' sphere 0 r = sphere 0 r :=
  image_mul_of_norm hu fun z w h => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, h]

/-- **Rotation to a positive derivative.** -/
theorem exists_rotation {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1))
    (hi : InjOn φ (ball 0 1)) : ∃ u : ℂ, ‖u‖ = 1 ∧ 0 < deriv (fun z => φ (u * z)) 0 := by
  have hd0 : deriv φ 0 ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi (mem_ball_self one_pos)
  have hn0 : ‖deriv φ 0‖ ≠ 0 := norm_ne_zero_iff.2 hd0
  refine ⟨(‖deriv φ 0‖ : ℂ) / deriv φ 0, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (deriv φ 0)), div_self hn0]
  · have hφa : HasDerivAt φ (deriv φ 0) 0 :=
      (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hlin : HasDerivAt (fun z : ℂ => ((‖deriv φ 0‖ : ℂ) / deriv φ 0) * z)
        ((‖deriv φ 0‖ : ℂ) / deriv φ 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul ((‖deriv φ 0‖ : ℂ) / deriv φ 0)
    have h1 : HasDerivAt φ (deriv φ 0) (((‖deriv φ 0‖ : ℂ) / deriv φ 0) * 0) := by
      rw [mul_zero]
      exact hφa
    have hcomp : HasDerivAt (fun z => φ (((‖deriv φ 0‖ : ℂ) / deriv φ 0) * z))
        (deriv φ 0 * ((‖deriv φ 0‖ : ℂ) / deriv φ 0)) 0 := h1.comp 0 hlin
    rw [hcomp.deriv, mul_div_cancel₀ _ hd0]
    exact Complex.zero_lt_real.2 (norm_pos_iff.2 hd0)

/-- **Normalized closed-disk map of a domain**: Leo's `jm_exists_closedDisc_extension` (Riemann
map and Carathéodory extension, normalized by `φ 0 = 0`) followed by a rotation making `φ' 0`
positive. -/
theorem exists_normalized_closedDisc {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (h0 : (0 : ℂ) ∈ U) (hUb : Bornology.IsBounded U)
    (hsq : QuantumZipper.CA.RMT.HasHoloSqrt U) (hulc : QuantumZipper.CA.Topo.ULC (frontier U))
    (hcut : ∀ q, IsPreconnected (frontier U \ {q})) :
    ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      DifferentiableOn ℂ φ (ball 0 1) ∧ φ 0 = 0 ∧ 0 < deriv φ 0 ∧ φ '' ball 0 1 = U ∧
      φ '' sphere 0 1 = frontier U := by
  obtain ⟨φ, hc, hi, hd, hφ0, him, hsph⟩ :=
    LQGMetric.JordanMap.jm_exists_closedDisc_extension hUo hUc h0 hUb hsq hulc hcut
  obtain ⟨u, hu, hder⟩ := exists_rotation hd (hi.mono ball_subset_closedBall)
  have hmul : Continuous fun z : ℂ => u * z := continuous_const.mul continuous_id
  have hmapsC : MapsTo (fun z : ℂ => u * z) (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [← image_mul_closedBall hu 1]
    exact mem_image_of_mem _ hz
  have hmapsB : MapsTo (fun z : ℂ => u * z) (ball 0 1) (ball 0 1) := fun z hz => by
    rw [← image_mul_ball hu 1]
    exact mem_image_of_mem _ hz
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  refine ⟨fun z => φ (u * z), hc.comp hmul.continuousOn hmapsC, ?_, ?_, ?_, hder, ?_, ?_⟩
  · intro a ha b hb hab
    exact mul_left_cancel₀ hu0 (hi (hmapsC ha) (hmapsC hb) hab)
  · exact hd.comp ((differentiable_id.const_mul u).differentiableOn) hmapsB
  · show φ (u * 0) = 0
    rw [mul_zero, hφ0]
  · show (φ ∘ fun z => u * z) '' ball 0 1 = U
    rw [image_comp, image_mul_ball hu 1, him]
  · show (φ ∘ fun z => u * z) '' sphere 0 1 = frontier U
    rw [image_comp, image_mul_sphere hu 1, hsph]

/-- **Open mapping on the disk**: the image of the disk under an injective holomorphic map is
open and connected. -/
theorem open_connected_image {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1))
    (hi : InjOn φ (ball 0 1)) : IsOpen (φ '' ball 0 1) ∧ IsConnected (φ '' ball 0 1) :=
  ⟨QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hd hi isOpen_ball subset_rfl,
    (isConnected_ball one_pos).image φ hd.continuousOn⟩

/-- **`N8_2C3.tendstoUniformlyOn_far` without the domain premises.** The domains `G n` and `D`
are open and connected because they are images of the disk under the injective holomorphic maps.
Corollary 2.4 is the premise `hP`. -/
theorem tendstoUniformlyOn_far' (hP : N8_2.PommerenkeCor24) {G : ℕ → Set ℂ} {D : Set ℂ}
    {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    {γ : ℕ → ℂ → ℂ} {γ₀ : ℂ → ℂ} (hfr : ∀ n, frontier (G n) ⊆ γ n '' sphere 0 1)
    (hrange : ∀ n, γ n '' sphere 0 1 ⊆ (G n)ᶜ)
    (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1)) (hγi : ∀ n, InjOn (γ n) (sphere 0 1))
    (hγ₀c : ContinuousOn γ₀ (sphere 0 1)) (hγ₀i : InjOn γ₀ (sphere 0 1))
    (hγu : TendstoUniformlyOn γ γ₀ atTop (sphere 0 1))
    {p : ℂ} {ρ : ℕ → ℝ} (hDu : D ≠ univ)
    (h0D : (0 : ℂ) ∈ D) (hp : p ∈ closure (frontier D \ {p})) (hρ : Tendsto ρ atTop (𝓝 0))
    (hagree : ∀ n z, ρ n < dist z p → (z ∈ G n ↔ z ∈ D))
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (hφi : ∀ n, InjOn (φ n) (ball 0 1))
    (hφim : ∀ n, φ n '' ball 0 1 = G n) (hφ0 : ∀ n, φ n 0 = 0) (hφ' : ∀ n, 0 < deriv (φ n) 0)
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (ball 0 1))
    (hgim : g '' ball 0 1 = D) (hg0 : g 0 = 0) (hg' : 0 < deriv g 0) :
    TendstoUniformlyOn φ g atTop (ball 0 1) := by
  have hG : ∀ n, IsOpen (G n) ∧ IsConnected (G n) := fun n => by
    rw [← hφim n]
    exact open_connected_image (hφd n) (hφi n)
  have hD : IsOpen D ∧ IsConnected D := by
    rw [← hgim]
    exact open_connected_image hgd hgi
  exact N8_2C3.tendstoUniformlyOn_far hP hr hrR hG hB hfr hrange hγc hγi hγ₀c hγ₀i hγu hD.1 hD.2
    hDu h0D hp hρ hagree hφd hφi hφim hφ0 hφ' hgd hgi hgim hg0 hg'

end IGBlueprint.Lib.N8_2Normal

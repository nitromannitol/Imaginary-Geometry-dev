import IGBlueprint.Lib.N30_1FinKoebeDecayIntegral
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# Node 30.1, Koebe's circle domain theorem: the residue identities for one copy

`sum_deep`: for a copy inside a hole the ring integrals add up to zero. `sum_top`: for the domain itself
they add up to `-2πi (B x₀ - A x₀)`. Both come from `GoalResidue`; the decay at infinity is
`tendsto_mul_deriv` (a bounded holomorphic `f` near infinity has `x f' x → 0`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint

/-- A bounded holomorphic function near infinity has `x f' x → 0`. -/
theorem tendsto_mul_deriv {f : ℂ → ℂ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hf : ∀ x, ρ < ‖x‖ → DifferentiableAt ℂ f x) (hC : ∀ x, ρ < ‖x‖ → ‖f x‖ ≤ C) :
    Tendsto (fun x => x * deriv f x) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hinv : ∀ u ∈ ball (0 : ℂ) ρ⁻¹ \ {0}, ρ < ‖u⁻¹‖ := by
    rintro u ⟨h1, h2⟩
    rw [mem_ball_zero_iff] at h1
    rw [norm_inv]
    exact (lt_inv_comm₀ (norm_pos_iff.2 h2) hρ).1 h1
  have hbn : ball (0 : ℂ) ρ⁻¹ ∈ 𝓝 0 := ball_mem_nhds _ (inv_pos.2 hρ)
  have h1 := differentiableOn_update_limUnder_of_bddAbove (f := fun u => f u⁻¹) hbn
    (fun u hu => ((hf _ (hinv u hu)).comp u (differentiableAt_inv hu.2)).differentiableWithinAt)
    ⟨C, by rintro _ ⟨u, hu, rfl⟩; exact hC _ (hinv u hu)⟩
  set G := Function.update (fun u => f u⁻¹) 0 (limUnder (𝓝[≠] 0) fun u => f u⁻¹) with hG
  have hG' : ContinuousAt (deriv G) 0 :=
    ((h1.deriv isOpen_ball).differentiableAt hbn).continuousAt
  have h2 : Tendsto (fun x : ℂ => -(deriv G x⁻¹ * x⁻¹)) (Bornology.cobounded ℂ) (𝓝 0) := by
    have h3 : Tendsto (fun x : ℂ => x⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
    simpa using ((hG'.tendsto.comp h3).mul h3).neg
  refine h2.congr' ?_
  have h4 : ∀ᶠ x : ℂ in Bornology.cobounded ℂ, ρ < ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop ρ)
  filter_upwards [h4] with x hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hρ.trans hx)
  have h5 : HasDerivAt (G ∘ fun y => y⁻¹) (deriv G x⁻¹ * (-(x ^ 2)⁻¹)) x := by
    refine HasDerivAt.comp x (DifferentiableAt.hasDerivAt ?_) (hasDerivAt_inv hx0)
    refine h1.differentiableAt (isOpen_ball.mem_nhds ?_)
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_strictAnti₀ hρ hx
  have h6 : f =ᶠ[𝓝 x] G ∘ fun y => y⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    simp [hG, Function.update_of_ne (inv_ne_zero hy)]
  rw [(h5.congr_of_eventuallyEq h6).deriv]
  field_simp

/-- If `f x - x → 0` at infinity then `f' → 1`. -/
theorem tendsto_deriv_one {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ x, ρ < ‖x‖ → DifferentiableAt ℂ f x)
    (hi : Tendsto (fun x => f x - x) (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto (deriv f) (Bornology.cobounded ℂ) (𝓝 1) := by
  have h1 : ∀ᶠ x in Bornology.cobounded ℂ, ‖f x - x‖ < 1 := by
    have := hi.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨ρ', -, h2⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
  have h3 := tendsto_mul_deriv (f := fun x => f x - x) (ρ := max ρ ρ') (C := 1)
    (lt_max_of_lt_left hρ)
    (fun x hx => (hf x ((le_max_left _ _).trans_lt hx)).sub differentiableAt_id)
    (fun x hx => (h2 ((le_max_right _ _).trans hx.le)).le)
  have h4 : Tendsto (fun x : ℂ => x⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have h5 := (h4.mul h3).add_const 1
  rw [zero_mul, zero_add] at h5
  refine h5.congr' ?_
  have h6 : ∀ᶠ x : ℂ in Bornology.cobounded ℂ, ρ < ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop ρ)
  filter_upwards [h6] with x hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hρ.trans hx)
  have h7 : deriv (fun x => f x - x) x = deriv f x - 1 :=
    ((hf x hx).hasDerivAt.sub (hasDerivAt_id x)).deriv
  rw [h7]
  field_simp
  ring

variable {n : ℕ} [NeZero n] {c : ℕ → ℂ} {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ}
  {K : ℕ → Fin n → Set ℂ} {q R : ℝ} {ψ : Fin n → ℂ → ℂ}

theorem far_dom (hs : Setup K q R ψ c r h) {x : ℂ} (hx : R ≤ ‖x‖) : x ∈ dom (K 0) := by
  intro h1
  obtain ⟨j, hj⟩ := mem_iUnion.1 h1
  have := hs.far 0 j (Or.inl hj)
  rw [mem_ball_zero_iff] at this
  linarith

theorem far_ring (hs : Setup K q R ψ c r h) {x : ℂ} (hx : R ≤ ‖x‖) (j : Fin n) :
    x ∉ ψ j '' Ann 1 q := by
  intro h1
  have := hs.far 0 j (Or.inr h1)
  rw [mem_ball_zero_iff] at this
  linarith

theorem sum_JJ (hG : GoalResidue) (hs : Setup K q R ψ c r h) {A B : ℂ → ℂ} {z x₀ r₀ : ℂ}
    (hA : DifferentiableOn ℂ A (dom (K 0))) (hB : DifferentiableOn ℂ B (dom (K 0)))
    (hx₀ : R ≤ ‖x₀‖) (hne : ∀ x ∈ dom (K 0) \ {x₀}, A x ≠ z)
    (h1 : Tendsto (fun x => (x - x₀) * ((B x - A x) * deriv A x / (A x - z))) (𝓝[≠] x₀) (𝓝 r₀))
    (h2 : Tendsto (fun x => x * ((B x - A x) * deriv A x / (A x - z))) (Bornology.cobounded ℂ) (𝓝 0))
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < q) :
    ∑ j, JJ (A ∘ ψ j) (B ∘ ψ j) z s = -(2 * π * I * r₀) := by
  have hΩ : IsOpen (dom (K 0)) := dom_isOpen (hs.cfg 0)
  have h3 := hG n (K 0) q ψ (rings_zero hs) (fun x => (B x - A x) * deriv A x / (A x - z)) x₀ r₀
    (far_dom hs hx₀) (far_ring hs hx₀)
    ((((hB.sub hA).mul (hA.deriv hΩ)).mono sdiff_subset).div ((hA.sub_const z).mono sdiff_subset)
      fun x hx => sub_ne_zero.2 (hne x hx)) h1 h2 (fun _ => s) (fun _ => ⟨hs1, hs2⟩)
  rw [← h3]
  refine Finset.sum_congr rfl fun j _ => circleIntegral.integral_congr (by linarith) fun ζ hζ => ?_
  have hm : ζ ∈ Ann 1 q := mem_ann_of_sphere hs1 hs2 hζ
  have h4 : deriv (A ∘ ψ j) ζ = deriv A (ψ j ζ) * deriv (ψ j) ζ :=
    deriv_comp ζ (hA.differentiableAt (hΩ.mem_nhds (ring_dom hs j hm)))
      (((rings_zero hs).ring j).diff.differentiableAt ((ann_isOpen _ _).mem_nhds hm))
  simp only [h4, Function.comp_apply]
  ring

/-- **A copy inside a hole**: the ring integrals add up to zero. -/
theorem sum_deep (hG : GoalResidue) (hs : Setup K q R ψ c r h) {A B : ℂ → ℂ} {z : ℂ}
    (hA : DifferentiableOn ℂ A (dom (K 0))) (hB : DifferentiableOn ℂ B (dom (K 0)))
    (hAR : ∀ x ∈ dom (K 0), ‖A x‖ < R) (hBR : ∀ x ∈ dom (K 0), ‖B x‖ < R) (hz : R + 1 ≤ ‖z‖)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < q) : ∑ j, JJ (A ∘ ψ j) (B ∘ ψ j) z s = 0 := by
  have hΩ : IsOpen (dom (K 0)) := dom_isOpen (hs.cfg 0)
  have hR : 0 < R := by linarith [hs.one_le]
  have hge : ∀ x ∈ dom (K 0), 1 ≤ ‖A x - z‖ := fun x hx => by
    have h1 := hAR x hx
    have h2 := norm_sub_norm_le z (A x)
    rw [norm_sub_rev] at h2; linarith
  have hne : ∀ x ∈ dom (K 0), A x ≠ z := fun x hx h1 => by
    have := hge x hx
    rw [h1, sub_self, norm_zero] at this; linarith
  have hx₀ : R ≤ ‖(R : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self R
  have hxd := far_dom hs hx₀
  have h3 := sum_JJ hG hs (x₀ := (R : ℂ)) (r₀ := 0) (z := z) hA hB hx₀ (fun x hx => hne x hx.1) ?_ ?_
    hs1 hs2
  · rw [h3]; simp
  · have h4 : ContinuousAt (fun x => (x - (R : ℂ)) * ((B x - A x) * deriv A x / (A x - z))) R := by
      have hn := hΩ.mem_nhds hxd
      exact (continuousAt_id.sub continuousAt_const).mul
        ((((hB.differentiableAt hn).continuousAt.sub (hA.differentiableAt hn).continuousAt).mul
          ((hA.deriv hΩ).differentiableAt hn).continuousAt).div
          ((hA.differentiableAt hn).continuousAt.sub continuousAt_const) (sub_ne_zero.2 (hne _ hxd)))
    have h5 := h4.tendsto
    simp only [sub_self, zero_mul] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  · have h4 := tendsto_mul_deriv (f := A) hR
      (fun x hx => hA.differentiableAt (hΩ.mem_nhds (far_dom hs hx.le)))
      (fun x hx => (hAR x (far_dom hs hx.le)).le)
    have h5 := (h4.norm.const_mul (2 * R))
    rw [norm_zero, mul_zero] at h5
    refine squeeze_zero_norm' ?_ h5
    have h6 : ∀ᶠ x : ℂ in Bornology.cobounded ℂ, R < ‖x‖ :=
      tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)
    filter_upwards [h6] with x hx
    have hxd := far_dom hs hx.le
    have e : x * ((B x - A x) * deriv A x / (A x - z))
        = (B x - A x) / (A x - z) * (x * deriv A x) := by ring
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) (hge x hxd)).trans ((norm_sub_le _ _).trans ?_)
    linarith [hAR x hxd, hBR x hxd]

/-- **The domain itself**: the ring integrals add up to `-2πi (B x₀ - A x₀)`. -/
theorem sum_top (hG : GoalResidue) (hs : Setup K q R ψ c r h) {A B : ℂ → ℂ} {x₀ : ℂ}
    (hA : DifferentiableOn ℂ A (dom (K 0))) (hB : DifferentiableOn ℂ B (dom (K 0)))
    (iA : InjOn A (dom (K 0)))
    (tA : Tendsto (fun x => A x - x) (Bornology.cobounded ℂ) (𝓝 0))
    (tB : Tendsto (fun x => B x - x) (Bornology.cobounded ℂ) (𝓝 0)) (hx₀ : R ≤ ‖x₀‖)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s < q) :
    ∑ j, JJ (A ∘ ψ j) (B ∘ ψ j) (A x₀) s = -(2 * π * I * (B x₀ - A x₀)) := by
  have hΩ : IsOpen (dom (K 0)) := dom_isOpen (hs.cfg 0)
  have hR : 0 < R := by linarith [hs.one_le]
  have hxd := far_dom hs hx₀
  have hn := hΩ.mem_nhds hxd
  have hA0 : deriv A x₀ ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hΩ hA iA hxd
  refine sum_JJ hG hs hA hB hx₀ (fun x hx h1 => hx.2 (iA hx.1 hxd h1)) ?_ ?_ hs1 hs2
  · have h1 : Tendsto (fun x => (slope A x₀ x)⁻¹) (𝓝[≠] x₀) (𝓝 (deriv A x₀)⁻¹) :=
      ((hasDerivAt_iff_tendsto_slope.1 (hA.differentiableAt hn).hasDerivAt)).inv₀ hA0
    have h2 : Tendsto (fun x => (B x - A x) * deriv A x) (𝓝[≠] x₀)
        (𝓝 ((B x₀ - A x₀) * deriv A x₀)) :=
      (((hB.differentiableAt hn).continuousAt.sub (hA.differentiableAt hn).continuousAt).mul
        ((hA.deriv hΩ).differentiableAt hn).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have h3 := h2.mul h1
    rw [mul_inv_cancel_right₀ hA0] at h3
    refine h3.congr fun x => ?_
    rw [slope_def_field, inv_div]
    ring
  · have h1 := tendsto_deriv_one (f := A) hR
      (fun x hx => hA.differentiableAt (hΩ.mem_nhds (far_dom hs hx.le))) tA
    have h2 : Tendsto (fun x : ℂ => x⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
    have h3 : Tendsto (fun x => (1 + ((A x - x) - A x₀) * x⁻¹)⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
      have := (((tA.sub_const (A x₀)).mul h2).const_add 1).inv₀ (by simp)
      simpa using this
    have h4 := ((tB.sub tA).mul h1).mul h3
    simp only [sub_self, zero_mul] at h4
    refine h4.congr' ?_
    have h6 : ∀ᶠ x : ℂ in Bornology.cobounded ℂ, 0 < ‖x‖ :=
      tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)
    filter_upwards [h6] with x hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 hx
    have e : 1 + ((A x - x) - A x₀) * x⁻¹ = (A x - A x₀) * x⁻¹ := by field_simp; ring
    rw [e, mul_inv, inv_inv]
    ring

end IGBlueprint.Lib.N30_1FinKoebe

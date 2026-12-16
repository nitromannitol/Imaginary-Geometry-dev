import QuantumZipper.Proofs.Complex.KoebeDistortion
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# A Koebe distortion bound for `g² / (z² g')`

For `g` univalent on the unit disc with `g 0 = 0`, `g' 0 = 1`, the ratio
`F z = g z ^ 2 / (z ^ 2 * g' z)` satisfies `‖F z - 1‖ ≤ K ‖z‖²` for `0 < ‖z‖ ≤ 1/2`, with a universal
`K` (`norm_ratio_sub_one_le`).

Route. Write `g z = z φ z` (`φ = dslope g 0`, `φ 0 = 1`) and `F = φ² / g'`, holomorphic on the disc.

* Leo's growth and distortion theorems (`QuantumZipper.CA.Koebe.norm_sub_le_growth_global`,
  `distortion_le_norm_deriv`, exponent `koebeDistExp`) bound `‖φ‖` above and `‖g'‖` below on
  `‖z‖ < 3/4` by universal constants, so `F - 1` is bounded there by a universal `M`.
* `F 0 = 1`, and `F' 0 = 0`: with `g' = φ + z φ'`, the quotient rule gives `2 φ'(0) - 2 φ'(0)`.
* Two applications of Schwarz's lemma (`Complex.norm_dslope_le_div_of_mapsTo_ball`) to the double
  zero of `F - 1` give `‖F z - 1‖ ≤ M ‖z‖² / (3/4)²`.

Leo's distortion theorem replaces the printed `|a₂| ≤ 2` and the sharp growth and distortion bounds;
the constant is universal but not sharp. At `z = 0` the Lean expression `F 0` is `0 / 0 = 0`, so the
bound is stated for `z ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Complex
open scoped Topology

namespace IGBlueprint.Lib.Koebe

open QuantumZipper.CA.Koebe

/-- The universal bound of `‖φ‖` on `‖z‖ < 3/4`. -/
def growthBd : ℝ := (1/4 : ℝ) ^ (-koebeDistExp)

/-- The universal lower bound of `‖g'‖` on `‖z‖ < 3/4`. -/
def distBd : ℝ := (1/4 : ℝ) ^ koebeDistExp

theorem distBd_pos : 0 < distBd := Real.rpow_pos_of_pos (by norm_num) _

theorem one_le_growthBd : 1 ≤ growthBd :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num)
    (by linarith [koebeDistExp_pos])

/-- The universal bound of `‖F - 1‖` on `‖z‖ < 3/4`. -/
def supBd : ℝ := growthBd ^ 2 / distBd + 1

/-- The universal constant. -/
def koebeK : ℝ := supBd / (3/4) / (3/4)

theorem koebeK_pos : 0 < koebeK := by
  unfold koebeK supBd
  have := distBd_pos
  positivity

section

variable {g : ℂ → ℂ}

theorem ball_sub {w : ℂ} (hw : w ∈ ball (0 : ℂ) (3/4)) : w ∈ ball (0 : ℂ) 1 :=
  ball_subset_ball (by norm_num) hw

theorem eq_mul_dslope (h0 : g 0 = 0) (z : ℂ) : g z = z * dslope g 0 z := by
  have := sub_smul_dslope g 0 z
  rw [h0, sub_zero, sub_zero, smul_eq_mul] at this
  exact this.symm

theorem differentiableOn_phi (hd : DifferentiableOn ℂ g (ball 0 1)) : DifferentiableOn ℂ (dslope g 0) (ball 0 1) :=
  (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).2 hd

theorem phi_zero (h1 : deriv g 0 = 1) : dslope g 0 0 = 1 := by rw [dslope_same, h1]

theorem deriv_eq (hd : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    deriv g w = dslope g 0 w + w * deriv (dslope g 0) w := by
  have hφ : DifferentiableAt ℂ (dslope g 0) w :=
    (differentiableOn_phi hd).differentiableAt (isOpen_ball.mem_nhds hw)
  have hg : g = fun z => z * dslope g 0 z := funext (eq_mul_dslope h0)
  have := (hasDerivAt_id w).mul hφ.hasDerivAt
  simp only [id, one_mul] at this
  conv_lhs => rw [hg]
  exact this.deriv

theorem deriv_ne_zero (hd : DifferentiableOn ℂ g (ball 0 1)) (hinj : InjOn g (ball 0 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : deriv g w ≠ 0 :=
  QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hinj hw

/-- The holomorphic form of the ratio. -/
def ratio (g : ℂ → ℂ) (z : ℂ) : ℂ := dslope g 0 z ^ 2 / deriv g z

theorem ratio_eq (h0 : g 0 = 0) {z : ℂ} (hz : z ≠ 0) (hgz : deriv g z ≠ 0) :
    g z ^ 2 / (z ^ 2 * deriv g z) = ratio g z := by
  rw [ratio, eq_mul_dslope h0 z]
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  field_simp

theorem ratio_zero (h1 : deriv g 0 = 1) : ratio g 0 = 1 := by rw [ratio, phi_zero h1, h1]; norm_num

theorem differentiableOn_ratio (hd : DifferentiableOn ℂ g (ball 0 1)) (hinj : InjOn g (ball 0 1)) : DifferentiableOn ℂ (ratio g) (ball 0 1) :=
  ((differentiableOn_phi hd).pow 2).div (hd.deriv isOpen_ball) fun _ hw => deriv_ne_zero hd hinj hw

theorem deriv_ratio_zero (hd : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (h1 : deriv g 0 = 1) : deriv (ratio g) 0 = 0 := by
  have h0B : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hn : (ball (0 : ℂ) 1) ∈ 𝓝 0 := isOpen_ball.mem_nhds h0B
  set φ := dslope g 0 with hφdef
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := differentiableOn_phi hd
  have hφ' : DifferentiableAt ℂ (deriv φ) 0 :=
    (hφd.deriv isOpen_ball).differentiableAt hn
  have hφa : DifferentiableAt ℂ φ 0 := hφd.differentiableAt hn
  -- the derivative of `g'` at `0` is `2 φ'(0)`
  have hev : deriv g =ᶠ[𝓝 0] fun w => φ w + w * deriv φ w := by
    filter_upwards [hn] with w hw
    exact deriv_eq hd h0 hw
  have hD : HasDerivAt (deriv g) (2 * deriv φ 0) 0 := by
    have := hφa.hasDerivAt.add (hasDerivAt_id (0 : ℂ) |>.mul hφ'.hasDerivAt)
    simp only [id, one_mul, zero_mul, add_zero] at this
    rw [show 2 * deriv φ 0 = deriv φ 0 + deriv φ 0 by ring]
    exact this.congr_of_eventuallyEq hev
  have hN : HasDerivAt (fun w => φ w ^ 2) (2 * φ 0 * deriv φ 0) 0 := by
    have := hφa.hasDerivAt.fun_pow 2
    simpa using this
  have hq := hN.div hD (by rw [h1]; exact one_ne_zero)
  have : deriv (ratio g) 0 = _ := hq.deriv
  have hφ0 : φ 0 = 1 := phi_zero h1
  rw [this, hφ0, h1]
  ring

theorem norm_ratio_sub_one_le_supBd (hd : DifferentiableOn ℂ g (ball 0 1))
    (hinj : InjOn g (ball 0 1)) (h0 : g 0 = 0) (h1 : deriv g 0 = 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (3/4)) :
    ‖ratio g w - 1‖ ≤ supBd := by
  have hw1 := ball_sub hw
  have hs : dist w 0 / 1 < 3/4 := by rw [div_one]; exact mem_ball.1 hw
  have hs0 : 0 ≤ dist w 0 / 1 := by positivity
  -- growth: `‖φ w‖ ≤ growthBd`
  have hφ : ‖dslope g 0 w‖ ≤ growthBd := by
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [phi_zero h1, norm_one]; exact one_le_growthBd
    · have hgr := norm_sub_le_growth_global hd hinj hw1
      rw [h0, sub_zero, h1, norm_one, one_mul, eq_mul_dslope h0 w, norm_mul, dist_zero_right] at hgr
      have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      rw [div_one] at hgr
      have h2 : ‖dslope g 0 w‖ ≤ (1 - ‖w‖) ^ (-koebeDistExp) :=
        le_of_mul_le_mul_left hgr hpos
      have hw' : ‖w‖ < 3/4 := mem_ball_zero_iff.1 hw
      refine h2.trans (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith)
        (by linarith [koebeDistExp_pos]))
  -- distortion: `distBd ≤ ‖g' w‖`
  have hgd : distBd ≤ ‖deriv g w‖ := by
    have hds := distortion_le_norm_deriv hd hinj hw1
    rw [h1, norm_one, one_mul] at hds
    exact (Real.rpow_le_rpow (by norm_num) (by linarith) koebeDistExp_pos.le).trans hds
  have hgpos : 0 < ‖deriv g w‖ := distBd_pos.trans_le hgd
  calc ‖ratio g w - 1‖ ≤ ‖ratio g w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖dslope g 0 w‖ ^ 2 / ‖deriv g w‖ + 1 := by rw [ratio, norm_div, norm_pow, norm_one]
    _ ≤ growthBd ^ 2 / distBd + 1 := by
        gcongr
        · exact distBd_pos
    _ = supBd := rfl

/-- The double zero of `ratio g - 1`: `‖ratio g z - 1‖ ≤ koebeK ‖z‖²` on `‖z‖ < 3/4`. -/
theorem norm_ratio_sub_one_le_sq (hd : DifferentiableOn ℂ g (ball 0 1))
    (hinj : InjOn g (ball 0 1)) (h0 : g 0 = 0) (h1 : deriv g 0 = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (3/4)) :
    ‖ratio g z - 1‖ ≤ koebeK * ‖z‖ ^ 2 := by
  set H : ℂ → ℂ := fun w => ratio g w - 1 with hH
  have hsub : ball (0 : ℂ) (3/4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hn : ball (0 : ℂ) (3/4) ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
  have hHd : DifferentiableOn ℂ H (ball 0 (3/4)) :=
    ((differentiableOn_ratio hd hinj).mono hsub).sub_const 1
  have hH0 : H 0 = 0 := by simp [hH, ratio_zero h1]
  -- first step
  set h₁ := dslope H 0 with hh₁
  have hH1 : MapsTo H (ball 0 (3/4)) (closedBall (H 0) supBd) := fun w hw => by
    rw [hH0, mem_closedBall_zero_iff]
    exact norm_ratio_sub_one_le_supBd hd hinj h0 h1 hw
  have hb₁ : ∀ w ∈ ball (0 : ℂ) (3/4), ‖h₁ w‖ ≤ supBd / (3/4) := fun w hw =>
    Complex.norm_dslope_le_div_of_mapsTo_ball hHd hH1 hw
  have hh₁d : DifferentiableOn ℂ h₁ (ball 0 (3/4)) := (differentiableOn_dslope hn).2 hHd
  have hh₁0 : h₁ 0 = 0 := by
    rw [hh₁, dslope_same]
    have : deriv H 0 = deriv (ratio g) 0 := deriv_sub_const 1
    rw [this, deriv_ratio_zero hd h0 h1]
  -- second step
  have hH2 : MapsTo h₁ (ball 0 (3/4)) (closedBall (h₁ 0) (supBd / (3/4))) := fun w hw => by
    rw [hh₁0, mem_closedBall_zero_iff]
    exact hb₁ w hw
  have hb₂ : ‖dslope h₁ 0 z‖ ≤ supBd / (3/4) / (3/4) :=
    Complex.norm_dslope_le_div_of_mapsTo_ball hh₁d hH2 hz
  have e₁ : H z = z * h₁ z := by
    have := sub_smul_dslope H 0 z
    rw [hH0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have e₂ : h₁ z = z * dslope h₁ 0 z := by
    have := sub_smul_dslope h₁ 0 z
    rw [hh₁0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  show ‖H z‖ ≤ koebeK * ‖z‖ ^ 2
  rw [e₁, e₂, ← mul_assoc, norm_mul, norm_mul, ← sq, mul_comm]
  exact mul_le_mul_of_nonneg_right hb₂ (by positivity)

end

/-- **Koebe distortion bound for `g² / (z² g')`.** For `g` univalent on the unit disc with
`g 0 = 0`, `g' 0 = 1`: `‖g z ^ 2 / (z ^ 2 * g' z) - 1‖ ≤ K ‖z‖²` for `0 < ‖z‖ ≤ 1/2`, with a
universal `K`. -/
theorem norm_ratio_sub_one_le :
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → InjOn g (ball 0 1) →
      g 0 = 0 → deriv g 0 = 1 → ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1/2 →
        ‖g z ^ 2 / (z ^ 2 * deriv g z) - 1‖ ≤ K * ‖z‖ ^ 2 := by
  refine ⟨koebeK, koebeK_pos, fun g hd hinj h0 h1 z hz hz2 => ?_⟩
  have hzB : z ∈ ball (0 : ℂ) (3/4) := mem_ball_zero_iff.2 (by linarith)
  rw [ratio_eq h0 hz (deriv_ne_zero hd hinj (ball_sub hzB))]
  exact norm_ratio_sub_one_le_sq hd hinj h0 h1 hzB

end IGBlueprint.Lib.Koebe

import IGBlueprint.Lib.N29_8FinOdd
import IGBlueprint.Lib.N29_8FinMean
import IGBlueprint.Lib.N27_3K1Bank

/-!
# Node 29.8: the bank charts of a stopped ray

`bch e t a w = exp (Psi e t (a + w))`: the half disc chart of the exterior of the past at the prime end with the
angle `a`. `bch_chart`: it is a bank chart of the complement of the past. `exists_bch`: it is read from the past.
`odd_lim`: a function with an odd harmonic extension tends to zero at the bank.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_3Fin (Rcd)
open IGBlueprint.Lib.N27_3K2 (GoodR hullR)

variable {e : PlaneRay}

/-- The chart at the prime end with the angle `a`. -/
def bch (e : PlaneRay) (t a : ℝ) (w : ℂ) : ℂ := cexp (Psi e t (a + w))

theorem add_mem_H {a : ℝ} {w : ℂ} (hw : w ∈ H) : (a : ℂ) + w ∈ H := by
  show 0 < ((a : ℂ) + w).im
  rw [add_im, ofReal_im, zero_add]; exact hw

theorem E_eq (y : ℂ) : N24_3Fin.E y = cexp (I * y) := by unfold N24_3Fin.E; rw [mul_comm]

theorem psi_F (hg : e.generated) (t : ℝ) {y : ℂ} (hy : y ∈ H) :
    cexp (Psi e t y) = N24_3Fin.F (e.trace t) (cexp (I * y)) := by
  have h1 := N24_3Fin.ray_trace (hg t) (le_refl t)
  unfold N24_3Fin.F N21_3.chart
  rw [← h1.1, inv_exp hg (vis_of_pos hg t hy)]
  rfl

theorem exp_punc {y : ℂ} (hy : y ∈ H) : cexp (I * y) ∈ (N21_3.puncDisc : Set ℂ) :=
  ⟨exp_mem_D hy, Complex.exp_ne_zero _⟩

/-- **The chart is a bank chart of the complement of the past.** -/
theorem bch_chart (hg : e.generated) (t a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    bankChart (e.outside t) ρ (bch e t a) := by
  have hH := N24_3Fin.hull_trace (hg t) (le_refl t)
  have hsub : halfDisk ρ ⊆ H := inter_subset_left
  have hm : MapsTo (fun w : ℂ => (a : ℂ) + w) (halfDisk ρ) H := fun w hw => add_mem_H (hsub hw)
  refine ⟨hρ, ?_, ?_, ?_, fun x hx L hL hLc => ?_⟩
  · exact ((Psi_diff hg t).comp (by fun_prop) hm).cexp
  · intro u hu v hv huv
    have h1 := (ext_Psi hg t (hm hu)).2
    have h2 := (ext_Psi hg t (hm hv)).2
    change e.jCoord t (bch e t a u) = _ at h1
    change e.jCoord t (bch e t a v) = _ at h2
    rw [huv, h2] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h3 : v - u = n * (2 * π) := by
      have : I * (v - u) = I * (n * (2 * π)) := by linear_combination hn
      exact mul_left_cancel₀ I_ne_zero this
    have h4 : ‖v - u‖ < 2 := by
      have h5 := mem_ball_zero_iff.1 hu.2
      have h6 := mem_ball_zero_iff.1 hv.2
      linarith [norm_sub_le v u]
    rw [h3] at h4
    have h7 : ‖(n : ℂ) * (2 * π)‖ = |(n : ℝ)| * (2 * π) := by
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    rw [h7] at h4
    have h8 : n = 0 := by
      by_contra h9
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h9
      nlinarith [Real.pi_gt_three]
    rw [h8] at h3
    rw [Int.cast_zero, zero_mul] at h3
    exact (sub_eq_zero.1 h3).symm
  · intro w hw
    have h1 := (ext_Psi hg t (hm hw)).1
    show bch e t a w ∈ (e.trace t)ᶜ
    have h2 := N24_3Fin.ray_trace (hg t) (le_refl t)
    rw [h2.2.1] at h1
    exact N24_3Fin.Hull.ext_disjoint h1
  · have h1 : Tendsto (fun w : ℂ => cexp (I * (a + w))) (𝓝[halfDisk ρ] (x : ℂ))
        (𝓝[closedBall 0 1 \ {0}] cexp (I * (a + x))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun w : ℂ => cexp (I * (a + w))).tendsto _).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact ⟨(mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (exp_punc (hm hw)).1).le), Complex.exp_ne_zero _⟩
    have hn : ‖cexp (I * (a + x))‖ = 1 := by
      rw [show I * ((a : ℂ) + x) = ((a + x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h2 := (hH.F_cont _ ⟨mem_closedBall_zero_iff.2 hn.le, Complex.exp_ne_zero _⟩).tendsto.comp h1
    have h3 : N24_3Fin.F (e.trace t) (cexp (I * (a + x))) ∉ L := fun h => hL h (hH.F_circle hn)
    filter_upwards [h2 (hLc.isClosed.isOpen_compl.mem_nhds h3), self_mem_nhdsWithin] with w hw hw2
    show bch e t a w ∉ L
    unfold bch
    rw [psi_F hg t (hm hw2)]; exact hw

/-- **The chart is read from the past.** -/
theorem exists_bch (a : ℝ) {w : ℂ} (hw : w ∈ H) : ∃ b : Rcd → ℂ, Measurable b ∧
    ∀ r ∈ GoodR, r.2.generated → b r = bch r.2 r.1 a w := by
  let _ := N21_3.ncSigma
  have _ := N21_3.ncBorel
  obtain ⟨ψ, hψ, hψe⟩ := N27_3K2.exists_chart_read
  refine ⟨fun r => (ψ (hullR r, cexp (I * (a + w))))⁻¹,
    (hψ.comp (N27_3K2.meas_hullR.prodMk measurable_const)).inv, fun r hr hg => ?_⟩
  have hK := N27_3K2.coe_hullR hr (hg r.1)
  have hH := N24_3Fin.hull_trace (hg r.1) (le_refl r.1)
  have hw' := exp_punc (add_mem_H (a := a) hw)
  have h1 := hψe (hullR r, cexp (I * (a + w))) ⟨⟨by rw [hK]; exact hH.zero, _, by rw [hK]; exact hH.spec⟩, hw'.1⟩
  show _ = cexp _
  rw [psi_F hg r.1 (add_mem_H hw)]
  beta_reduce
  rw [h1, hK, N21_3.recipChart_eq hH.spec hw', inv_inv]
  rfl

/-- A function with an odd harmonic extension tends to zero at the bank. -/
theorem odd_lim {u : ℝ} {g : ℂ → ℝ} (h : oddAcross u g) {x : ℝ} (hx : |x| < u) :
    Tendsto g (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨v, h1, h2, h3⟩ := h
  have hb : (x : ℂ) ∈ ball (0 : ℂ) u := by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have h4 : v x = 0 := by
    have := h3 x hb
    rw [show star (x : ℂ) = x from Complex.conj_ofReal x] at this
    linarith
  have h5 : ContinuousAt v x := (h1 x hb).1.continuousAt
  have h6 : Tendsto v (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have := h5.tendsto; rw [h4] at this; exact this.mono_left nhdsWithin_le_nhds
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hb)] with w hw hw2
  exact h2 ⟨hw, hw2⟩

end IGBlueprint.Lib.N29_8Fin

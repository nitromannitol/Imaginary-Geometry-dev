import IGBlueprint.Lib.N20_0ExteriorLimit
import QuantumZipper.Proofs.Complex.BasicsHurwitz
import Mathlib.Analysis.Normed.Field.Lemmas

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- Removing the pole from each finite exterior chart gives a holomorphic,
nonvanishing disk function. -/
def scaledReciprocal (W : Angle) (u : ℝ≥0) (s : ℝ) (z : ℂ) : ℂ :=
  (Real.exp s : ℂ) * (dslope (radialInv W u) 0 z)⁻¹

theorem differentiableOn_scaledReciprocal {W : Angle} (hW : Continuous W) (u : ℝ≥0) (s : ℝ) :
    DifferentiableOn ℂ (scaledReciprocal W u s) D := by
  have hw := RadSew.contW hW u
  have hn (z : ℂ) (hz : z ∈ D) : dslope (radialInv W u) 0 z ≠ 0 := by
    by_cases h : z = 0
    · subst z
      rw [dslope_same, N20_1.deriv_radialInv_zero hw]
      exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    · intro he
      have hfin := Koebe.eq_mul_dslope (radialInv_zero hw) z
      rw [he, mul_zero] at hfin
      exact radialInv_ne_zero hw hz h hfin
  exact (differentiableOn_const (Real.exp s : ℂ) : DifferentiableOn ℂ (fun _ : ℂ => (Real.exp s : ℂ)) D).mul ((Koebe.differentiableOn_phi (radialInv_differentiableOn hw)).inv hn)

theorem scaledReciprocal_ne_zero {W : Angle} (hW : Continuous W) (u : ℝ≥0) (s : ℝ)
    {z : ℂ} (hz : z ∈ D) : scaledReciprocal W u s z ≠ 0 := by
  have hw := RadSew.contW hW u
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (inv_ne_zero ?_)
  by_cases h : z = 0
  · subst z
    rw [dslope_same, N20_1.deriv_radialInv_zero hw]
    exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  · intro he
    have hfin := Koebe.eq_mul_dslope (radialInv_zero hw) z
    rw [he, mul_zero] at hfin
    exact radialInv_ne_zero hw hz h hfin

private theorem finiteExterior_scaled {U : ℝ → ℝ} (hU : Continuous U) {s t : ℝ}
    {z : ℂ} (hz : z ≠ 0) :
    scaledReciprocal (exteriorDriver U s) (t - s).toNNReal s z = z * finiteExterior U s t z := by
  unfold scaledReciprocal finiteExterior
  rw [dslope_of_ne _ hz, slope_def_field, sub_zero,
    radialInv_zero (RadSew.contW (continuous_exteriorDriver hU s) _), sub_zero,
    inv_div, div_eq_mul_inv]
  ring

/-- A limiting exterior chart has an injective reciprocal coordinate on the
entire disk, with derivative `exp (-t)` at its center. -/
theorem exterior_limit_reciprocal {U : ℝ → ℝ} (hU : Continuous U) {F : ℝ → ℂ → ℂ}
    (hF : ∀ a : ℝ, TendstoUniformlyOn
      (fun n : ℕ => fun p : ℝ × ℂ => finiteExterior U (-(n : ℝ)) p.1 p.2)
      (fun p => F p.1 p.2) atTop (Ici a ×ˢ (closure D \ {0}))) (t : ℝ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ InjOn g D ∧ g 0 = 0 ∧
      deriv g 0 = (Real.exp (-t) : ℂ) ∧
      ∀ z ∈ D, z ≠ 0 → F t z ≠ 0 ∧ g z = (F t z)⁻¹ := by
  let ψ (z : ℂ) := if z = 0 then (Real.exp t : ℂ) else z * F t z
  let Q (n : ℕ) := scaledReciprocal (exteriorDriver U (-(n : ℝ))) (t + (n : ℝ)).toNNReal (-(n : ℝ))
  have hQ (n : ℕ) : DifferentiableOn ℂ (Q n) D :=
    differentiableOn_scaledReciprocal (continuous_exteriorDriver hU _) _ _
  obtain ⟨N, hN⟩ := exists_nat_ge (-t)
  have hzero (n : ℕ) (hn : N ≤ n) : Q n 0 = ψ 0 := by
    have hco : (↑(t + (n : ℝ)).toNNReal : ℝ) = t + n := Real.coe_toNNReal _ (by
      linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn])
    unfold Q scaledReciprocal ψ
    rw [if_pos rfl, dslope_same,
      N20_1.deriv_radialInv_zero (RadSew.contW (continuous_exteriorDriver hU _) _),
      hco, ← Complex.ofReal_inv, ← Real.exp_neg, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hUψ : TendstoUniformlyOn Q ψ atTop D := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hF t) ε hε, eventually_ge_atTop N] with n hn hnN z hz
    by_cases hz₀ : z = 0
    · subst z
      rw [hzero n hnN, dist_self]
      exact hε
    have hs := hn (t, z) ⟨mem_Ici.2 le_rfl, subset_closure hz, hz₀⟩
    have hnorm : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
    rw [dist_eq_norm] at hs ⊢
    rw [show Q n z = z * finiteExterior U (-(n : ℝ)) t z from by
      simpa only [Q, sub_neg_eq_add] using finiteExterior_scaled hU (s := -(n : ℝ)) (t := t) hz₀,
      show ψ z = z * F t z from if_neg hz₀, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans_lt hs
  have hψd := hUψ.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hQ) isOpen_ball
  have hψn (z : ℂ) (hz : z ∈ D) : ψ z ≠ 0 := by
    intro he
    have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
    have hnc : ¬ ∃ b : ℂ, EqOn ψ (fun _ => b) D := by
      rintro ⟨b, hb⟩
      have h := (hb h0D).trans (hb hz).symm
      rw [he] at h
      exact (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne') (by simpa only [ψ, if_pos rfl] using h)
    obtain ⟨n, w, hw, -, hw₀⟩ := (QuantumZipper.CA.hurwitz_eventually_exists_zero
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hQ hUψ.tendstoLocallyUniformlyOn
      hnc hz he (show 0 < (1 : ℝ) from one_pos)).exists
    exact scaledReciprocal_ne_zero (continuous_exteriorDriver hU (-(n : ℝ))) _ _ hw hw₀
  let g (z : ℂ) := z / ψ z
  have hgd : DifferentiableOn ℂ g D := differentiableOn_id.div hψd hψn
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hder : HasDerivAt g (Real.exp (-t) : ℂ) 0 := by
    have hb := (hψd.differentiableAt (isOpen_ball.mem_nhds h0D)).hasDerivAt
    have hp := (hasDerivAt_id (0 : ℂ)).mul (hb.inv (hψn 0 h0D))
    simpa [g, div_eq_mul_inv, id, ψ, Real.exp_neg, Complex.ofReal_inv, Pi.mul_def, Pi.inv_def] using hp
  have hn0 : g 0 = 0 := zero_div _
  have hginj : InjOn g D := by
    let R (n : ℕ) (z : ℂ) := z / Q n z
    have hRn (n : ℕ) (z : ℂ) (hz : z ∈ D) : Q n z ≠ 0 :=
      scaledReciprocal_ne_zero (continuous_exteriorDriver hU (-(n : ℝ))) _ _ hz
    have hRd (n : ℕ) : DifferentiableOn ℂ (R n) D := differentiableOn_id.div (hQ n) (hRn n)
    have hRdesc (n : ℕ) (z : ℂ) : R n z = (Real.exp (n : ℝ) : ℂ) *
        radialInv (exteriorDriver U (-(n : ℝ))) (t + (n : ℝ)).toNNReal z := by
      let f := radialInv (exteriorDriver U (-(n : ℝ))) (t + (n : ℝ)).toNNReal
      have hf : f 0 = 0 := radialInv_zero (RadSew.contW (continuous_exteriorDriver hU (-(n : ℝ))) (t + (n : ℝ)).toNNReal)
      change z / ((Real.exp (-(n : ℝ)) : ℂ) * (dslope f 0 z)⁻¹) = (Real.exp (n : ℝ) : ℂ) * f z
      rw [div_eq_mul_inv, mul_inv, inv_inv, Real.exp_neg, Complex.ofReal_inv, inv_inv,
        Koebe.eq_mul_dslope hf]
      ring
    have hRi (n : ℕ) : InjOn (R n) D := by
      intro z hz w hw he
      rw [hRdesc n z, hRdesc n w] at he
      apply (RadGen.bijOn_radialInv (RadSew.contW (continuous_exteriorDriver hU _) _)).injOn hz hw
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') he
    have hid : TendstoUniformlyOn (fun _ : ℕ => fun z : ℂ => z) (fun z => z) atTop D :=
      fun _ hv => Eventually.of_forall fun _ z _ => refl_mem_uniformity hv
    have hRl : TendstoLocallyUniformlyOn R g atTop D :=
      hid.tendstoLocallyUniformlyOn.div₀ hUψ.tendstoLocallyUniformlyOn continuousOn_id hψd.continuousOn hψn
    apply QuantumZipper.CA.hurwitz_injOn isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hRd hRi hRl
    rintro ⟨b, hb⟩
    have he : g =ᶠ[𝓝 (0 : ℂ)] fun _ => b :=
      (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ D from isOpen_ball.mem_nhds h0D).mono fun z hz => hb hz
    have hn' := (hasDerivAt_const (0 : ℂ) b).congr_of_eventuallyEq he
    exact (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (hder.unique hn')
  refine ⟨g, hgd, hginj, hn0, hder.deriv, fun z hz hz₀ => ?_⟩
  have he : ψ z = z * F t z := if_neg hz₀
  refine ⟨fun h => hψn z hz (by rw [he, h, mul_zero]), ?_⟩
  change z / ψ z = _
  rw [he, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz₀, one_mul]

end IGBlueprint.Lib.N20_0

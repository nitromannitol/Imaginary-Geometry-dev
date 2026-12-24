import IGBlueprint.Lib.N78_XoneFinPts

/-!
# Later visits of the tip of the first curve: the change of clock is unique

`clk_unique`: two changes of clock of the same lift differ by a turn of the line into itself, which is trivial.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_XoneFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin

variable {B A : Curve}

/-- A continuous family of whole turns is constant. -/
theorem turn_const {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, Complex.exp (f t) = Complex.exp (g t)) :
    ∃ k : ℤ, ∀ t, f t = g t + k * (2 * π * Complex.I) := by
  choose n hn using fun t => Complex.exp_eq_exp_iff_exists_int.1 (h t)
  have h1 : Continuous fun t => ((n t : ℤ) : ℂ) := by
    have h2 : (fun t => ((n t : ℤ) : ℂ)) = fun t => (f t - g t) / (2 * π * Complex.I) := by
      funext t
      rw [hn t, add_sub_cancel_left, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]
    rw [h2]; exact (hf.sub hg).div_const _
  have h3 : Continuous n := Complex.isClosedEmbedding_intCast.continuous_iff.2 h1
  exact ⟨n 0, fun t => by rw [hn t, PreconnectedSpace.constant inferInstance h3 (x := t) (y := 0)]⟩

theorem clk_spec (h : Good B A) : Clk B A (clk B A) := Classical.epsilon_spec h.2.2.2

theorem clk_unique (h : Good B A) {c : ℝ ≃o ℝ} (hc : Clk B A c) : c = clk B A := by
  have hC := core_of_ordered h.1
  have h0 := clk_spec h
  set c' := clk B A
  obtain ⟨k, hk⟩ := turn_const (hC.lg.cont.comp c.continuous) (hC.lg.cont.comp c'.continuous) fun t => (hc t).symm.trans (h0 t)
  have e : (bl B A).pos ∘ (c'.symm.trans c) = deck k ∘ (bl B A).pos := by
    funext t
    have h1 := hk (c'.symm t)
    simp only [Function.comp_apply, OrderIso.apply_symm_apply] at h1
    show (bl B A).pos (c (c'.symm t)) = deck k ((bl B A).pos t)
    rw [h1]; simp only [deck, fullTurn]; push_cast; ring
  have h1 := hC.time (OrderIso.refl ℝ) (c'.symm.trans c)
  rw [e] at h1
  have hk0 : k = 0 := hC.sheet h1
  ext t
  have h2 := hk t
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at h2
  exact hC.lg.inj h2

end IGBlueprint.Lib.N78_XoneFin

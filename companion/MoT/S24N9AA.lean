import MoT.S03A12B
import MoT.S04C1F
import MoT.S35S4BB
import MoT.S03S2A
import MoT.S03A1AF

/-!
# 24.N9a, part A: the field with three equal logarithms does not change under `z ↦ 1 - z̄`

In the chart of 24.N8 with `a = d`, `v = 0`, the marks are `0, ∞` and the point `1`; the measure is `∫ e^{su} du E F(G + m + u)`, `s = b - d`,
`m = -γ log|z| - γ log|z-1| + 2 s log⁺|z|`. The map `ρ z = 1 - z̄` exchanges `0` and `1`. Instead of comparing two pins on circles, `G` is pinned by
one smooth test `φ` which is symmetric under `ρ`: the change of the constant is a tilt by `e^{-s (G,φ)}`, and the new mean is symmetric (`repin`).
No constant has to be computed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N9A

open MoT.Anc MoT.For MoT.S03F1 MoT.S03A12

/-! ## The map and its action on fields -/

/-- `z ↦ 1 - z̄`. -/
def rho (z : ℂ) : ℂ := 1 - star z

theorem rho_rho (z : ℂ) : rho (rho z) = z := by simp [rho]

theorem rho_mem {z : ℂ} (hz : z ∈ points hWin) : rho z ∈ points hWin := by
  have h : 0 < z.im := hz
  show 0 < (rho z).im
  simpa [rho] using h

theorem norm_rho (z : ℂ) : ‖rho z‖ = ‖z - 1‖ := by
  rw [show rho z = -star (z - 1) by simp [rho], norm_neg, norm_star]

theorem norm_rho_sub (z : ℂ) : ‖rho z - 1‖ = ‖z‖ := by
  rw [show rho z - 1 = -star z by simp [rho], norm_neg, norm_star]

theorem integral_rho (u : ℂ → ℝ) : ∫ z, u (rho z) = ∫ z, u z := by
  rw [← integral_sub_left_eq_self u volume 1, ← S03F3.integral_flip fun z => u (1 - z)]
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (S03F3.integral_flip fun z => u (1 + z))|>.trans ?_
  · show u (1 - star z) = u (1 + -star z)
    rw [sub_eq_add_neg]
  · rw [S03F3.integral_flip fun z => u (1 - z), integral_sub_left_eq_self u volume 1, integral_add_left_eq_self u 1]

/-- The affine chart against a test. -/
theorem aff_eval (γ : ℝ) {a : ℝ} (b : ℝ) (ha : 0 < a) : ∃ P : HTest → HTest,
    (∀ (h : HField) (φ : HTest), chg γ hWin (affChart a b) h φ = h (P φ) + ∫ z, Q γ * Real.log a * φ z) ∧
      ∀ (φ : HTest) (z : ℂ), P φ (affChart a b z) * a ^ 2 = φ z := by
  have hC := (S35S4B.confOnto_aff b ha).conf
  obtain ⟨P, -, h2, -, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) hC.diff hC.inj hC.maps (hC.corr_cont γ)
  have hd : ∀ z, deriv (affChart a b) z = a := fun z => by
    have h : HasDerivAt (affChart a b) (a * 1) z := ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
    simpa using h.deriv
  have hn : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  refine ⟨P, fun h φ => ?_, fun φ z => ?_⟩
  · unfold chg
    rw [h2]
    simp only [corr, hd, hn]
  · by_cases hz : z ∈ points hWin
    · have := h4 φ z hz
      rwa [hd, hn] at this
    · have : affChart a b z ∉ points hWin := fun h => hz (by
        have h : 0 < (affChart a b z).im := h
        rw [S35S4B.aff_im] at h
        exact (pos_iff_pos_of_mul_pos h).1 ha)
      rw [test_off φ hz, test_off _ this, zero_mul]

/-- `h ∘ ρ`, written as a chart after a reflection. -/
def turn (γ : ℝ) (h : HField) : HField := flipFld (chg γ hWin (affChart 1 1) h)

theorem turn_eval (γ : ℝ) (φ : HTest) : ∃ ψ : HTest, (∀ z, ψ z = φ (rho z)) ∧ ∀ h, turn γ h φ = h ψ := by
  obtain ⟨P, h1, h2⟩ := aff_eval γ 1 one_pos
  obtain ⟨χ, h3, -⟩ := S03F3.flip_eval 0 φ
  refine ⟨P χ, fun z => ?_, fun h => ?_⟩
  · have := h2 χ (z - 1)
    rw [show affChart 1 1 (z - 1) = z by simp [affChart]] at this
    rw [one_pow, mul_one] at this
    rw [this, h3]
    congr 1
    simp [rho]
  · obtain ⟨χ', h3', h4⟩ := S03F3.flip_eval (chg γ hWin (affChart 1 1) h) φ
    have e : χ' = χ := by ext z; rw [h3, h3']
    subst e
    refine Eq.trans h4 ?_
    rw [h1]
    simp

theorem measurable_turn (γ : ℝ) : Measurable (turn γ) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  obtain ⟨ψ, -, h⟩ := turn_eval γ φ
  simp only [h]
  exact measurable_eval ψ

/-- A symmetric addition stays. -/
theorem turn_shift (γ : ℝ) {n : ℂ → ℝ} (hn : ContinuousOn n (points hWin)) (hs : ∀ z ∈ points hWin, n (rho z) = n z) (g : HField) (v : ℝ) :
    turn γ (shift (g + regular hWin n) v) = shift (turn γ g + regular hWin n) v := by
  have hl := hn.locallyIntegrableOn hWin.isOpen.measurableSet (μ := volume)
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, h1, h2⟩ := turn_eval γ φ
  rw [h2, shift_eval, shift_eval, S03S2.add_app, S03S2.add_app, h2, S03F4.regular_eval hl, S03F4.regular_eval hl]
  congr 1
  · congr 1
    rw [← integral_rho fun z => n z * φ z]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ points hWin
    · simp only [h1, hs z hz]
    · simp only [← h1, test_off ψ hz, mul_zero]
  · congr 1
    rw [← integral_rho φ]
    exact integral_congr_ae (ae_of_all _ h1)

/-! ## The symmetric test -/

theorem exists_test : ∃ φ : HTest, ∫ z, φ z = 1 ∧ ∀ z, φ (rho z) = φ z := by
  refine ⟨S10.edT 0 (1 / 2), ?_, fun z => ?_⟩
  · simp only [S10.edT_coe]
    have := S03A1A.integral_atScale edgeBump ((1 / 2 : ℝ) : ℂ) 0 fun _ => 1
    simpa [S10.edgeBump_integral] using this
  · rw [S10.edT_coe, S10.edT_coe]
    unfold atScale
    congr 1
    rw [← S04C1.edge_flip]
    congr 1
    simp only [rho, Real.exp_zero, Complex.ofReal_one, one_mul, star_sub, star_star, star_one]
    apply Complex.ext <;> simp
    ring

theorem kerH_rho (z w : ℂ) : kerH (rho z) (rho w) = kerH z w := by
  unfold kerH
  rw [show rho z - rho w = -star (z - w) by simp [rho], show rho z - star (rho w) = -star (z - star w) by simp [rho],
    norm_neg, norm_neg, norm_star, norm_star]

theorem potL_rho {φ : HTest} (hφ : ∀ z, φ (rho z) = φ z) (z : ℂ) : potL kerH φ (rho z) = potL kerH φ z := by
  unfold potL
  rw [← integral_rho fun w => kerH w (rho z) * φ w]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [kerH_rho, hφ]

/-- The law pinned by a symmetric test is symmetric. -/
theorem law_turn (γ : ℝ) {φ : HTest} (hφ : ∀ z, φ (rho z) = φ z) (hG : IsGaussField hWin (pinT kerH φ) (gaussField hWin (pinT kerH φ))) :
    (gaussField hWin (pinT kerH φ)).map (turn γ) = gaussField hWin (pinT kerH φ) := by
  refine IsGauss.map_eq (P := gaussField hWin (pinT kerH φ)) ⟨inferInstance, (measurable_turn γ).aemeasurable, fun χ => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := turn_eval γ χ
  simp only [h2]
  refine ((isGauss_id.2 hG).char ψ).trans ?_
  congr 1
  refine (S03F3.pair_change (f := rho) (φ := ψ) (ψ := χ) (K := pinT kerH φ) (K' := pinT kerH φ) (fun u => ?_) fun z w _ _ _ _ _ => ?_).symm
  · rw [← integral_rho fun y => u y * χ y]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [h1])
  · have e : ∀ z, potT kerH φ (rho z) = potT kerH φ z := fun z => by
      have := potL_rho hφ z
      simpa only [potT, potL, (ker_kerH hWin).symm] using this
    simp only [pinT, kerH_rho, e]

end MoT.S24N9A

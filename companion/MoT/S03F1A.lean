import MoT.S03F1Def

/-!
# F1, part A: the calculus of `pair` and the Gaussian pairings

For a symmetric kernel, integrable against tests (`Ker U K`), `pair K` is a symmetric bilinear form on
the tests; the pairings of a free field with neutral tests are jointly Gaussian with this covariance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

/-! ## Tests -/

theorem integrable_test {U : Window} (φ : Test U) : Integrable (φ : ℂ → ℝ) :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

theorem exists_bdd {U : Window} (φ : Test U) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |φ z| ≤ M := by
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

theorem exists_ball {U : Window} (φ : Test U) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z, R < ‖z‖ → φ z = 0 := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun z hz => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR h
  rw [mem_closedBall_zero_iff] at this
  exact absurd (this.trans (le_max_left _ _)) (not_le.2 hz)

theorem test_off {U : Window} (φ : Test U) {z : ℂ} (hz : z ∉ points U) : φ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)

/-! ## Kernels -/

/-- A symmetric kernel which is integrable against tests on `U`. -/
structure Ker (U : Window) (K : ℂ → ℂ → ℝ) : Prop where
  symm : ∀ z w, K z w = K w z
  int : ∀ φ ψ : Test U, Integrable (fun p : ℂ × ℂ => K p.1 p.2 * φ p.1 * ψ p.2) (volume.prod volume)

section Bilin
variable {U : Window} {K : ℂ → ℂ → ℝ}

theorem pair_prod (hK : Ker U K) (φ ψ : Test U) :
    pair K φ ψ = ∫ p : ℂ × ℂ, K p.1 p.2 * φ p.1 * ψ p.2 ∂(volume.prod volume) :=
  (integral_prod _ (hK.int φ ψ)).symm

theorem pair_symm (hK : Ker U K) (φ ψ : Test U) : pair K φ ψ = pair K ψ φ := by
  rw [pair_prod hK, pair_prod hK, ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [hK.symm]; ring

theorem pair_add_left (hK : Ker U K) (φ φ' ψ : Test U) :
    pair K (φ + φ' : Test U) ψ = pair K φ ψ + pair K φ' ψ := by
  rw [pair_prod hK, pair_prod hK, pair_prod hK, ← integral_add (hK.int φ ψ) (hK.int φ' ψ)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show K p.1 p.2 * (φ p.1 + φ' p.1) * ψ p.2 = _
  ring

theorem pair_smul_left (hK : Ker U K) (c : ℝ) (φ ψ : Test U) :
    pair K (c • φ : Test U) ψ = c * pair K φ ψ := by
  rw [pair_prod hK, pair_prod hK, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show K p.1 p.2 * (c * φ p.1) * ψ p.2 = _
  ring

/-- `pair K` as a bilinear form. -/
def form (hK : Ker U K) : LinearMap.BilinForm ℝ (Test U) :=
  LinearMap.mk₂ ℝ (fun φ ψ : Test U => pair K φ ψ) (pair_add_left hK) (pair_smul_left hK)
    (fun φ ψ ψ' => by
      rw [pair_symm hK, pair_add_left hK, pair_symm hK ψ, pair_symm hK ψ'])
    (fun c φ ψ => by rw [pair_symm hK, pair_smul_left hK, pair_symm hK ψ]; rfl)

theorem form_apply (hK : Ker U K) (φ ψ : Test U) : form hK φ ψ = pair K φ ψ := rfl

theorem pair_smul_smul (hK : Ker U K) (c : ℝ) (φ : Test U) :
    pair K (c • φ : Test U) (c • φ : Test U) = c ^ 2 * pair K φ φ := by
  simp only [← form_apply hK, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

theorem pair_sub_sub (hK : Ker U K) (φ ψ : Test U) :
    pair K (φ - ψ : Test U) (φ - ψ : Test U) = pair K φ φ - 2 * pair K φ ψ + pair K ψ ψ := by
  have h := pair_symm hK ψ φ
  simp only [← form_apply hK, map_sub, LinearMap.sub_apply] at h ⊢; linarith

theorem pair_add_add (hK : Ker U K) (φ ψ : Test U) :
    pair K (φ + ψ : Test U) (φ + ψ : Test U) = pair K φ φ + 2 * pair K φ ψ + pair K ψ ψ := by
  have h := pair_symm hK ψ φ
  simp only [← form_apply hK, map_add, LinearMap.add_apply] at h ⊢; linarith

end Bilin

/-! ## Characters -/

theorem cis_eq (u : ℝ) : cis u = Complex.exp ((u : ℂ) * Complex.I) := rfl

theorem charGaussian_zero (v : ℝ) : charGaussian 0 v = Complex.exp (-(v : ℂ) / 2) := by
  unfold charGaussian; congr 1; push_cast; ring

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

section Law
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The law of a real variable from its characters. -/
theorem law_of_char [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {V : ℝ}
    (hc : ∀ t : ℝ, ∫ ω, cis (t * X ω) ∂P = charGaussian 0 (t ^ 2 * V)) :
    0 ≤ V ∧ P.map X = gaussianReal 0 V.toNNReal := by
  have hV : 0 ≤ V := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
      (Eventually.of_forall fun ω => (norm_cis (1 * X ω)).le)
    rw [hc 1, charGaussian_zero, Complex.norm_exp, probReal_univ, one_mul, Real.exp_le_one_iff] at h1
    have : ((-(((1 : ℝ) ^ 2 * V : ℝ) : ℂ)) / 2).re = -V / 2 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
      ring
    rw [this] at h1; linarith
  refine ⟨hV, ?_⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map hX (by fun_prop), charFun_gaussianReal]
  have h2 := hc t
  rw [charGaussian_zero] at h2
  have h3 : (fun ω => cis (t * X ω)) = fun ω => Complex.exp ((t : ℂ) * (X ω : ℂ) * Complex.I) := by
    funext ω; rw [cis_eq]; push_cast; rfl
  rw [h3] at h2
  rw [h2]
  congr 1
  push_cast
  rw [Real.coe_toNNReal _ hV]
  ring

theorem moments_of_law {X : Ω → ℝ} (hX : AEMeasurable X P) {V : ℝ} (hV : 0 ≤ V)
    (hl : P.map X = gaussianReal 0 V.toNNReal) :
    MemLp X 2 P ∧ ∫ ω, X ω ∂P = 0 ∧ ∫ ω, X ω ^ 2 ∂P = V := by
  have h1 : MemLp (id : ℝ → ℝ) 2 (P.map X) := by rw [hl]; exact memLp_id_gaussianReal 2
  have h2 : MemLp X 2 P := (memLp_map_measure_iff aestronglyMeasurable_id hX).1 h1
  have h3 : ∫ ω, X ω ∂P = 0 := by
    have := integral_map (f := fun x : ℝ => x) hX aestronglyMeasurable_id
    rw [hl, integral_id_gaussianReal] at this
    exact this.symm
  refine ⟨h2, h3, ?_⟩
  have h4 : Var[X; P] = V := by
    have := variance_map (X := (id : ℝ → ℝ)) (μ := P) (Y := X) aemeasurable_id hX
    rw [hl, variance_id_gaussianReal, Real.coe_toNNReal _ hV] at this
    exact this.symm
  rw [variance_eq_integral hX, h3] at h4
  simpa using h4

end Law

end MoT.S03F1

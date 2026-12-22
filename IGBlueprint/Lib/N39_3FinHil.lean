import IGBlueprint.Lib.N39_3FinShift
import IGBlueprint.Lib.N25_2Dual
import InteractingSLE.GFF.LocalSets.GermZeroOne
import LQGMetric.Field.HeatKernelSquareGreen6

/-!
# Node 39.3: the energy space of the ring

`EH D` is the closure of the gradients of tests, `rz φ` the vector of the pairing with `φ`, `sub U` the closure of the gradients of
tests of `U`. `cov_sub_le`: the variance which is lost by the passage from `D` to `U` is at most the square norm of the part of `rz φ`
orthogonal to `sub U`. `hs_le`: a sum of square norms of projections is bounded through finite orthonormal families.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3

variable {D U : Window}

/-- The energy space. -/
abbrev EH (D : Window) := gradClosure (D : Set ℂ) (zeroSpace (D : Set ℂ))

/-- The vector of the pairing with `φ`. -/
def rz (φ : Test D) : EH D := ⟨zbRiesz D φ, zbRiesz_mem φ⟩

theorem exists_pos {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) : ∃ g ∈ zeroSpace O, 0 < dirichletEnergyOn O g :=
  exists_pos_energy_zeroSpace_m7d hO hne

theorem rz_inner (hD : ZBAdmissible D) (hne : (points D).Nonempty) (φ : Test D) (f : zsSub (D : Set ℂ)) :
    ⟪rz φ, gradLin D f⟫ = ∫ x, f.1 x * φ x :=
  inner_zbRiesz_gradFeat hD (exists_pos D.isOpen hne) φ f.2

theorem cov_eq (hD : ZBAdmissible D) (φ ψ : Test D) : greenCov (points D) φ ψ = ⟪rz φ, rz ψ⟫ :=
  zeroGFFTestCov_eq_inner hD φ ψ

theorem lin_inner (f g : zsSub (D : Set ℂ)) : ⟪gradLin D f, gradLin D g⟫ = (2 * π)⁻¹ * ∫ z, gradInner f.1 g.1 z := by
  have hV := isDNSpace_zeroSpace (D : Set ℂ)
  refine (HeatSq.inner_gradFeat_eq (memLp_gradVal (hV.smooth _ f.2) (hV.energy _ f.2))
    (memLp_gradVal (hV.smooth _ g.2) (hV.energy _ g.2))).trans ?_
  congr 1
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  unfold gradInner
  rw [fderiv_of_notMem_tsupport ℝ fun h' => hx (f.2.2.2 h')]
  exact (by simp : (0 : ℂ →L[ℝ] ℝ) 1 * fderiv ℝ g.1 x 1 + (0 : ℂ →L[ℝ] ℝ) Complex.I * fderiv ℝ g.1 x Complex.I = 0)

theorem lin_norm (f : zsSub (D : Set ℂ)) : ‖gradLin D f‖ ^ 2 = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f.1 z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lin_inner]
  simp only [norm_fderiv_sq_eq_gradInner]

/-- A test of a smaller window. -/
def inc (hU : U ≤ D) (f : zsSub (U : Set ℂ)) : zsSub (D : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hU⟩

/-- The gradients of the tests of `U`. -/
def sub (hU : U ≤ D) : Submodule ℝ (EH D) :=
  (Submodule.span ℝ (range fun f : zsSub (U : Set ℂ) => gradLin D (inc hU f))).topologicalClosure

instance (hU : U ≤ D) : CompleteSpace (sub hU) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem inc_mem (hU : U ≤ D) (f : zsSub (U : Set ℂ)) : gradLin D (inc hU f) ∈ sub hU :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)

/-- A closed property of the gradients of tests of `U` holds on `sub U`. -/
theorem sub_ind (hU : U ≤ D) {S : Set (EH D)} (hS : IsClosed S) (h : ∀ f, gradLin D (inc hU f) ∈ S) {w : EH D}
    (hw : w ∈ sub hU) : w ∈ S := by
  have h1 : (Submodule.span ℝ (range fun f : zsSub (U : Set ℂ) => gradLin D (inc hU f)) : Set (EH D)) ⊆ S := by
    intro v hv
    have h2 : Submodule.span ℝ (range fun f : zsSub (U : Set ℂ) => gradLin D (inc hU f)) ≤
        LinearMap.range ((gradLin D).comp (⟨⟨inc hU, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : zsSub (U : Set ℂ) →ₗ[ℝ] zsSub (D : Set ℂ))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨f, rfl⟩
      exact ⟨f, rfl⟩
    obtain ⟨f, rfl⟩ := h2 hv
    exact h f
  exact closure_minimal h1 hS (by rw [← Submodule.topologicalClosure_coe]; exact hw)

/-- The variance in `U` dominates every test of `U`. -/
theorem cov_ge (hD : ZBAdmissible D) (hU : U ≤ D) (φ : Test D) (f : zsSub (U : Set ℂ)) :
    2 * (∫ x, f.1 x * φ x) - (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f.1 z‖ ^ 2 ≤ greenCov (points U) φ φ := by
  have hV := isDNSpace_zeroSpace (U : Set ℂ)
  have h2 : greenCov (points U) φ φ = ⟪rieszFun U ((U : Set ℂ).indicator φ), rieszFun U ((U : Set ℂ).indicator φ)⟫ := by
    rw [← InteractingSLE.GFF.zeroGFFTestCov_indicator_eq_inner hD hU, InteractingSLE.GFF.zeroGFFTestCov_indicator U φ.continuous
      φ.hasCompactSupport φ.continuous φ.hasCompactSupport]
    rfl
  rw [h2]
  by_cases hne : (U : Set ℂ).Nonempty
  swap
  · have h0 : f.1 = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport fun h => hne ⟨x, f.2.2.2 h⟩
    have h1 : ∀ x : ℂ, fderiv ℝ (0 : ℂ → ℝ) x = 0 := fun x => fderiv_const_apply 0
    rw [h0]
    simp only [Pi.zero_apply, zero_mul, integral_zero, h1, norm_zero]
    have := real_inner_self_nonneg (x := rieszFun U ((U : Set ℂ).indicator φ))
    simpa only [mul_zero, zero_pow two_ne_zero, integral_zero, sub_zero] using this
  have hpos := exists_pos U.isOpen hne
  have hρ : Measurable ((U : Set ℂ).indicator φ) := φ.continuous.measurable.indicator U.isOpen.measurableSet
  have a1 := InteractingSLE.GFF.isAdmissibleDual_testMeasPos_indicator hD hU φ
  have a2 := InteractingSLE.GFF.isAdmissibleDual_testMeasNeg_indicator hD hU φ
  have h3 : ⟪rieszFun U ((U : Set ℂ).indicator φ), gradFeat U f.1⟫ = ∫ x, f.1 x * φ x := by
    rw [rieszFun, inner_sub_left, pair_rieszVec hV a1 hpos f.1 f.2, pair_rieszVec hV a2 hpos f.1 f.2,
      integral_testMeasPos_K3 hρ, integral_testMeasNeg_K3 hρ, ← integral_sub]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      change max _ 0 * f.1 x - max (-_) 0 * f.1 x = _
      rw [← sub_mul, max_sub_max_neg_K3]
      by_cases hx : x ∈ (U : Set ℂ)
      · rw [indicator_of_mem hx, mul_comm]
      · have : f.1 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (f.2.2.2 h)
        rw [this, mul_zero]
        exact (by rw [this, zero_mul] : (0 : ℝ) = f.1 x * φ x)
    all_goals
      have e : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Integrable fun x => max (ε * (U : Set ℂ).indicator φ x) 0 * f.1 x := by
        intro ε _
        have e1 : (fun x => max (ε * (U : Set ℂ).indicator φ x) 0 * f.1 x) = fun x => max (ε * φ x) 0 * f.1 x := by
          funext x
          by_cases hx : x ∈ (U : Set ℂ)
          · rw [indicator_of_mem hx]
          · have : f.1 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (f.2.2.2 h)
            rw [this, mul_zero, mul_zero]
        rw [e1]
        exact ((((continuous_const.mul φ.continuous).max continuous_const)).mul f.2.1.continuous).integrable_of_hasCompactSupport
          f.2.2.1.mul_left
    · simpa using e 1 (Or.inl rfl)
    · simpa using e (-1) (Or.inr rfl)
  have h4 : ‖gradFeat (U : Set ℂ) f.1‖ ^ 2 = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f.1 z‖ ^ 2 := lin_norm f
  rw [← h3, ← h4, real_inner_self_eq_norm_sq]
  have h5 := norm_sub_sq_real (rieszFun U ((U : Set ℂ).indicator φ)) (gradFeat (U : Set ℂ) f.1)
  nlinarith [sq_nonneg ‖rieszFun U ((U : Set ℂ).indicator φ) - gradFeat (U : Set ℂ) f.1‖]

/-- **The loss of variance.** -/
theorem cov_sub_le (hD : ZBAdmissible D) (hne : (points D).Nonempty) (hU : U ≤ D) (φ : Test D) :
    greenCov (points D) φ φ - greenCov (points U) φ φ ≤ ‖(sub hU)ᗮ.starProjection (rz φ)‖ ^ 2 := by
  have h1 : (sub hU).starProjection (rz φ) ∈ {w : EH D | 2 * ⟪rz φ, w⟫ - ‖w‖ ^ 2 ≤ greenCov (points U) φ φ} := by
    refine sub_ind hU ?_ (fun f => ?_) (Submodule.starProjection_apply_mem _ _)
    · exact isClosed_le (by fun_prop) continuous_const
    · change 2 * ⟪rz φ, gradLin D (inc hU f)⟫ - ‖gradLin D (inc hU f)‖ ^ 2 ≤ _
      rw [rz_inner hD hne, lin_norm]
      exact cov_ge hD hU φ f
  have h2 : ⟪rz φ, (sub hU).starProjection (rz φ)⟫ = ‖(sub hU).starProjection (rz φ)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  have h3 := Submodule.norm_sq_eq_add_norm_sq_starProjection (rz φ) (sub hU)
  rw [cov_eq hD, real_inner_self_eq_norm_sq]
  have h4 : 2 * ⟪rz φ, (sub hU).starProjection (rz φ)⟫ - ‖(sub hU).starProjection (rz φ)‖ ^ 2 ≤ greenCov (points U) φ φ := h1
  rw [h2] at h4
  linarith

/-- **A sum of square norms of projections.** -/
theorem hs_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (M : Submodule ℝ H)
    [M.HasOrthogonalProjection] {m : ℕ} (v : Fin m → H) {B : ℝ}
    (h : ∀ (n : ℕ) (e : Fin n → H), Orthonormal ℝ e → (∀ l, e l ∈ M) → ∑ l, ∑ i, ⟪v i, e l⟫ ^ 2 ≤ B) :
    ∑ i, ‖M.starProjection (v i)‖ ^ 2 ≤ B := by
  let S : Submodule ℝ H := Submodule.span ℝ (range fun i => M.starProjection (v i))
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range _)
  let b := stdOrthonormalBasis ℝ S
  have hSM : S ≤ M := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Submodule.starProjection_apply_mem _ _)
  have h1 := h _ (fun l => (b l : H)) (b.orthonormal.comp_linearIsometry S.subtypeₗᵢ) fun l => hSM (b l).2
  refine le_trans (le_of_eq ?_) h1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let p : S := ⟨M.starProjection (v i), Submodule.subset_span ⟨i, rfl⟩⟩
  have h2 := b.sum_sq_norm_inner_right p
  have h3 : ‖p‖ = ‖M.starProjection (v i)‖ := rfl
  rw [← h3, ← h2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  congr 1
  change ⟪(b l : H), M.starProjection (v i)⟫ = _
  rw [real_inner_comm, Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (hSM (b l).2)]

end IGBlueprint.Lib.N39_3Fin

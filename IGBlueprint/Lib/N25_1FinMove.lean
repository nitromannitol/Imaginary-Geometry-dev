import IGBlueprint.Lib.N25_1FinFd
import IGBlueprint.Lib.N30_2Around
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N22_1FinGreenB

/-!
# Node 25.1: conditional means seen from a seed give weights that do not see the far field

Tests are moved to the coordinate centred at a seed. If the moved field is conditionally Gaussian
given `G`, with the Green variance of an open set `A x` which contains the complement of `T`, then
the indicators of events of `G` satisfy `FarW` off `T` (`far_of_moved`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  QuantumZipper QuantumZipper.K3
open N21_2Fin (IsPush)
open scoped Laplacian

/-! ### Admissibility from an anchor -/

theorem adm_of_anch {A : Opens ℂ} (hA : N22_1Fin.Anch A) : ZBAdmissible A := by
  have key : ∀ φ : TestOn A, IsAdmissibleDual A (zeroSpace A) (testMeasPos φ) := fun φ => by
    have h1 := N22_1Fin.anch_pos hA (extC A φ)
    have e : (testMeasPos (extC A φ)).restrict A = testMeasPos φ := by
      have h2 : testMeasPos (extC A φ) = testMeasPos φ := by
        have : (extC A φ : ℂ → ℝ) = φ := coe_extC φ
        rw [this]
      rw [h2]
      refine Measure.restrict_eq_self_of_ae_mem ?_
      have h3 : ∀ᵐ x ∂testMeasPos φ, x ∈ tsupport φ := testMeasPos_compl_tsupport φ
      exact h3.mono fun x hx => φ.tsupport_subset hx
    rwa [e] at h1
  refine fun φ => ⟨key φ, ?_⟩
  have h1 := key (-φ)
  exact h1

/-! ### Moved windows and tests -/

theorem mem_around {U : Window} {z w : ℂ} : w ∈ points (around U z) ↔ w + z ∈ points U := by
  unfold around
  split_ifs with h
  · subst h; exact ⟨fun _ => trivial, fun _ => trivial⟩
  · have ho : IsOpen {w : ℂ | w + z ∈ points U} :=
      U.isOpen.preimage (continuous_id.add continuous_const)
    show w ∈ interior _ ↔ _
    rw [ho.interior_eq]; rfl

variable {U : Window} {z : ℂ}

theorem tsupport_mv (f : ℂ → ℝ) : tsupport (fun w => f (w + z)) = (· + z) ⁻¹' tsupport f :=
  N30_2Around.tsupport_translate f z

/-- The test read in the coordinate centred at `z`. -/
def mv (z : ℂ) (χ : Test U) : Test (around U z) :=
  ⟨fun w => χ (w + z), χ.contDiff.comp (contDiff_id.add contDiff_const),
    χ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight z), by
      rw [tsupport_mv]
      exact fun w hw => mem_around.2 (χ.tsupport_subset hw)⟩

theorem mv_apply (χ : Test U) (w : ℂ) : mv z χ w = χ (w + z) := rfl

theorem mass_mv (χ : Test U) : mass (mv z χ) = mass χ :=
  integral_add_right_eq_self (fun w => χ w) z

theorem mv_add (χ ψ : Test U) : mv z (χ + ψ) = mv z χ + mv z ψ := by ext w; rfl

theorem resonant_mv {r : ℝ} {χ : Test U} (h : resonant r χ) : resonant r (mv z χ) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [mass_mv]; exact hn⟩

theorem moveField_mv (c : ℝ) (h : Fld U) (χ : Test U) :
    moveField (around U z) z c h (mv z χ) = h χ + c * mass χ := by
  have hd : ∀ w : ℂ, HasDerivAt (fun w : ℂ => w + z) 1 w := fun w => (hasDerivAt_id w).add_const z
  have hp : IsPush (fun w => w + z) (around U z) (mv z χ) χ := by
    refine ⟨fun y hy => ?_, fun w _ => ?_⟩
    · refine image_eq_zero_of_notMem_tsupport fun h => hy ⟨y - z, ?_, sub_add_cancel y z⟩
      exact mem_around.2 (by rw [sub_add_cancel]; exact χ.tsupport_subset h)
    · rw [(hd w).deriv, norm_one, one_pow, mul_one]; rfl
  have h1 := hp.apply (g := fun _ => c) (fun w _ => (hd w).differentiableAt.differentiableWithinAt)
    (add_left_injective z).injOn (fun w hw => mem_around.1 hw) continuousOn_const h
  refine h1.trans ?_
  rw [integral_const_mul]
  congr 2
  exact mass_mv χ

/-- A compactly supported smooth function read in the moved coordinate. -/
def mvz {W W' : Set ℂ} (z : ℂ) (hW : ∀ w, w + z ∈ W → w ∈ W') (f : zsSub W) : zsSub W' :=
  ⟨fun w => f.1 (w + z), f.2.1.comp (contDiff_id.add contDiff_const),
    f.2.2.1.comp_homeomorph (Homeomorph.addRight z), by
      show tsupport (fun w => f.1 (w + z)) ⊆ W'
      rw [tsupport_mv]
      exact fun w hw => hW w (f.2.2.2 hw)⟩

theorem norm_gd_mvz {W W' : Set ℂ} (hW : ∀ w, w + z ∈ W → w ∈ W') (f : zsSub W) :
    ‖gd (up (mvz z hW f))‖ ^ 2 = ‖gd (up f)‖ ^ 2 := by
  rw [norm_gd_sq, norm_gd_sq]
  show gradEnergy (fun w => f.1 (w + z)) = gradEnergy f.1
  unfold gradEnergy
  simp_rw [fderiv_comp_add_right]
  exact congrArg ((2 * π)⁻¹ * ·) (integral_add_right_eq_self (μ := (volume : Measure ℂ))
    (fun x => ‖fderiv ℝ f.1 x‖ ^ 2) z)

theorem cmTest_mvz {W W' : Set ℂ} (hW : ∀ w, w + z ∈ W → w ∈ W') (f : zsSub W) (w : ℂ) :
    cmTest (zsTest (mvz z hW f).2) w = cmTest (zsTest f.2) (w + z) := by
  show -(2 * π)⁻¹ * Δ (fun w => f.1 (w + z)) w =
    -(2 * π)⁻¹ * Δ f.1 (w + z)
  congr 1
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_comp_add_right]

/-! ### The algebra of one translation -/

theorem charGaussian_split (a c v s e : ℝ) : charGaussian (a + c) (v + 2 * s + e) =
    cis c * ((Real.exp (-(e / 2) - s) : ℝ) : ℂ) * charGaussian a v := by
  unfold charGaussian cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- Adding a Dirichlet test in the domain. -/
theorem greenCov_add_lap {A : Opens ℂ} (hA : ZBAdmissible A) (χ : TestC) (f : zsSub (A : Set ℂ)) :
    greenCov (A : Set ℂ) (χ + cmTest (zsTest f.2) : TestC) (χ + cmTest (zsTest f.2) : TestC) =
      greenCov (A : Set ℂ) χ χ + 2 * (∫ w, χ w * f.1 w) + ‖gd (up f)‖ ^ 2 := by
  rw [← norm_rv_sq hA, ← norm_rv_sq hA, rv_add hA, rv_lap hA, norm_add_sq_real, inner_rv_gd hA]

end IGBlueprint.Lib.N25_1Fin

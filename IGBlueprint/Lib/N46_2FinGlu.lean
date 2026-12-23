import IGBlueprint.Lib.N46_2FinCut
import IGBlueprint.Lib.N46_2FinTes
import IGBlueprint.Lib.N29_8PlaneGreen

/-!
# Node 46.2: gluing conditional means, and tests of a subwindow

`glue`: a conditional mean from its values on countably many known events. `green_congr`: the Green form of a window sees a test only
on the window. `up`: a test of a window as a test of the plane; `rem_up`, `coeff_up`, `orth_up`: remainder, coefficients and energies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5FinPrj (cmb)

section Glue
variable {Ω ι : Type} {J : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Gluing.** -/
theorem glue [IsFiniteMeasure P] [Countable ι] {E : Set Ω} (hJ : J ≤ mΩ) {H : ι → MeasurableSpace Ω}
    (hH : ∀ k, H k ≤ mΩ) {S : ι → Set Ω} (hc : ∀ᵐ g ∂P, g ∈ E ↔ ∃ k, g ∈ S k) (hS : ∀ k, MeasurableSet (S k))
    (hd : ∀ k l, k ≠ l → Disjoint (S k) (S l))
    (hk : ∀ k D, MeasurableSet[J] D → Known P (H k) (D ∩ S k)) {Y R : Ω → ℂ} {y : ι → Ω → ℂ} (hY : Integrable Y P)
    (hy : ∀ k, Integrable (y k) P) (hYy : ∀ k, ∀ᵐ g ∂P, g ∈ S k → Y g = y k g) (hRi : Integrable R P)
    (hR : AEStronglyMeasurable[J] R (P.restrict E)) (h : ∀ k, ∀ᵐ g ∂P, g ∈ S k → (P[y k | H k]) g = R g) :
    (P.restrict E)[Y | J] =ᵐ[P.restrict E] R := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hJ hY.restrict (fun _ _ _ => hRi.restrict.integrableOn) (fun D hD _ => ?_) hR).symm
  have hDm := hJ _ hD
  rw [Measure.restrict_restrict hDm]
  have e : (D ∩ E : Set Ω) =ᵐ[P] ⋃ k, D ∩ S k := by
    filter_upwards [hc] with g hg
    refine propext ?_
    show g ∈ D ∧ g ∈ E ↔ g ∈ ⋃ k, D ∩ S k
    rw [hg, mem_iUnion]; exact ⟨fun ⟨a, k, b⟩ => ⟨k, a, b⟩, fun ⟨k, a, b⟩ => ⟨a, k, b⟩⟩
  rw [setIntegral_congr_set e, setIntegral_congr_set e]
  have hdd : Pairwise (Function.onFun Disjoint fun k => D ∩ S k) := fun k l hkl =>
    (hd k l hkl).mono inter_subset_right inter_subset_right
  rw [integral_iUnion (fun k => hDm.inter (hS k)) hdd hRi.integrableOn, integral_iUnion (fun k => hDm.inter (hS k)) hdd hY.integrableOn]
  refine tsum_congr fun k => ?_
  obtain ⟨C, hC, h1⟩ := hk k D hD
  have h2 : (D ∩ S k : Set Ω) =ᵐ[P] C := h1.mono fun _ h => propext h
  have h3 : ∫ g in D ∩ S k, Y g ∂P = ∫ g in D ∩ S k, y k g ∂P :=
    setIntegral_congr_ae (hDm.inter (hS k)) ((hYy k).mono fun g h hg => h hg.2)
  rw [h3, setIntegral_congr_set h2, setIntegral_congr_set h2, ← setIntegral_condExp (hH k) (hy k) hC]
  refine setIntegral_congr_ae (hH k _ hC) ?_
  filter_upwards [h k, h1] with g a b hg
  exact (a (b.2 hg).2).symm

end Glue

/-! ### The Green form -/

theorem green_congr {W : Window} (hW : LQGMetric.ZBAdmissible W) {φ ψ : PlaneTest} (h : ∀ z ∈ points W, φ z = ψ z) :
    greenCov (points W) φ φ = greenCov (points W) ψ ψ := by
  have h1 := N25_1Fin.norm_rv_sq hW φ
  have h2 := N25_1Fin.norm_rv_sq hW ψ
  rw [N25_1Fin.rv_congr hW h] at h1
  exact h1.symm.trans h2

theorem green_nonneg {W : Window} (hW : LQGMetric.ZBAdmissible W) (φ : PlaneTest) : 0 ≤ greenCov (points W) φ φ := by
  have h1 := N25_1Fin.norm_rv_sq hW φ
  rw [← show _ = greenCov (points W) φ φ from h1]; positivity

/-! ### Tests of a subwindow -/

variable {O : Window}

/-- A test of a window as a test of the plane. -/
def up (φ : Test O) : PlaneTest := asTest ⊤ φ

theorem up_apply (φ : Test O) (z : ℂ) : up φ z = φ z := by
  unfold up
  rw [N2_3R.asTest_eq le_top]
  simp [N2_3R.incl, TestFunction.monoCLM_apply]

theorem coe_up (φ : Test O) : (up φ : ℂ → ℝ) = φ := funext (up_apply φ)

theorem tsupport_up (φ : Test O) : tsupport (up φ) = tsupport φ := by rw [coe_up]

theorem res_apply (T : PlaneField) (φ : Test O) : restrictField O T φ = T (up φ) := N2_3R.restrictField_apply le_top T φ

theorem dir_up (φ : Test O) : up (dirTest φ) = dirTest (up φ) := by
  refine N26_1Fin.test_ext fun z => ?_
  let f : LQGMetric.MarkovZB.zsSub (O : Set ℂ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  have h1 : dirTest φ = LQGMetric.MarkovHarm.cmTestOn f := N26_1Fin.asTest_negLap f
  have h2 : dirTest (up φ) = LQGMetric.MarkovHarm.cmTestOn (N34_5FinPrj.dz (up φ)) := N26_1Fin.asTest_negLap (N34_5FinPrj.dz (up φ))
  rw [up_apply, h1, h2, N26_1Fin.coe_cmTestOn, N26_1Fin.coe_cmTestOn]
  show negLap (φ : ℂ → ℝ) z = negLap (up φ : ℂ → ℝ) z
  rw [coe_up]

variable {n : ℕ} {v : Fin n → Test O}

theorem energy_top {f : ℂ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) f) (h2 : HasCompactSupport f) (h3 : tsupport f ⊆ points O) :
    energy (points O) f = energy (points ⊤) f :=
  (LQGMetric.MarkovZB.gradEnergy_eq_dirichletEnergyOn O ⟨h1, h2, h3⟩).symm.trans
    (LQGMetric.MarkovZB.gradEnergy_eq_dirichletEnergyOn ⊤ ⟨h1, h2, subset_univ _⟩)

theorem orth_up (hv : OrthonormalTests v) : OrthonormalTests fun i => up (v i) := fun i j => by
  rw [← hv i j]
  unfold dirPair
  simp only [coe_up]
  have h : ∀ φ : Test O, energy (points O) φ = energy (points ⊤) φ := fun φ => energy_top φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  rw [← h, ← h, show ((v i : ℂ → ℝ) + (v j : ℂ → ℝ)) = (v i + v j : Test O) from rfl, ← h]

theorem coeff_up (T : PlaneField) (i : Fin n) : coefficients v 0 (restrictField O T) i = coefficients (fun i => up (v i)) 0 T i := by
  rw [N34_5FinPrj.coeff_eq]
  have h : regular O (0 : ℂ → ℝ) = 0 := N25_2.regular_zero O
  rw [coefficients, h, sub_zero, res_apply, dir_up]

theorem rem_up (T : PlaneField) : remainder v 0 (restrictField O T) = restrictField O (remainder (fun i => up (v i)) 0 T) := by
  refine N25_2.fld_ext fun φ => ?_
  rw [res_apply, N34_5FinPrj.rem_eq]
  simp only [remainder, coeff_up]
  rw [_root_.sub_apply, _root_.sum_apply, res_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [N34_5FinPrj.coeff_eq, _root_.smul_apply, smul_eq_mul,
    N25_2.regular_apply ((v i).continuous.continuousOn.locallyIntegrableOn O.isOpen.measurableSet)]
  simp only [up_apply]

/-- A field given back from the outside of the disk, on a test which vanishes on the disk. -/
theorem ext_reg {i : ℕ} (e : Ext i) {ψ : PlaneTest} (h : ∀ z ∈ points (disk i), ψ z = 0) (T : PlaneField) :
    e.map (restrictField (site i) (T + regular ⊤ ψ)) = e.map (restrictField (site i) T) + regular ⊤ ψ := by
  refine N25_2.fld_ext fun φ => ?_
  show restrictField (site i) (T + regular ⊤ ψ) (e.L φ) = restrictField (site i) T (e.L φ) + regular ⊤ ψ φ
  rw [res_apply, res_apply]
  show T _ + regular ⊤ ψ _ = _
  rw [N34_5FinPrj.reg_test, N34_5FinPrj.reg_test]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show ψ z * up (e.L φ) z = ψ z * φ z
  by_cases hz : z ∈ points (disk i)
  · rw [h z hz, zero_mul, zero_mul]
  · rw [up_apply, e.same φ z hz]

end IGBlueprint.Lib.N46_2Fin

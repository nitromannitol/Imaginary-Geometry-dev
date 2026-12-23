import IGBlueprint.Lib.N24_1FinMem
import IGBlueprint.Lib.N29_8FinProj

/-!
# Node 48.3, `StageStep`: projection identities from the projection test

`proj_half`: `ProjectionTest` on the half-plane gives the projection identity for one direction on each known event on which the support of the
direction survives. The proof is that of `projIndep_F0` in node 24.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N48_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open QuantumZipper (dirichletEnergyOn)
open LQGMetric.MarkovZB (zsSub)
open InteractingSLE.LocalSets (lapTest)
open InteractingSLE.Restart.DomainMarkov
open InteractingSLE.Coupling (projFactor)

/-- A direction as a test of the half-plane. -/
def dirH {V : Window} (hV : (V : Set ℂ) ⊆ H) (f : zsSub (V : Set ℂ)) : HTest := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hV⟩

theorem dirTest_val (v : HTest) (z : ℂ) : dirTest v z = negLap v z := by
  rw [N2_2Integrand.dirTest_eq_lapTest v (V := hWin) le_rfl v.tsupport_subset, negLap_of_mem (U := hWin) subset_rfl]

theorem dirTest_sm (s : ℝ) (v : HTest) : dirTest (s • v) = s • dirTest v := by
  refine DFunLike.ext _ _ fun z => ?_
  show dirTest (s • v) z = s * dirTest v z
  rw [dirTest_val, dirTest_val, N2_2Integrand.negLap_eq ((s • v).contDiff.of_le (by norm_cast)), N2_2Integrand.negLap_eq (v.contDiff.of_le (by norm_cast)),
    show ((s • v : HTest) : ℂ → ℝ) = s • (v : ℂ → ℝ) from rfl,
    InnerProductSpace.laplacian_smul s ((v.contDiff.of_le (by norm_cast)).contDiffAt)]
  simp only [smul_eq_mul]; ring

/-- **The projection identity.** -/
theorem proj_half {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {h : Ω → HField} (hh : Measurable h) {m : ℂ → ℝ} (hmh : IsHarmonicDistOn (regular hWin m) QuantumZipper.H) {A : Ω → Set ℂ}
    (hPT : ProjectionTest P G h m A) {V : Window} (hV : (V : Set ℂ) ⊆ H) (f : zsSub (V : Set ℂ)) (Ξ : HTest) {E : Set Ω}
    (hE : MeasurableSet[G] E) (hES : ∀ᵐ ω ∂P, ω ∈ E → (V : Set ℂ) ⊆ A ω) :
    ∫ ω in E, cis (h ω (lapTest V f + Ξ)) ∂P = projFactor V f Ξ * ∫ ω in E, cis (h ω Ξ) ∂P := by
  have hcis : ∀ x : ℝ, cis x = Complex.exp (Complex.I * (x : ℂ)) := fun x => (N29_8Fin.cis_eq x).symm
  have hfd : Differentiable ℝ f.1 := f.2.1.differentiable (by simp)
  set d := dirH hV f with hd
  have hdc : (d : ℂ → ℝ) = f.1 := rfl
  have hdL : lapTest V f = dirTest d := (N2_2Integrand.dirTest_eq_lapTest d hV f.2.2.2).symm
  unfold projFactor
  rw [norm_grad hV f, inner_grad_cov hV f Ξ]
  have he0 : 0 ≤ dirichletEnergyOn H f.1 := by rw [← norm_grad hV f]; positivity
  rcases eq_or_lt_of_le he0 with h0 | hpos
  · have hf0' := QuantumZipper.K3.zeroSpace_eq_zero_of_energy_zero QuantumZipper.isOpen_H f.2.1 f.2.2.1 (f.2.2.2.trans hV) h0.symm
    have hf0 : f.1 = fun _ => 0 := by
      funext z
      by_cases hzH : z ∈ H
      · exact hf0' z hzH
      · exact image_eq_zero_of_notMem_tsupport fun h => hzH (hV (f.2.2.2 h))
    have hL : lapTest V f = 0 := by
      ext z
      rw [negLap_of_mem hV f z, hf0]
      simp [negLap, d2]
    have hI : ∫ w, f.1 w * Ξ w = 0 := by rw [hf0]; simp
    rw [← h0, hL, hI, zero_add]
    simp
  · set c := Real.sqrt (dirichletEnergyOn H f.1) with hc
    have hc0 : 0 < c := Real.sqrt_pos.2 hpos
    have hc2 : c ^ 2 = dirichletEnergyOn H f.1 := Real.sq_sqrt he0
    set v : HTest := c⁻¹ • d with hv
    set vv : Fin 1 → HTest := fun _ => v with hvv
    have hon : OrthonormalTests vv := fun i j => by
      rw [ite_eq_left (Subsingleton.elim i j)]
      have e2 : (v : ℂ → ℝ) + (v : ℂ → ℝ) = (2 * c⁻¹) • f.1 := by
        funext z; show c⁻¹ * f.1 z + c⁻¹ * f.1 z = 2 * c⁻¹ * f.1 z; ring
      show (dirichletEnergyOn H ((v : ℂ → ℝ) + v) - dirichletEnergyOn H v - dirichletEnergyOn H v) / 2 = 1
      rw [e2, show (v : ℂ → ℝ) = c⁻¹ • f.1 from rfl, energy_smul' H hfd, energy_smul' H hfd, ← hc2]
      field_simp
      norm_num
    set Y : Ω → ℝ := fun x => coefficients vv m (h x) 0 with hY
    set β := c⁻¹ * ∫ w, f.1 w * Ξ w with hβ
    set R : Ω → ℝ := fun x => remainder vv m (h x) Ξ with hR
    have hG' : G ⊔ observed (remainder vv m ∘ h) ≤ mΩ := sup_le hG ((N4_1.measurable_remainder vv m).comp hh).comap_le
    have hYm : Measurable Y := (measurable_pi_apply 0).comp ((N4_1.measurable_coefficients vv m).comp hh)
    have hRm : Measurable[G ⊔ observed (remainder vv m ∘ h)] R :=
      ((N25_2.measurable_eval Ξ).comp (comap_measurable (remainder vv m ∘ h))).mono le_sup_right le_rfl
    have hYf : ∀ x, h x (lapTest V f) = c * Y x := fun x => by
      rw [hdL, hY]
      show _ = c * coefficients vv m (h x) 0
      rw [N2_2Integrand.coefficients_eq vv m hmh]
      show _ = c * h x (dirTest (c⁻¹ • d))
      rw [dirTest_sm, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
    have hrv : regular hWin v Ξ = β := by
      rw [N2_2Integrand.regular_test, hβ, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show c⁻¹ * f.1 z * _ = _
      ring
    have hΞ : ∀ x, h x Ξ = β * Y x + R x := fun x => by
      have h1 : remainder vv m (h x) = h x - Y x • regular hWin v := by
        unfold remainder
        rw [Fin.sum_univ_one]
      rw [hR]
      show _ = β * Y x + remainder vv m (h x) Ξ
      rw [h1]
      show h x Ξ = β * Y x + (h x Ξ - Y x * regular hWin v Ξ)
      rw [hrv]; ring
    have hcond : ∀ u : ℝ, ∀ᵐ x ∂P, x ∈ E → P[fun x => cis (u * Y x) | G ⊔ observed (remainder vv m ∘ h)] x = charGaussian 0 (u ^ 2) := fun u => by
      have h1 := hPT 1 vv hon fun _ => u
      filter_upwards [h1, hES] with x h2 h3 hx
      have h4 := h2 fun _ => (tsupport_smul_subset_right (fun _ => c⁻¹) (d : ℂ → ℝ)).trans (f.2.2.2.trans (h3 hx))
      simpa only [Fin.sum_univ_one] using h4
    have key := proj_int hG' ((le_sup_left : G ≤ _) _ hE) hYm hRm hcond
    have e1 : ∀ x, h x (lapTest V f + Ξ) = (c + β) * Y x + R x := fun x => by
      rw [map_add, hYf, hΞ]; ring
    simp only [e1, hΞ, hcis]
    rw [key, key, ← mul_assoc]
    congr 1
    unfold charGaussian
    rw [← Complex.exp_add]
    congr 1
    have hcβ : c * β = ∫ w, f.1 w * Ξ w := by
      rw [hβ, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
    rw [← hcβ, ← hc2]
    push_cast; ring

end IGBlueprint.Lib.N48_3Fin

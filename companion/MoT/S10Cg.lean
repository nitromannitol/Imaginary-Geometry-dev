import MoT.S10Ce
import MoT.S10Cf

/-!
# S10, comparison, part g: one scale

`edD`: the pinned density of the edge average at scale `e^{-s}`; `cA`: the density of the coarse coordinate.
Comparison at `r = 2^{-k}` of `∫ f edD` with the approximating measure of the zipper library.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov foldedCircle radius)
open QuantumZipper.TwoRadius (TRLHyp trlD tiltY)
open QuantumZipper.BdryExist (bU bDens)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

namespace MoT.S10

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

/-- The pinned density of the edge average. -/
def edD (γ : ℝ) (G : Ω → HField) (R s t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(γ ^ 2 / 4) * (s + K0 / 2) + γ / 2 * (G ω (edT s t) - smp (G ω) (pn R)))

/-- The defect of the balayage energy. -/
def vD (s r : ℝ) : ℝ := Eb s r + 2 * Real.log r

/-- The density of the coarse coordinate, corrected to mean `R^{γ²/4}`. -/
def cA (γ : ℝ) (G : Ω → HField) (s r R t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(γ ^ 2 / 8) * vD s r + -(γ ^ 2 / 4) * Real.log (1 / r) + γ / 2 * cU G s r R t ω)

omit [MeasurableSpace Ω] in
theorem trlD_eq {γ s r R : ℝ} (hw : 0 ≤ 2 * s + K0 - Eb s r) (f : ℝ → ℝ) (t : ℝ) (ω : Ω) :
    Real.exp (-(γ ^ 2 / 8) * vD s r) * trlD γ f (fun _ => Real.log (1 / r))
      (fun _ => (2 * s + K0 - Eb s r).toNNReal) (cU G s r R) (cD G s r R) t ω =
      f t * cA γ G s r R t ω - f t * edD γ G R s t ω := by
  unfold trlD tiltY cA edD
  rw [Real.coe_toNNReal _ hw]
  have e1 : Real.exp (-(γ ^ 2 / 8) * vD s r + -(γ ^ 2 / 4) * Real.log (1 / r) + γ / 2 * cU G s r R t ω) =
      Real.exp (-(γ ^ 2 / 8) * vD s r) * Real.exp (-(γ ^ 2 / 4) * Real.log (1 / r) + γ / 2 * cU G s r R t ω) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(γ ^ 2 / 4) * (s + K0 / 2) + γ / 2 * (G ω (edT s t) - smp (G ω) (pn R))) =
      Real.exp (-(γ ^ 2 / 8) * vD s r) * (Real.exp (-(γ ^ 2 / 4) * Real.log (1 / r) + γ / 2 * cU G s r R t ω) *
        Real.exp (-(γ ^ 2 / 8 * (2 * s + K0 - Eb s r)) + γ / 2 * cD G s r R t ω)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [cD, vD, one_div, Real.log_inv]; ring
  rw [e1, e2]; ring

theorem bU_eq (hG : IsFree hWin kerH P G) (hm : Measurable G) (R : ℝ) (k : ℕ) (t : ℝ) :
    ∀ᵐ ω ∂P, bU (fun ω => smp (G ω)) R k t ω = df G (foldedCircle (t : ℂ) (radius k)) (pn R) ω := by
  have := hG.prob
  filter_upwards [QuantumZipper.BdryExist.avgReg_zField_ae_eq (smp_free hG hm) R k
    (show (t : ℂ) ∈ Hbar from (show (0 : ℝ) ≤ ((t : ℂ)).im by simp))] with ω h
  rw [bU, h, QuantumZipper.GaussTK.fcPairVal, df, pn, Complex.ofReal_zero]

/-- **The correction is close to the coarse density, in the mean, at each point.** -/
theorem cA_close (hG : IsFree hWin kerH P G) (hm : Measurable G) {γ s R t B : ℝ} {k : ℕ}
    (N : Near (eta s t) t (radius k) (3 / 4 * Real.exp (-s)) R) (hB : 0 < B)
    (hv : Real.exp (γ ^ 2 / 4 * vD s (radius k)) - 1 ≤ B ^ 2) :
    ∫ ω, |cA γ G s (radius k) R t ω - bDens γ (fun ω => smp (G ω)) R k t ω| ∂P ≤
      Real.exp (γ ^ 2 / 4 * Real.log R) * B := by
  have := hG.prob
  set r := radius k with hr
  have hr0 : 0 < r := N.hr
  have hbp : IsProbabilityMeasure (bet s r t) := N.probB
  have hbp0 : IsProbabilityMeasure (bet s r 0) := by
    have := N.hR; have := abs_nonneg t
    exact (near (R := R) N.lt (by simp; linarith)).probB
  set C := df G (foldedCircle (t : ℂ) r) (pn R) with hC
  set D := df G (bet s r t) (foldedCircle (t : ℂ) r) with hD
  -- laws
  have lC := df_law hG hm N.admF N.admP (by simp)
  rw [N.kd_pin N.admF inferInstance N.suppF, N.covF N.suppF] at lC
  have hBu : QuantumZipper.K3.bal t r (eta s t) univ = foldedCircle (t : ℂ) r univ := by
    have h1 : bet s r t univ = 1 := measure_univ
    exact h1.trans measure_univ.symm
  have lD := df_law hG hm N.admB N.admF hBu
  rw [N.kd_diff] at lD
  have hE : kernelCov neumannH (QuantumZipper.K3.bal t r (eta s t)) (QuantumZipper.K3.bal t r (eta s t)) +
      2 * Real.log r = vD s r := by rw [vD, Eb, ← bet_energy s r t]; rfl
  rw [hE] at lD
  have lD1 := lD.1
  replace lD : HasLaw D (gaussianReal 0 (vD s r).toNNReal) P := lD.2
  have hind : IndepFun D C P := by
    have h := df_indep hG (ι := Unit) N.admB N.admF hBu
      (c := fun _ => foldedCircle (t : ℂ) r) (d := fun _ => pn R) (fun _ => N.admF) (fun _ => N.admP)
      (fun _ => by simp) fun _ => N.kd_circ
    exact h.comp measurable_id (measurable_pi_apply ())
  -- the two factors
  set A : Ω → ℝ := fun ω => Real.exp (-(γ ^ 2 / 4) * Real.log (1 / r) + γ / 2 * C ω) with hA
  set Y : Ω → ℝ := fun ω => Real.exp (-(γ ^ 2 / 8) * vD s r + γ / 2 * D ω) with hY
  have gA : Integrable A P ∧ ∫ ω, A ω ∂P = _ := gexp lC.1 lC.2 (-(γ ^ 2 / 4) * Real.log (1 / r)) (γ / 2)
  have gY : Integrable Y P ∧ ∫ ω, Y ω ∂P = _ := gexp lD1 lD (-(γ ^ 2 / 8) * vD s r) (γ / 2)
  have gY2 := gexp lD1 lD (-(γ ^ 2 / 4) * vD s r) γ
  have eY : ∫ ω, Y ω ∂P = 1 := by
    rw [gY.2, ← Real.exp_zero]; congr 1; ring
  have hsq : ∀ ω, (Y ω - 1) ^ 2 = Real.exp (-(γ ^ 2 / 4) * vD s r + γ * D ω) - 2 * Y ω + 1 := by
    intro ω
    have : Real.exp (-(γ ^ 2 / 4) * vD s r + γ * D ω) = Y ω ^ 2 := by
      rw [hY, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; ring
  have iZ2 : Integrable (fun ω => (Y ω - 1) ^ 2) P := by
    simp_rw [hsq]
    exact (gY2.1.sub (gY.1.const_mul 2)).add (integrable_const _)
  have hZ : ∫ ω, |Y ω - 1| ∂P ≤ B := by
    have iZ : Integrable (fun ω => Y ω - 1) P := gY.1.sub (integrable_const _)
    refine mean_abs_le iZ iZ2 hB ?_
    simp_rw [hsq]
    have e := integral_add (gY2.1.sub (gY.1.const_mul 2)) (integrable_const (μ := P) (1 : ℝ))
    have e' := integral_sub gY2.1 (gY.1.const_mul 2)
    try simp only [Pi.sub_apply] at e
    try simp only [Pi.sub_apply] at e'
    rw [e, e', gY2.2, integral_const_mul, eY]
    have : -(γ ^ 2 / 4) * vD s r + γ ^ 2 * vD s r / 2 = γ ^ 2 / 4 * vD s r := by ring
    rw [this]; simp; linarith
  have key : ∀ᵐ ω ∂P, |cA γ G s r R t ω - bDens γ (fun ω => smp (G ω)) R k t ω| = |Y ω - 1| * A ω := by
    filter_upwards [bet_eval hG hm N R, bU_eq hG hm R k t] with ω h1 h2
    have hs : df G (bet s r t) (pn R) ω = D ω + C ω := by simp only [hD, hC, df]; ring
    have e1 : cA γ G s r R t ω = Y ω * A ω := by
      rw [cA, h1, hs, hY, hA, ← Real.exp_add]; congr 1; ring
    have e2 : bDens γ (fun ω => smp (G ω)) R k t ω = A ω := by
      rw [bDens, h2, hA, ← hr, Real.rpow_def_of_pos hr0, ← Real.exp_add, one_div, Real.log_inv]
      congr 1; ring
    rw [e1, e2, ← sub_one_mul, abs_mul, abs_of_pos (Real.exp_pos _ : 0 < A ω)]
  have hi : IndepFun (fun ω => |Y ω - 1|) A P := by
    have h := hind.comp (φ := fun x => |Real.exp (-(γ ^ 2 / 8) * vD s r + γ / 2 * x) - 1|)
      (ψ := fun x => Real.exp (-(γ ^ 2 / 4) * Real.log (1 / r) + γ / 2 * x)) (by fun_prop) (by fun_prop)
    exact h
  have eA : ∫ ω, A ω ∂P = Real.exp (γ ^ 2 / 4 * Real.log R) := by
    rw [gA.2]; congr 1; rw [one_div, Real.log_inv]; ring
  rw [integral_congr_ae key, hi.integral_fun_mul_eq_mul_integral
    (gY.1.sub (integrable_const _)).abs.aestronglyMeasurable gA.1.aestronglyMeasurable, eA, mul_comm]
  exact mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le

end MoT.S10

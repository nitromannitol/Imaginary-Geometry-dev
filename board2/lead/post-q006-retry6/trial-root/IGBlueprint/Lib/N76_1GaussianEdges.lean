import QuantumZipper.Proofs.GFF.ZeroRegBoundary
import IGBlueprint.Lib.N76_1ChainEvent

/-! Gaussian increment tails at a geometric threshold, and the common
full-measure event from the finite entropy bound. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N76_1GaussianEdges

/-- Variance at the fourth power of the threshold yields a
superexponential tail in the level. -/
theorem geometric_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω→ℝ} (hY : Measurable Y) {V : ℝ≥0} (hYlaw : P.map Y=gaussianReal 0 V)
    {C q : ℝ} (hC : 0<C) (hq : 0<q) (hq1 : q<1) (n : ℕ)
    (hV : (V:ℝ)≤C*(q^4)^n) :
    P.real {ω | q^n≤|Y ω|}≤2*Real.exp (-(1/(2*C))*((q^2)⁻¹)^n) := by
  let c := (C*(q^4)^n).toNNReal
  have hc : 0<C*(q^4)^n := mul_pos hC (pow_pos (pow_pos hq _) _)
  have hcoe : (c:ℝ)=C*(q^4)^n := Real.coe_toNNReal _ hc.le
  have hVc : V≤c := by
    have he : (V:ℝ)≤(c:ℝ) := by rw [hcoe]; exact hV
    exact_mod_cast he
  have ht := QuantumZipper.ZeroRegBdry.zrb_measureReal_abs_ge_le hY hYlaw hVc (pow_nonneg hq.le n)
  rw [hcoe] at ht
  refine ht.trans (le_of_eq ?_)
  apply congrArg (fun x : ℝ=>2*Real.exp x)
  have h4 : (q^4)^n=(q^n)^4 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have h2 : ((q^2)⁻¹)^n=((q^n)^2)⁻¹ := by rw [←inv_pow,←pow_mul,←pow_mul,Nat.mul_comm]
  rw [h4,h2]
  have hqn : q^n≠0 := pow_ne_zero _ hq.ne'
  field_simp

/-- A single almost-sure bound for all Gaussian edges of all finite
levels, with no independence assumption on those edges. -/
theorem ae_gaussian_edges {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℕ→Type*} [∀ n,Fintype (I n)] (D : (n : ℕ)→I n→Ω→ℝ)
    (hD : ∀ n i,Measurable (D n i)) (V : (n : ℕ)→I n→ℝ≥0)
    (hlaw : ∀ n i,P.map (D n i)=gaussianReal 0 (V n i)) {C q B : ℝ}
    (hC : 0<C) (hq : 0<q) (hq1 : q<1)
    (hvar : ∀ n i,(V n i:ℝ)≤C*(q^4)^n)
    (hcard : ∀ n,(Fintype.card (I n):ℝ)≤Real.exp (B*((n:ℝ)+1)^2)) :
    ∀ᵐ ω ∂P,∃ M : ℝ,0<M ∧ ∀ n i,|D n i ω|≤M*q^n := by
  have hq2 : 0<q^2 := pow_pos hq _
  have hr : 1<(q^2)⁻¹ := (one_lt_inv₀ hq2).2 (pow_lt_one₀ hq.le hq1 (by decide : (2:ℕ)≠0))
  exact N76_1ChainEvent.ae_net_event D (fun n=>q^n) (fun n=>pow_pos hq n)
    (by positivity : 0<1/(2*C)) hr hcard
    (fun n i=>geometric_tail (hD n i) (hlaw n i) hC hq hq1 n (hvar n i))

end IGBlueprint.Lib.N76_1GaussianEdges

#print axioms IGBlueprint.Lib.N76_1GaussianEdges.geometric_tail
#print axioms IGBlueprint.Lib.N76_1GaussianEdges.ae_gaussian_edges

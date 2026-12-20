import IGBlueprint.Lib.N35_2GapVariation

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

/-- The true scalar last-gap drift, retaining every labelled force. -/
def lastGapDrift (q μ : ℝ) (a : CircleWord) (r : Radial) (j : a.Idx) (u : ℝ) :=
  Real.cot (r.gap a j u.toNNReal/2)-q*μ+
    (∑ i : a.Idx, a.ρ i*Real.cot (r.gap a i u.toNNReal/2))/2

/-- Derivative of the finite-variation correction. -/
def lastVariation (a : CircleWord) (r : Radial) (j : a.Idx) (u : ℝ) :=
  (1/2:ℝ)*(∑ i : a.Idx, a.ρ i*gapDecrease r a i j u)

theorem lastGapDrift_eq (q μ : ℝ) (a : CircleWord) (r : Radial) (j : a.Idx) (u : ℝ) :
    lastGapDrift q μ a r j u = (1+a.total/2)*Real.cot (r.gap a j u.toNNReal/2)-q*μ+
      lastVariation a r j u := by
  unfold lastGapDrift lastVariation gapDecrease CircleWord.total
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul]
  ring

theorem intervalIntegrable_lastGapDrift {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hl : r.life = ⊤) (j : a.Idx) (T : ℝ≥0) :
    IntervalIntegrable (lastGapDrift q μ a r j) volume 0 T := by
  have hi (i : a.Idx) := GapContraction.intervalIntegrable_cot (passive_gap_of_global hs hl i).1
    ((hs.2 T (by simp [hl])).2.2.1 i).1
  unfold lastGapDrift
  exact ((hi j).sub intervalIntegrable_const).add
    (by have hh := IntervalIntegrable.sum (univ : Finset a.Idx) (fun i _ => (hi i).const_mul (a.ρ i)); simpa only [Finset.sum_fn] using hh.div_const 2)

theorem lastGap_integral_equation {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hB0 : B 0 = 0) (hl : r.life = ⊤) (j : a.Idx) (t : ℝ≥0) :
    r.gap a j t = a.gap j-Real.sqrt q*B t+
      ∫ u in (0:ℝ)..(t:ℝ), lastGapDrift q μ a r j u := by
  have hi (i : a.Idx) := GapContraction.intervalIntegrable_cot (passive_gap_of_global hs hl i).1
    ((hs.2 t (by simp [hl])).2.2.1 i).1
  have hsumi : IntervalIntegrable (fun u => ∑ i : a.Idx, a.ρ i*Real.cot (r.gap a i u.toNNReal/2)) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (univ : Finset a.Idx) (fun i _ => (hi i).const_mul (a.ρ i))
  unfold lastGapDrift
  rw [intervalIntegral.integral_add ((hi j).sub intervalIntegrable_const) (hsumi.div_const _),
    intervalIntegral.integral_sub (hi j) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_div,
    intervalIntegral.integral_finset_sum (fun i _ => (hi i).const_mul (a.ρ i))]
  simp only [intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul]
  change r.V j.val t+a.offset j-r.W t = a.v j+a.offset j-a.w-Real.sqrt q*B t+
    (cotInt (r.gap a j) t-(t:ℝ)*(q*μ)+(∑ i,a.ρ i*cotInt (r.gap a i) t)/2)
  rw [((hs.2 t (by simp [hl])).2.2.1 j).2,(hs.2 t (by simp [hl])).2.2.2]
  ring

end IGBlueprint.Lib.N35_2

import IGBlueprint.Lib.N76_8FinText
import IGBlueprint.Lib.N74_3Fin

/-!
# Node 76.8: the steps, and the assembly

Inputs: the law of the projected path (`TraceLaw8`), which comes from the first clause of 46.3 and finished steps of 53.5, and 74.0 for the pair of
walls. Nodes 46.1, 74.2 and 74.3 are not used. The steps, each of which stands alone:

* `CondStep`: given the reversed walls, the reversed chord is the unweighted chord between them (19.3).
* `PairStep`: the projected pair of walls keeps its law under the half turn (74.0).
* `WindStep`: the winding between the radii `e^{-n}` and `e^n` is asymptotically normal, for every variance and force (75.0).
* `ReadStep`: this winding does not change under inversion with reversal.
* `ParamStep`: so the parameters of a reversed law are the old ones.
* `SameStep`: with the old parameters the reversed law is a different law, since the path determines the chord and 19.4 fixes the weights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib

/-- The law of the projected path from eight on. -/
def TraceLaw8 : Prop := ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → conicalTraceLaw K p (highStrip K p)

/-- The walls in the section of the lower wall. -/
def bks (p : Seed) (x : WPField p.r) : Curve × Curve :=
  ((wallLines p (sectorWalls p (sectorField p x))).1.packedLine,(wallLines p (sectorWalls p (sectorField p x))).2.packedLine)

/-- The walls after the half turn. -/
def tks (p : Seed) (x : WPField p.r) : Curve × Curve := (logReverse (bks p x).2,logReverse (bks p x).1)

/-- The projection of a pair. -/
def prj2 (c : Curve × Curve) : Curve × Curve := (c.1.map expPacked,c.2.map expPacked)

/-- **Step 1. The reversed chord given the reversed walls.** -/
def CondStep : Prop := ∀ (K : ℝ) (p : Seed), 8 < K → p.sector K →
  Conditional (wpField p.r) (tks p) (fun x => logReverse (highStrip K p (sectorField p x)))
    (fun z J => ∃ f, occupiedBetween f z.1 z.2 ∧ J = inChart f (chordal K .bare))

/-- **Step 2. The projected pair of walls.** -/
def PairStep : Prop := IGBlueprint.Lib.N74_0Fin.Goal → ∀ (K : ℝ) (p : Seed), p.sector K →
  (wpField p.r).map (prj2 ∘ tks p) = (wpField p.r).map (prj2 ∘ bks p)

/-- **Step 3. The winding is asymptotically normal.** -/
def WindStep : Prop := ∀ K r b : ℝ, 0 < K → -2 < r → (∀ n : ℕ, AEMeasurable (fun A => windingReadout A n) (wpTrace K r b)) ∧
  ∃ N : Measure ℝ, NormalAt N 0 (4*K/(r+2)^2) ∧ WeakFor dist atTop
    (fun n : ℕ => (wpTrace K r b).map (fun A => (windingReadout A n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n))) N

/-- **Step 4. The winding of the inverted reversal.** -/
def ReadStep : Prop := ∀ A ∈ properCurves, ∀ n : ℕ, windingReadout (invertedReverse A) n = windingReadout A n

/-- **Step 5. The parameters.** -/
def ParamStep : Prop := WindStep → ReadStep → ∀ K r b r' b' : ℝ, 0 < K → -2 < r → -2 < r' →
  (wpTrace K r b).map invertedReverse = wpTrace K r' b' → r' = r ∧ b' = b

/-- **Step 6. The same parameters.** -/
def SameStep : Prop := TraceLaw8 → ∀ K ρ μ : ℝ, 8 < K → K/2-4 ≤ ρ → (wpTrace K ρ μ).map invertedReverse ≠ wpTrace K ρ μ

/-- The seed of the statement. -/
def sd (K ρ μ : ℝ) : Seed := ⟨dual K,(ρ+2)*lam K/lam (dual K)-2,-Real.sqrt K*μ⟩

theorem sd_sector {K ρ : ℝ} (μ : ℝ) (hK : 4 < K) (hρ : K/2-4 ≤ ρ) :
    (sd K ρ μ).sector K ∧ (sd K ρ μ).r/lam K-2 = ρ ∧ -(sd K ρ μ).b/Real.sqrt K = μ := by
  have hK0 : 0 < K := by linarith
  have hd : 0 < dual K := by unfold dual; positivity
  have hl := N14_1.lam_pos' hK0
  have hl' := N14_1.lam_pos' hd
  obtain ⟨c1,c2,-⟩ := N47_2Fin.consts hK
  have hr : (sd K ρ μ).r = (ρ+2)*lam K := by
    show ((ρ+2)*lam K/lam (dual K)-2+2)*lam (dual K) = _
    field_simp; ring
  have hq : 0 < (ρ+2)*lam K := mul_pos (by linarith) hl
  refine ⟨⟨hK,rfl,⟨hd,?_⟩,?_⟩,?_,?_⟩
  · show -2 < (ρ+2)*lam K/lam (dual K)-2
    have := div_pos hq hl'
    linarith
  · rw [hr]
    show period (dual K)/2 ≤ _
    unfold period
    rw [show 2*π*chi (dual K)/2 = π*chi (dual K) by ring,c2,c1]
    have e : (2-dual K/2) ≤ (ρ+2)*(dual K/4) := by
      unfold dual
      have : (2-16/K/2) = (2*K-8)/K := by field_simp; ring
      rw [this,show (ρ+2)*(16/K/4) = (ρ+2)*4/K by ring]
      exact div_le_div_of_nonneg_right (by linarith) hK0.le
    calc _ ≤ (ρ+2)*(dual K/4)*lam (dual K) := mul_le_mul_of_nonneg_right e hl'.le
      _ = _ := by ring
  · rw [hr,mul_div_cancel_right₀ _ hl.ne']; ring
  · show -(-Real.sqrt K*μ)/Real.sqrt K = μ
    rw [neg_mul,neg_neg,mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hK0).ne']

/-- **The assembly.** -/
theorem assembly (h1 : CondStep) (h2 : PairStep) (h3 : WindStep) (h4 : ReadStep) (h5 : ParamStep) (h6 : SameStep) (ht : TraceLaw8)
    (h74 : IGBlueprint.Lib.N74_0Fin.Goal) : Corrected76_8 := by
  intro K ρ μ hK hρ
  have hK0 : 0 < K := by linarith
  have hs := (sd_sector μ (by linarith) hρ).1
  refine ⟨fun r hr b h => ?_,fun r hr b _ => (h3 K r b hK0 hr).2,h2 h74 K _ hs,h1 K _ hK hs⟩
  obtain ⟨rfl,rfl⟩ := h5 h3 h4 K ρ μ r b hK0 (by linarith) hr h
  exact h6 ht K r b hK hρ h

/-- The law of the projected path from 46.3. -/
theorem trace_of (h : N46_3Fin.Stm46_3) : TraceLaw8 := fun K p hK hp => N53_5Fin.traceStep K p hK hp (h K p hK hp).1

end IGBlueprint.Lib.N76_8Fin

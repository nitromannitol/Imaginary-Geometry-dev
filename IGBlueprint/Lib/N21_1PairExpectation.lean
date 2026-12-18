import IGBlueprint.Lib.N21_1PairData
import QuantumZipper.Proofs.Probability.StrongMarkov

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW QuantumZipper.StrongMarkov

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The stopped comparison estimate with the generator constant chosen in
advance. It gives integrability and an ordinary expectation bound, so the
same constant applies to every pair in a refining subdivision, independently
of the positive width cutoff used to prove its martingale estimate. -/
theorem integral_stD_le {a b : ℝ} {w : Wts a b} {K₀ K : ℝ} {τ : Ω → ℝ≥0}
    {S X M Lx Ly Lz : ℝ≥0 → Ω → ℝ} {σ μX ℓx ℓy ℓz h k : ℝ → Ω → ℝ} {m N V T : ℝ}
    (hp : w.PairData K₀ P 𝓕 τ S X M Lx Ly Lz σ μX ℓx ℓy ℓz h k m N V T)
    (ha : -2 < a) (hb : -2 < b) (hK0 : 0 ≤ K) (hK : w.GenBound K₀ K)
    (hu : ∀ t ω, X (min t (τ ω)) ω / S (min t (τ ω)) ω ∈ Icc (0 : ℝ) 1)
    (hL : ∀ t ω, 0 ≤ Lx (min t (τ ω)) ω ∧ 0 ≤ Ly (min t (τ ω)) ω ∧ 0 ≤ Lz (min t (τ ω)) ω)
    (t : ℝ≥0) :
    Integrable (stD w S X Lx Ly Lz τ t) P ∧
      (∫ ω, stD w S X Lx Ly Lz τ t ω ∂P) ≤ Real.exp (K*t) *
        ∫ ω, stD w S X Lx Ly Lz τ 0 ω ∂P := by
  let D := stD w S X Lx Ly Lz τ
  let M' (t : ℝ≥0) (ω : Ω) := Real.exp (-K * ((min t (τ ω) : ℝ≥0) : ℝ)) * D t ω
  have hsm : Supermartingale M' 𝓕 P := hp.supermartingale hK0 hK
  have hm := w.mw_pos ha hb
  have hD (u : ℝ≥0) (ω : Ω) : 0 ≤ D u ω := by
    obtain ⟨l1,l2,l3⟩ := hL u ω
    have hS := hp.hm.le.trans (hp.S_ge (min u (τ ω)) ω)
    have hf := w.mw_le_f (hu u ω)
    have hg := w.mw_le_g (hu u ω)
    unfold D stD Wts.D Wts.Lw
    refine mul_nonneg (Real.rpow_nonneg hS _) ?_
    linarith [mul_nonneg (hm.le.trans hf) l1, mul_nonneg (hm.le.trans hg) l2,
      mul_nonneg w.hη.le l3]
  have hM' (ω : Ω) : 0 ≤ M' t ω := mul_nonneg (Real.exp_pos _).le (hD t ω)
  have hDrep (u : ℝ≥0) (ω : Ω) :
      D u ω = Real.exp (K * ((min u (τ ω) : ℝ≥0) : ℝ)) * M' u ω := by
    unfold M'
    rw [← mul_assoc, ← Real.exp_add, show K * ((min u (τ ω) : ℝ≥0) : ℝ) +
      -K * ((min u (τ ω) : ℝ≥0) : ℝ) = 0 by ring, Real.exp_zero, one_mul]
  have hτm : Measurable τ := measurable_of_isStoppingTime hp.stop
  have hDm : AEMeasurable (D t) P := by
    have hm : Measurable (fun ω => Real.exp (K * ((min t (τ ω) : ℝ≥0) : ℝ))) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp (measurable_const.min hτm)))
    exact (hm.aemeasurable.mul (hsm.integrable t).aemeasurable).congr (ae_of_all _ fun ω => (hDrep t ω).symm)
  have hle (ω : Ω) : D t ω ≤ Real.exp (K*t) * M' t ω := by
    rw [hDrep t ω]
    apply mul_le_mul_of_nonneg_right _ (hM' ω)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (min_le_left _ _)) hK0)
  have hDi : Integrable (D t) P := ((hsm.integrable t).const_mul (Real.exp (K*t))).mono'
    hDm.aestronglyMeasurable (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hD t ω)]; exact hle ω)
  refine ⟨hDi,?_⟩
  have hmean := hsm.setIntegral_le (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [setIntegral_univ] at hmean
  have h0 : M' 0 = D 0 := by funext ω; simp [M',min_eq_left bot_le]
  rw [h0] at hmean
  calc
    _ ≤ ∫ ω, Real.exp (K*t) * M' t ω ∂P := integral_mono hDi ((hsm.integrable t).const_mul _) hle
    _ = Real.exp (K*t) * ∫ ω, M' t ω ∂P := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmean (Real.exp_pos _).le

/-- The unstopped cost of a pair at a common time. -/
def pairCost {l r : ℝ} (w : Wts r l)
    (x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let S := pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω)
  w.D S (((x₁ t ω+x₂ t ω)/2)/S)
    |x₁ t ω-x₂ t ω| |y₁ t ω-y₂ t ω| |W₁ t ω-W₂ t ω|

/-- Uniform stopped-expectation bound specialized to the integrated radial
pair equations. -/
theorem PairPaths.integral_cost_le {q μ l r K : ℝ} {M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hp : PairPaths q μ l r P 𝓕 M x₁ x₂ y₁ y₂ W₁ W₂) (w : Wts r l)
    (hl : -2 < l) (hr : -2 < r) (hK0 : 0 ≤ K) (hK : w.GenBound (K₀ q μ l r) K)
    {m N : ℝ} {T : ℝ≥0} {ξ : Ω → ℝ≥0}
    (hξ : IsStoppingTime 𝓕 fun ω => (ξ ω : WithTop ℝ≥0)) (hm : 0 < m) (hN : π ≤ N)
    (h0 : ∀ ω, pairSt M x₁ x₂ y₁ y₂ W₁ W₂ 0 ω ∈ regO (pairδ q μ w) m N)
    (t : ℝ≥0) :
    let τ := pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ
    Integrable (fun ω => pairCost w x₁ x₂ y₁ y₂ W₁ W₂ (min t (τ ω)) ω) P ∧
      (∫ ω, pairCost w x₁ x₂ y₁ y₂ W₁ W₂ (min t (τ ω)) ω ∂P) ≤
        Real.exp (K*t) * ∫ ω, pairCost w x₁ x₂ y₁ y₂ W₁ W₂ 0 ω ∂P := by
  let τ := pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ
  have hu (t : ℝ≥0) (ω : Ω) :
      stpX x₁ x₂ τ (min t (τ ω)) ω / stpS x₁ x₂ y₁ y₂ τ (min t (τ ω)) ω ∈ Icc (0 : ℝ) 1 := by
    have hs : min (min t (τ ω)) (τ ω) ≤ τ ω := min_le_right _ _
    obtain ⟨-, -, -, -, -, k6, -⟩ := hp.mem_regK h0 ω hs
    obtain ⟨n1,n2,n3,n4⟩ := hp.nonneg (min (min t (τ ω)) (τ ω)) ω
    have hS : 0 < pS (x₁ (min (min t (τ ω)) (τ ω)) ω) (x₂ (min (min t (τ ω)) (τ ω)) ω)
      (y₁ (min (min t (τ ω)) (τ ω)) ω) (y₂ (min (min t (τ ω)) (τ ω)) ω) := hm.trans_le k6
    simp only [stpX,stpS]
    refine ⟨div_nonneg (by positivity) hS.le,(div_le_one hS).2 ?_⟩
    unfold pS
    linarith
  have h := integral_stD_le (hp.toPairData w hξ hm hN h0) hr hl hK0 hK hu
    (fun t ω => ⟨abs_nonneg _,abs_nonneg _,abs_nonneg _⟩) t
  have heq (u : ℝ≥0) : stD w (stpS x₁ x₂ y₁ y₂ τ) (stpX x₁ x₂ τ) (stpL x₁ x₂ τ)
      (stpL y₁ y₂ τ) (stpL W₁ W₂ τ) τ u =
      fun ω => pairCost w x₁ x₂ y₁ y₂ W₁ W₂ (min u (τ ω)) ω := by
    funext ω
    simp only [stD,stpS,stpX,stpL,pairCost,min_assoc,min_self]
  change Integrable (stD w (stpS x₁ x₂ y₁ y₂ τ) (stpX x₁ x₂ τ) (stpL x₁ x₂ τ)
      (stpL y₁ y₂ τ) (stpL W₁ W₂ τ) τ t) P ∧ _ at h
  have hi := h.1
  have hb := h.2
  rw [heq t] at hi
  change (∫ ω, stD w (stpS x₁ x₂ y₁ y₂ τ) (stpX x₁ x₂ τ) (stpL x₁ x₂ τ)
    (stpL y₁ y₂ τ) (stpL W₁ W₂ τ) τ t ω ∂P) ≤ Real.exp (K*t) *
      ∫ ω, stD w (stpS x₁ x₂ y₁ y₂ τ) (stpX x₁ x₂ τ) (stpL x₁ x₂ τ)
        (stpL y₁ y₂ τ) (stpL W₁ W₂ τ) τ 0 ω ∂P at hb
  rw [heq t,heq 0] at hb
  exact ⟨hi,by simpa only [min_eq_left (zero_le : (0 : ℝ≥0) ≤ _)] using hb⟩

end IGBlueprint.Lib.N21_1Pair

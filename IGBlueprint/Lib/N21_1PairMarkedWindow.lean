import IGBlueprint.Lib.N21_1PairMarkedPath
import IGBlueprint.Lib.N21_1PairSingularCompare

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Regular part of the first gap in a window where the other gap is
truncated away from zero. -/
def markedLeftG {ι : Type*} [Fintype ι] (q μ l r : ℝ) (rem c : ℝ → ℝ)
    (dr : MarkedPairDrifts ι) (v : MarkedPairState ι) : ℝ :=
  q*μ+(1+r/2)*rem v.1-l/2*c v.2.1+dr.driver v

/-- Regular vector drift after retaining only the first reciprocal
singularity. -/
def markedLeftH {ι : Type*} [Fintype ι] (q μ l r : ℝ) (rem c : ℝ → ℝ)
    (dr : MarkedPairDrifts ι) (v : MarkedPairState ι) : ℝ × (ℝ × (ι → ℝ)) :=
  (-q*μ+(1+l/2)*c v.2.1-r/2*rem v.1-dr.driver v,
   (q*μ+r/2*rem v.1-l/2*c v.2.1+dr.driver v,dr.marks v))

/-- Reciprocals of the small first gap induce these vector coefficients. -/
def markedLeftSingular (ι : Type*) (r : ℝ) : ℝ × (ℝ × (ι → ℝ)) := (-r,(r,0))

/-- Brownian coefficients of the vector outside the small first gap. -/
def markedLeftNoise (ι : Type*) (q : ℝ) : ℝ × (ℝ × (ι → ℝ)) := (-Real.sqrt q,(Real.sqrt q,0))

/-- The general marked one-sided system satisfies the bounded Lipschitz
hypotheses of the strong singular-vector solver. -/
theorem marked_left_lipschitz {ι : Type*} [Fintype ι] {q μ l r : ℝ}
    {rem c : ℝ → ℝ} {L M : ℝ≥0} (dr : MarkedPairDrifts ι)
    (hR : LipschitzWith 51 rem) (hRb : ∀ x, |rem x| ≤ 5)
    (hc : LipschitzWith L c) (hcb : ∀ y, |c y| ≤ (M:ℝ)) :
    ∃ (LG LH : ℝ≥0) (C : ℝ), 0 ≤ C ∧ LipschitzWith LG (markedLeftG q μ l r rem c dr) ∧
      (∀ v, |markedLeftG q μ l r rem c dr v| ≤ C) ∧ LipschitzWith LH (markedLeftH q μ l r rem c dr) := by
  have hRx : LipschitzWith (51*1) (fun v : MarkedPairState ι => rem v.1) := hR.comp LipschitzWith.prod_fst
  have hcy : LipschitzWith (L*(1*1)) (fun v : MarkedPairState ι => c v.2.1) :=
    hc.comp (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd)
  have hmul {f : MarkedPairState ι → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (k : ℝ) :
      LipschitzWith (K*‖k‖₊) (fun v => k*f v) := by
    simpa only [smul_eq_mul,mul_comm] using lipschitz_smul_vector hf k
  have hG := (((LipschitzWith.const (q*μ)).add (hmul hRx (1+r/2))).sub (hmul hcy (l/2))).add dr.driver_lip
  have hHy := (((LipschitzWith.const (-q*μ)).add (hmul hcy (1+l/2))).sub (hmul hRx (r/2))).sub dr.driver_lip
  have hHw := (((LipschitzWith.const (q*μ)).add (hmul hRx (r/2))).sub (hmul hcy (l/2))).add dr.driver_lip
  have hH := hHy.prodMk (hHw.prodMk dr.marks_lip)
  let C := |q*μ|+|1+r/2| *5+|l/2| *(M:ℝ)+(dr.Mdriver:ℝ)
  refine ⟨_,_,C,by dsimp [C]; positivity,hG,?_,hH⟩
  intro v
  unfold markedLeftG
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (dr.driver_bound v)).trans ?_)
  refine (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)).trans ?_
  rw [abs_mul (1+r/2),abs_mul (l/2)]
  have hg₁ := mul_le_mul_of_nonneg_left (hRb v.1) (abs_nonneg (1+r/2))
  have hg₂ := mul_le_mul_of_nonneg_left (hcb v.2.1) (abs_nonneg (l/2))
  dsimp [C]
  linarith

/-- A strong original-clock window solution, expressed in the raw vector
coordinates with the singular drift confined to a single reciprocal. -/
theorem exists_marked_left_window {Ω : Type} {ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q μ l r : ℝ}
    (hq : 0 < q) (hr : -2 < r) {rem c : ℝ → ℝ} {L M : ℝ≥0} (dr : MarkedPairDrifts ι)
    (hR : LipschitzWith 51 rem) (hRb : ∀ x, |rem x| ≤ 5)
    (hc : LipschitzWith L c) (hcb : ∀ y, |c y| ≤ (M:ℝ))
    {z : Ω → MarkedPairState ι} (hzm : Measurable[F 0] z) (hz : ∀ ω, 0 ≤ (z ω).1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0) (T : ℝ≥0) :
    ∃ U : IterPaths F z, ∀ᵐ ω ∂P,
      (∀ t, 0 ≤ (U.1 t ω).1) ∧
      volume {u : ℝ | 0 ≤ u ∧ (U.1 u.toNNReal ω).1 = 0} = 0 ∧
      (∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => ((U.1 u.toNNReal ω).1)⁻¹) volume 0 t) ∧
      ∀ t ≤ T,
        (U.1 t ω).1 = (z ω).1 + Real.sqrt q * B t ω +
          (r+2) * (∫ u in (0 : ℝ)..t, ((U.1 u.toNNReal ω).1)⁻¹) +
          ∫ u in (0 : ℝ)..t, markedLeftG q μ l r rem c dr (U.1 u.toNNReal ω) ∧
        (U.1 t ω).2 = (z ω).2 + (B t ω) • markedLeftNoise ι q +
          (∫ u in (0 : ℝ)..t, ((U.1 u.toNNReal ω).1)⁻¹) • markedLeftSingular ι r +
          ∫ u in (0 : ℝ)..t, markedLeftH q μ l r rem c dr (U.1 u.toNNReal ω) := by
  classical
  obtain ⟨LG,LH,C,hC,hG,hGb,hH⟩ := marked_left_lipschitz (q := q) (μ := μ) (l := l) (r := r) dr hR hRb hc hcb
  exact exists_singular_vector_window hq (show 0 < r+2 by linarith) hC hzm hz hnull hB hBc hB₀
    (markedLeftSingular ι r) (markedLeftNoise ι q) hG hGb hH T

end IGBlueprint.Lib.N21_1Pair

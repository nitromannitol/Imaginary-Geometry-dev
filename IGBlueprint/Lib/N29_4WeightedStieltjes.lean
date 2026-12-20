import IGBlueprint.Lib.N29_4QVLimit
import InteractingSLE.Spec.Ito.GenStieltjes

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open InteractingSLE.Ito.GenCont MathFin MathFin.LevyQuadraticSums

/-- The continuous increasing bracket as a Lebesgue–Stieltjes path. -/
def bracketPath {Ω : Type} (A : ℝ≥0 → Ω → ℝ) (hm : ∀ x, Monotone (A · x))
    (hc : ∀ x, Continuous (A · x)) (x : Ω) : StieltjesFunction ℝ≥0 where
  toFun t := A t x
  mono' _ _ h := hm x h
  right_continuous' _ := (hc x).continuousWithinAt

@[simp] theorem bracketPath_apply {Ω : Type} (A : ℝ≥0 → Ω → ℝ) (hm : ∀ x, Monotone (A · x))
    (hc : ∀ x, Continuous (A · x)) (x : Ω) (t : ℝ≥0) :
    bracketPath A hm hc x t = A t x := rfl

/-- Realized predictable weighted quadratic sums converge to the integral
against the continuous increasing bracket, without assuming a density of
that bracket in the original clock. -/
theorem weighted_qv_stieltjes {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M A θ : ℝ≥0 → Ω → ℝ} {K L C : ℝ}
    (hM : Martingale M F P) (hM2 : Martingale (fun t x => M t x^2-A t x) F P)
    (hK : ∀ t x, |M t x| ≤ K) (hL : ∀ t x, |A t x| ≤ L)
    (hcM : ∀ x, Continuous (M · x)) (hcA : ∀ x, Continuous (A · x)) (hmA : ∀ x, Monotone (A · x))
    (hθ : StronglyAdapted F θ) (hcθ : ∀ x, Continuous (θ · x)) (hC : ∀ t x, |θ t x| ≤ C)
    {s t : ℝ≥0} (hst : s ≤ t) :
    TendstoInMeasure P (fun n x => ∑ k ∈ range n,
      θ (unifPartIcc s t n k) x*(M (unifPartIcc s t n (k+1)) x-M (unifPartIcc s t n k) x)^2) atTop
        (fun x => ∫ v in Ioc s t, θ v x ∂(bracketPath A hmA hcA x).measure) := by
  let π := unifPartIcc s t
  have hvar (x : Ω) (n : ℕ) : (∑ k ∈ range n, |A (π n (k+1)) x-A (π n k) x|) ≤ 2*L := by
    have hpos (k : ℕ) : 0 ≤ A (π n (k+1)) x-A (π n k) x :=
      sub_nonneg.2 (hmA x (unifPartIcc_mono s t n (Nat.le_succ k)))
    rw [show (∑ k ∈ range n, |A (π n (k+1)) x-A (π n k) x|) =
      ∑ k ∈ range n, (A (π n (k+1)) x-A (π n k) x) from sum_congr rfl (fun k _ => abs_of_nonneg (hpos k))]
    rw [sum_range_sub (fun k => A (π n k) x) n]
    exact (le_abs_self _).trans (abs_sub_le_two_mul hL _ _ x)
  have he := tendstoInMeasure_weighted_quadError hM hM2 hK hL hcM hcA hθ hC s t hvar
  let S := fun n x => ∑ k ∈ range n, θ (π n k) x*(M (π n (k+1)) x-M (π n k) x)^2
  let B := fun n x => ∑ k ∈ range n, θ (π n k) x*(A (π n (k+1)) x-A (π n k) x)
  have hSm (n : ℕ) : AEStronglyMeasurable (S n) P := by
    unfold S
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro k _
    have hθm : Measurable (θ (π n k)) := ((hθ (π n k)).mono (F.le _)).measurable
    have h1 : Measurable (M (π n (k+1))) := ((hM.1 _).mono (F.le _)).measurable
    have h2 : Measurable (M (π n k)) := ((hM.1 _).mono (F.le _)).measurable
    exact hθm.mul ((h1.sub h2).pow_const 2)
  have hBlim (x : Ω) : Tendsto (fun n => B n x) atTop
      (𝓝 (∫ v in Ioc s t, θ v x ∂(bracketPath A hmA hcA x).measure)) :=
    InteractingSLE.Ito.Gen.tendsto_stieltjes_sum _ (hcθ x) hst
  have hErr : TendstoInMeasure P (fun n x => S n x-B n x) atTop (fun _ => 0) := by
    apply he.congr
    · intro n
      exact ae_of_all _ fun x => by dsimp [S,B,π]; simp_rw [mul_sub]; rw [sum_sub_distrib]
    · exact EventuallyEq.rfl
  apply (exists_seq_tendstoInMeasure_atTop_iff hSm).2
  intro ns hns
  obtain ⟨ns',hns',hsub⟩ := (hErr.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns',hns',?_⟩
  filter_upwards [hsub] with x hx
  have h1 := (hBlim x).comp (hns.tendsto_atTop.comp hns'.tendsto_atTop)
  have he := hx.add h1
  rw [zero_add] at he
  exact he.congr (fun n => by change S (ns (ns' n)) x-B (ns (ns' n)) x+B (ns (ns' n)) x = _; ring)

end IGBlueprint.Lib.N29_4

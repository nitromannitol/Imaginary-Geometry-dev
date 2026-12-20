import IGBlueprint.Lib.N29_4RatioSums
import InteractingSLE.Spec.Sec7.LocalExtAStoch

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open MathFin InteractingSLE

/-- Bounded monotone predictable weights give a uniform pathwise bound
on their martingale increment sums, by summation by parts. -/
theorem abs_weighted_increment_sum_le {M θ : ℕ → ℝ} {K L : ℝ} (hK : 0 ≤ K)
    (hM : ∀ k, |M k| ≤ K) (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ L) (ha : Antitone θ) (n : ℕ) :
    |∑ k ∈ range n, θ k*(M (k+1)-M k)| ≤ 3*K*L := by
  have he (n : ℕ) : (∑ k ∈ range n, θ k*(M (k+1)-M k)) =
      θ n*M n-θ 0*M 0+∑ k ∈ range n, M (k+1)*(θ k-θ (k+1)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,sum_range_succ]; ring
  have hθb (k : ℕ) : |θ k*M k| ≤ K*L := by
    rw [abs_mul,abs_of_nonneg (hθ k).1,mul_comm]
    exact mul_le_mul (hM k) (hθ k).2 (hθ k).1 hK
  have hsum : |∑ k ∈ range n, M (k+1)*(θ k-θ (k+1))| ≤ K*L := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ range n, K*(θ k-θ (k+1)) := by
        apply sum_le_sum
        intro k _
        rw [abs_mul,abs_of_nonneg (sub_nonneg.2 (ha (Nat.le_succ k)))]
        exact mul_le_mul_of_nonneg_right (hM _) (sub_nonneg.2 (ha (Nat.le_succ k)))
      _ = K*(θ 0-θ n) := by rw [←mul_sum,sum_range_sub']
      _ ≤ K*L := mul_le_mul_of_nonneg_left (by linarith [(hθ 0).2,(hθ n).1]) hK
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hθb n) (hθb 0))) hsum)).trans_eq (by ring)

/-- The limit of bounded predictable martingale increment sums has zero
expectation on every initial event on which it exists. -/
theorem integral_weighted_noise_zero {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M θ : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F P) {K L : ℝ} (hK : 0 ≤ K)
    (hMb : ∀ᵐ x ∂P, ∀ t, |M t x| ≤ K)
    (hθ : StronglyAdapted F θ) (hθb : ∀ t x, 0 ≤ θ t x ∧ θ t x ≤ L)
    (hanti : ∀ x, Antitone (θ · x)) {s t : ℝ≥0} (hst : s ≤ t)
    {E : Set Ω} (hE : MeasurableSet[F s] E)
    {J : Ω → ℝ} (hJ : ∀ᵐ x ∂P, x ∈ E → Tendsto (fun n : ℕ => ∑ k ∈ range n,
      θ (unifPartIcc s t n k) x*(M (unifPartIcc s t n (k+1)) x-M (unifPartIcc s t n k) x)) atTop (𝓝 (J x))) :
    Integrable (E.indicator J) P ∧ (∫ x in E, J x ∂P) = 0 := by
  let π := unifPartIcc s t
  let S := fun n x => ∑ k ∈ range n, θ (π n k) x*(M (π n (k+1)) x-M (π n k) x)
  let Q := fun n => E.indicator (S n)
  have hEm := F.le s E hE
  have hQm (n : ℕ) : Measurable (Q n) := by
    apply Measurable.indicator _ hEm
    apply Finset.measurable_sum
    intro k _
    exact (((hθ _).mono (F.le _)).measurable).mul
      (((hM.1 _).mono (F.le _)).measurable.sub ((hM.1 _).mono (F.le _)).measurable)
  have hL : 0 ≤ L := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure P
    exact (hθb 0 x).1.trans (hθb 0 x).2
  have hQb : ∀ᵐ x ∂P, ∀ n, ‖Q n x‖ ≤ 3*K*L := by
    filter_upwards [hMb] with x hx n
    by_cases h : x ∈ E
    · simp only [Q,indicator_of_mem h,Real.norm_eq_abs]
      exact abs_weighted_increment_sum_le hK (fun k => hx _) (fun k => hθb _ _) ((hanti x).comp_monotone (unifPartIcc_mono s t n)) n
    · change ‖E.indicator (S n) x‖ ≤ _
      rw [indicator_of_notMem h,norm_zero]
      positivity
  have hQlim : ∀ᵐ x ∂P, Tendsto (fun n => Q n x) atTop (𝓝 (E.indicator J x)) := by
    filter_upwards [hJ] with x hx
    by_cases he : x ∈ E
    · simpa [Q,he,S] using hx he
    · simp [Q,he,tendsto_const_nhds]
  have hQi (n : ℕ) : Integrable (Q n) P := (integrable_const (3*K*L)).mono'
    (hQm n).aestronglyMeasurable (hQb.mono fun x hx => hx n)
  have hJm : AEStronglyMeasurable (E.indicator J) P := aestronglyMeasurable_of_tendsto_ae _
    (fun n => (hQm n).aestronglyMeasurable) hQlim
  have hJb : ∀ᵐ x ∂P, ‖E.indicator J x‖ ≤ 3*K*L := by
    filter_upwards [hQlim,hQb] with x hx hb
    exact le_of_tendsto' (hx.norm) hb
  have hJi := (integrable_const (3*K*L)).mono' hJm hJb
  have hQi0 (n : ℕ) : ∫ x, Q n x ∂P = 0 := by
    let ξ := E.indicator (fun _ : Ω => (1:ℝ))
    have hξ : StronglyMeasurable[F s] ξ := stronglyMeasurable_const.indicator hE
    have hξb : ∀ x, |ξ x| ≤ 1 := fun x => by by_cases hx : x ∈ E <;> simp [ξ,hx]
    have heq : Q n = fun x => ∑ k ∈ range n, (ξ x*θ (π n k) x)*(M (π n (k+1)) x-M (π n k) x) := by
      funext x; by_cases hx : x ∈ E <;> simp [Q,S,ξ,hx]
    rw [heq,integral_finset_sum]
    · apply sum_eq_zero
      intro k hk
      have hsk : s ≤ π n k := by rw [←unifPartIcc_zero s t n]; exact unifPartIcc_mono s t n (Nat.zero_le _)
      let a := fun x => ξ x*θ (π n k) x
      have ha : StronglyMeasurable[F (π n k)] a := ((hξ.mono (F.mono hsk)).mul (hθ _))
      have hab : ∀ x, |a x| ≤ L := fun x => by
        rw [show a x = ξ x*θ (π n k) x from rfl,abs_mul,abs_of_nonneg (hθb _ x).1]
        exact (mul_le_mul_of_nonneg_right (hξb x) (hθb _ x).1).trans (by simpa using (hθb _ x).2)
      have hi (r : ℝ≥0) : Integrable (fun x => a x*M r x) P :=
        (hM.integrable r).bdd_mul (ha.mono (F.le _)).aestronglyMeasurable (ae_of_all _ hab)
      simp_rw [mul_sub]
      rw [integral_sub (hi _) (hi _),InteractingSLE.LocalExt.integral_mul_martingale_eq_of_integrable hM
        (unifPartIcc_mono s t n (Nat.le_succ k)) ha (hi _),sub_self]
    · intro k hk
      have ha : Measurable fun x => ξ x*θ (π n k) x := (hξ.mono (F.le _)).measurable.mul ((hθ _).mono (F.le _)).measurable
      have hab : ∀ x, |ξ x*θ (π n k) x| ≤ L := fun x => by
        rw [abs_mul,abs_of_nonneg (hθb _ x).1]
        exact (mul_le_mul_of_nonneg_right (hξb x) (hθb _ x).1).trans (by simpa using (hθb _ x).2)
      exact ((hM.integrable _).sub (hM.integrable _)).bdd_mul ha.aestronglyMeasurable (ae_of_all _ hab)
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : Ω => 3*K*L)
    (fun n => (hQm n).aestronglyMeasurable) (integrable_const _) (fun n => hQb.mono fun x hx => hx n) hQlim
  refine ⟨hJi,?_⟩
  rw [←integral_indicator hEm]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n => (hQi0 n).symm))

end IGBlueprint.Lib.N29_4

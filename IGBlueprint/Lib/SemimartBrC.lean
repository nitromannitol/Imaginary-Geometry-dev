import IGBlueprint.Lib.SemimartBrB

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Brackets of Itô processes

**`ItoData.integral_mul_bracket_eq_zero`**: for `U = itoProc F`, `V = itoProc G` (`F, G ∈ C³`
with bounded derivatives and Lipschitz second derivative) and bounded `𝓕_s`-measurable `ξ`,
`E[ξ (U_t V_t − U_s V_s − ∫ₛᵗ ∑ᵢⱼ aⁱʲ ∂ᵢF(X) ∂ⱼG(X))] = 0`, i.e.
`d⟨F(X), G(X)⟩ = ∇F · a ∇G dt`. -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

variable {s t : ℝ≥0}

theorem tendsto_integral_cubeSum (hst : s ≤ t) (i : ι) :
    Tendsto (fun n => ∫ ω, cubeSum M s t i n ω ∂P) atTop (𝓝 0) := by
  have hQ : Martingale (fun r ω => M i r ω ^ 2 - ∫ u in (0 : ℝ)..r, a i i u ω) 𝓕 P := by
    have e : (fun r ω => M i r ω ^ 2 - ∫ u in (0 : ℝ)..r, a i i u ω) =
        fun r ω => M i r ω * M i r ω - Ab a i i r ω := by
      funext r ω; simp only [Ab]; ring
    rw [e]; exact h.bracket i i
  refine (tendsto_sum_integral_abs_cube_density (h.mart i) (h.bdd i) (h.cont i) hQ
    (h.a_nonneg i) (fun u ω => (le_abs_self _).trans (h.a_bdd i i u ω)) (h.a_meas i i)
    hst).congr fun n => ?_
  have hint : ∀ k, Integrable
      (fun ω => |M i (grid s t n (k + 1)) ω - M i (grid s t n k) ω| ^ 3) P := fun k =>
    integrable_of_abs_le (((h.measurable_M i _).sub (h.measurable_M i _)).abs.pow_const 3)
      (fun ω => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_M_sub_le i _ _ ω) 3)
  unfold cubeSum
  exact (integral_finsetSum _ fun k _ => hint k).symm

theorem tendsto_integral_varSum (hst : s ≤ t) :
    Tendsto (fun n => ∫ ω, varSum M s t n ω ∂P) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => ((t : ℝ) - s) * (2 * K))
    (fun n => (h.measurable_varSum (s := s) (t := t) n).aestronglyMeasurable)
    (integrable_const _)
    (fun n => .of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.abs_varSum_le hst n ω)
    (.of_forall fun ω => h.tendsto_varSum hst ω)
  simpa using this

theorem integral_mul_brMartStep_eq_zero {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F)
    (hG : ContDiff ℝ 3 G) {C : ℝ} (hC : 0 ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (hst : s ≤ t) (n k : ℕ) {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[𝓕 s] ξ) (hξb : ∀ ω, |ξ ω| ≤ 1) :
    ∫ ω, ξ ω * brMartStep F G X M a s t n k ω ∂P = 0 := by
  set p := grid s t n k
  set q := grid s t n (k + 1)
  have hpq : p ≤ q := grid_le_succ n k
  have hξp : StronglyMeasurable[𝓕 p] ξ := hξ.mono (𝓕.mono (le_grid n k))
  have hXp : StronglyMeasurable[𝓕 p] (X p) := h.adapted p
  have hV (i j : ι) : StronglyMeasurable[𝓕 p]
      (fun ω => ξ ω * (D1 F (X p ω) i * D1 G (X p ω) j)) :=
    hξp.mul (((continuous_D1 hF i).comp_stronglyMeasurable hXp).mul
      ((continuous_D1 hG j).comp_stronglyMeasurable hXp))
  have hVb (i j : ι) (ω : Ω) : |ξ ω * (D1 F (X p ω) i * D1 G (X p ω) j)| ≤ C * C := by
    refine abs_mul_le_of_le_one (hξb ω) ?_
    rw [abs_mul]
    exact mul_le_mul (abs_D1_le hD1 _ i) (abs_D1_le hD1' _ j) (abs_nonneg _) hC
  have hz (i j : ι) := integral_mul_cross_increment_sub (P := P) (h.mart i) (h.mart j)
    (h.bracket i j) (h.bdd i) (h.bdd j) hpq (hV i j) (hVb i j)
  have hint (i j : ι) : Integrable (fun ω => (ξ ω * (D1 F (X p ω) i * D1 G (X p ω) j)) *
      ((M i q ω - M i p ω) * (M j q ω - M j p ω) - (Ab a i j q ω - Ab a i j p ω))) P := by
    have hm : Measurable fun ω => (M i q ω - M i p ω) * (M j q ω - M j p ω) -
        (Ab a i j q ω - Ab a i j p ω) :=
      (((h.measurable_M i q).sub (h.measurable_M i p)).mul
        ((h.measurable_M j q).sub (h.measurable_M j p))).sub
        ((h.measurable_Ab i j q).sub (h.measurable_Ab i j p))
    have hi : Integrable (fun ω => (M i q ω - M i p ω) * (M j q ω - M j p ω) -
        (Ab a i j q ω - Ab a i j p ω)) P := by
      refine integrable_of_abs_le hm (B := (2 * K) * (2 * K) + K * ((q : ℝ) - p)) fun ω => ?_
      refine (abs_sub _ _).trans (add_le_add ?_ (h.abs_Ab_sub_le i j hpq ω))
      rw [abs_mul]
      exact mul_le_mul (h.abs_M_sub_le i p q ω) (h.abs_M_sub_le j p q ω) (abs_nonneg _)
        (by linarith [h.K_nonneg])
    exact hi.bdd_mul ((hV i j).mono (𝓕.le p)).aestronglyMeasurable (.of_forall (hVb i j))
  have e : (fun ω => ξ ω * brMartStep F G X M a s t n k ω) = fun ω => ∑ i, ∑ j,
      (ξ ω * (D1 F (X p ω) i * D1 G (X p ω) j)) *
        ((M i q ω - M i p ω) * (M j q ω - M j p ω) - (Ab a i j q ω - Ab a i j p ω)) := by
    funext ω
    unfold brMartStep
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Mv, Pi.sub_apply]; ring
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  exact Finset.sum_eq_zero fun j _ => hz i j

/-- **The decomposition of the bracket on one grid.** -/
theorem integral_br_decomp {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G)
    {C : ℝ} (hC : 0 ≤ C) (hF0 : ∀ x, |F x| ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (hG0 : ∀ x, |G x| ≤ C)
    (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (hD2' : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C)
    (hLip' : ∀ x y, ‖iteratedFDeriv ℝ 2 G x - iteratedFDeriv ℝ 2 G y‖ ≤ C * ‖x - y‖)
    (hst : s ≤ t) {n : ℕ} (hn : n ≠ 0) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 s] ξ)
    (hξb : ∀ ω, |ξ ω| ≤ 1) :
    ∫ ω, ξ ω * (itoProc F X b a t ω * itoProc G X b a t ω -
        itoProc F X b a s ω * itoProc G X b a s ω) ∂P =
      ∫ ω, ξ ω * brMainSum F G X a s t n ω ∂P + ∫ ω, ξ ω * brErrSum F G X M b a s t n ω ∂P := by
  have hξm : Measurable ξ := (hξ.mono (𝓕.le s)).measurable
  have hU := h.martingale_itoProc (P := P) hF hC hF0 hD1 hD2 hLip
  have hV := h.martingale_itoProc (P := P) hG hC hG0 hD1' hD2' hLip'
  set U := itoProc F X b a
  set V := itoProc G X b a
  set B : ℝ := C + C * K * (t : ℝ) * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2)
  have hUb : ∀ k ≤ n, ∀ ω, |U (grid s t n k) ω| ≤ B := fun k hk ω => by
    refine (h.abs_itoProc_le hF hC hF0 hD1 hD2 _ ω).trans ?_
    have h1 : ((grid s t n k : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 (grid_mem hst hk).2
    have h2 : 0 ≤ C * K := mul_nonneg hC h.K_nonneg
    have h3 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3
    linarith
  have hVb : ∀ k ≤ n, ∀ ω, |V (grid s t n k) ω| ≤ B := fun k hk ω => by
    refine (h.abs_itoProc_le hG hC hG0 hD1' hD2' _ ω).trans ?_
    have h1 : ((grid s t n k : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 (grid_mem hst hk).2
    have h2 : 0 ≤ C * K := mul_nonneg hC h.K_nonneg
    have h3 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3
    linarith
  have hpath : ∀ ω, U t ω * V t ω - U s ω * V s ω =
      ∑ k ∈ Finset.range n, U (grid s t n k) ω *
          (V (grid s t n (k + 1)) ω - V (grid s t n k) ω) +
        ∑ k ∈ Finset.range n, V (grid s t n k) ω *
          (U (grid s t n (k + 1)) ω - U (grid s t n k) ω) +
        brMainSum F G X a s t n ω + ∑ k ∈ Finset.range n, brMartStep F G X M a s t n k ω +
        brErrSum F G X M b a s t n ω := by
    intro ω
    have htel : ∑ k ∈ Finset.range n, (U (grid s t n (k + 1)) ω * V (grid s t n (k + 1)) ω -
        U (grid s t n k) ω * V (grid s t n k) ω) = U t ω * V t ω - U s ω * V s ω :=
      (Finset.sum_range_sub (fun k => U (grid s t n k) ω * V (grid s t n k) ω) n).trans
        (by simp only [grid_self hst hn, grid_zero])
    rw [← htel, brMainSum, brErrSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm := brMartStep_add F G X M a s t n k ω
    simp only [brErrStep]
    linear_combination hm
  -- integrability
  have hmeasU : ∀ r, Measurable (U r) := fun r => ((hU.stronglyAdapted r).mono (𝓕.le r)).measurable
  have hmeasV : ∀ r, Measurable (V r) := fun r => ((hV.stronglyAdapted r).mono (𝓕.le r)).measurable
  have i1 : ∀ k ∈ Finset.range n, Integrable (fun ω => (ξ ω * U (grid s t n k) ω) *
      (V (grid s t n (k + 1)) ω - V (grid s t n k) ω)) P := fun k hk =>
    ((hV.integrable _).sub (hV.integrable _)).bdd_mul (hξm.mul (hmeasU _)).aestronglyMeasurable
      (.of_forall fun ω => abs_mul_le_of_le_one (hξb ω)
        (hUb k (Finset.mem_range.1 hk).le ω))
  have i2 : ∀ k ∈ Finset.range n, Integrable (fun ω => (ξ ω * V (grid s t n k) ω) *
      (U (grid s t n (k + 1)) ω - U (grid s t n k) ω)) P := fun k hk =>
    ((hU.integrable _).sub (hU.integrable _)).bdd_mul (hξm.mul (hmeasV _)).aestronglyMeasurable
      (.of_forall fun ω => abs_mul_le_of_le_one (hξb ω)
        (hVb k (Finset.mem_range.1 hk).le ω))
  have i3 : Integrable (fun ω => ξ ω * brMainSum F G X a s t n ω) P :=
    integrable_of_abs_le (hξm.mul (h.measurable_brMainSum hF hG n))
      (fun ω => abs_mul_le_of_le_one (hξb ω) (h.abs_brMainSum_le hC hD1 hD1' hst n ω))
  have i4 : ∀ k ∈ Finset.range n, Integrable
      (fun ω => ξ ω * brMartStep F G X M a s t n k ω) P := by
    intro k _
    have hp : Measurable fun ω => brMartStep F G X M a s t n k ω := by
      unfold brMartStep
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (((continuous_D1 hF i).measurable.comp (h.measurable_X _)).mul
          ((continuous_D1 hG j).measurable.comp (h.measurable_X _))).mul
        ((((h.measurable_M i _).sub (h.measurable_M i _)).mul
          ((h.measurable_M j _).sub (h.measurable_M j _))).sub
          ((h.measurable_Ab i j _).sub (h.measurable_Ab i j _)))
    refine integrable_of_abs_le (hξm.mul hp)
      (B := (Fintype.card ι : ℝ) ^ 2 * ((C * C) * ((2 * K) * (2 * K) +
        K * (((t : ℝ) - s) / n)))) fun ω => abs_mul_le_of_le_one (hξb ω) ?_
    unfold brMartStep
    refine abs_sum_sum_le_card fun i j => ?_
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (mul_nonneg hC hC)
    · rw [abs_mul]; exact mul_le_mul (abs_D1_le hD1 _ i) (abs_D1_le hD1' _ j) (abs_nonneg _) hC
    · refine (abs_sub _ _).trans (add_le_add ?_ (h.abs_Ab_grid_le hst n k i j ω))
      rw [abs_mul]
      exact mul_le_mul (h.abs_M_sub_le i _ _ ω) (h.abs_M_sub_le j _ _ ω) (abs_nonneg _)
        (by linarith [h.K_nonneg])
  have hS1 := integrable_finsetSum _ i1
  have hS2 := integrable_finsetSum _ i2
  have hS4 := integrable_finsetSum _ i4
  have hUV : Integrable (fun ω => ξ ω * (U t ω * V t ω - U s ω * V s ω)) P := by
    refine integrable_of_abs_le (hξm.mul (((hmeasU t).mul (hmeasV t)).sub
      ((hmeasU s).mul (hmeasV s)))) (B := B * B + B * B) fun ω => abs_mul_le_of_le_one (hξb ω) ?_
    have ht := hUb n le_rfl ω
    have hs := hUb 0 (Nat.zero_le _) ω
    have ht' := hVb n le_rfl ω
    have hs' := hVb 0 (Nat.zero_le _) ω
    rw [grid_self hst hn] at ht ht'
    rw [grid_zero] at hs hs'
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_mul (by assumption) (by assumption) (abs_nonneg _)
        ((abs_nonneg _).trans (by assumption))
  have i5 : Integrable (fun ω => ξ ω * brErrSum F G X M b a s t n ω) P := by
    refine ((((hUV.sub hS1).sub hS2).sub i3).sub hS4).congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, hpath ω]
    simp only [mul_add, Finset.mul_sum, mul_assoc]
    ring
  calc ∫ ω, ξ ω * (U t ω * V t ω - U s ω * V s ω) ∂P
      = ∫ ω, (∑ k ∈ Finset.range n, (ξ ω * U (grid s t n k) ω) *
            (V (grid s t n (k + 1)) ω - V (grid s t n k) ω) +
          ∑ k ∈ Finset.range n, (ξ ω * V (grid s t n k) ω) *
            (U (grid s t n (k + 1)) ω - U (grid s t n k) ω) +
          ξ ω * brMainSum F G X a s t n ω +
          ∑ k ∈ Finset.range n, ξ ω * brMartStep F G X M a s t n k ω +
          ξ ω * brErrSum F G X M b a s t n ω) ∂P := by
        refine integral_congr_ae (.of_forall fun ω => ?_)
        simp only [hpath ω, mul_add, Finset.mul_sum, mul_assoc]
    _ = _ := by
      have a1 : Integrable (fun ω => ∑ k ∈ Finset.range n, (ξ ω * U (grid s t n k) ω) *
            (V (grid s t n (k + 1)) ω - V (grid s t n k) ω) +
          ∑ k ∈ Finset.range n, (ξ ω * V (grid s t n k) ω) *
            (U (grid s t n (k + 1)) ω - U (grid s t n k) ω)) P := hS1.add hS2
      have a2 : Integrable (fun ω => ∑ k ∈ Finset.range n, (ξ ω * U (grid s t n k) ω) *
            (V (grid s t n (k + 1)) ω - V (grid s t n k) ω) +
          ∑ k ∈ Finset.range n, (ξ ω * V (grid s t n k) ω) *
            (U (grid s t n (k + 1)) ω - U (grid s t n k) ω) +
          ξ ω * brMainSum F G X a s t n ω) P := a1.add i3
      have a3 : Integrable (fun ω => ∑ k ∈ Finset.range n, (ξ ω * U (grid s t n k) ω) *
            (V (grid s t n (k + 1)) ω - V (grid s t n k) ω) +
          ∑ k ∈ Finset.range n, (ξ ω * V (grid s t n k) ω) *
            (U (grid s t n (k + 1)) ω - U (grid s t n k) ω) +
          ξ ω * brMainSum F G X a s t n ω +
          ∑ k ∈ Finset.range n, ξ ω * brMartStep F G X M a s t n k ω) P := a2.add hS4
      rw [integral_add a3 i5, integral_add a2 hS4, integral_add a1 i3, integral_add hS1 hS2,
        integral_finsetSum _ i1, integral_finsetSum _ i2, integral_finsetSum _ i4]
      rw [Finset.sum_eq_zero fun k hk => ?_, Finset.sum_eq_zero fun k hk => ?_,
        Finset.sum_eq_zero fun k hk => ?_]
      · ring
      · exact h.integral_mul_brMartStep_eq_zero hF hG hC hD1 hD1' hst n k hξ hξb
      · exact MathFin.LevyQuadraticSums.integral_mul_increment_eq_zero hU (grid_le_succ n k)
          ((hξ.mono (𝓕.mono (le_grid n k))).mul (hV.stronglyAdapted _))
          (fun ω => abs_mul_le_of_le_one (hξb ω) (hVb k (Finset.mem_range.1 hk).le ω))
      · exact MathFin.LevyQuadraticSums.integral_mul_increment_eq_zero hV (grid_le_succ n k)
          ((hξ.mono (𝓕.mono (le_grid n k))).mul (hU.stronglyAdapted _))
          (fun ω => abs_mul_le_of_le_one (hξb ω) (hUb k (Finset.mem_range.1 hk).le ω))

end ItoData

end IGBlueprint.Lib.Semimart

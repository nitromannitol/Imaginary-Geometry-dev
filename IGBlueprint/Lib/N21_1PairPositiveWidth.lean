import IGBlueprint.Lib.N21_1PairFiniteGrid
import IGBlueprint.Lib.N21_1PairAgreement

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The noise oscillation and the associated crossing cost are uniformly
small on sufficiently fine original-clock grids of a fixed finite
horizon. There is no use of a changed Brownian clock. -/
theorem eventual_grid_noise {B : ℝ≥0 → ℝ} (hB : Continuous B) {D : ℝ} (hD : 0 < D)
    (T : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, ∀ j < n+1, ∀ s ≤ T/(n+1:ℕ), |B ((j:ℝ≥0)*(T/(n+1:ℕ))+s)-B ((j:ℝ≥0)*(T/(n+1:ℕ)))| ≤ D := by
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ≥0) T) hB.continuousOn) D hD
  have hlim : Tendsto (fun n : ℕ => ((T/(n+1:ℕ):ℝ≥0):ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      (fun n => ?_)
    change (T:ℝ)/((n+1:ℕ):ℝ) = ((T/(n+1:ℕ):ℝ≥0):ℝ)
    simp only [NNReal.coe_div,NNReal.coe_natCast]
  filter_upwards [hlim.eventually_lt_const hδ] with n hn j hj s hs
  let a : ℝ≥0 := (j:ℝ≥0)*(T/(n+1:ℕ))
  have hN : (0:ℝ≥0) < (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  have hgrid : ((n+1:ℕ):ℝ≥0)*(T/(n+1:ℕ)) = T := mul_div_cancel₀ _ hN.ne'
  have hta : a+s ≤ T := by
    calc
      _ ≤ a+T/(n+1:ℕ) := add_le_add_right hs _
      _ = ((j+1:ℕ):ℝ≥0)*(T/(n+1:ℕ)) := by simp [a,Nat.cast_add,add_mul]
      _ ≤ ((n+1:ℕ):ℝ≥0)*(T/(n+1:ℕ)) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.succ_le_of_lt hj)) zero_le
      _ = T := hgrid
  have ha : a ∈ Icc (0:ℝ≥0) T := ⟨zero_le,(le_self_add : a ≤ a+s).trans hta⟩
  have hd : dist (a+s) a < δ := by
    rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (show 0 ≤ (s:ℝ) from s.2)]
    exact (NNReal.coe_le_coe.2 hs).trans_lt hn
  have hh := huc (a+s) ⟨zero_le,hta⟩ a ha hd
  exact (by simpa only [Real.dist_eq] using hh.le)

/-- Strong existence of the extended two-sided pair from random initial
states whose width has a fixed positive lower bound. The successive grid
solutions are eventually successful and coincide by pathwise uniqueness,
so their eventual value is adapted and continuous on the original space. -/
theorem exists_extended_positive_width {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r m : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r) (hm : 0 < m)
    {z : Ω → ℝ × (ℝ × ℝ)} (hzm : Measurable[F 0] z)
    (hz : ∀ ω, 0 ≤ (z ω).1 ∧ 0 ≤ (z ω).2.1) (hzw : ∀ ω, m ≤ (z ω).1+(z ω).2.1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {R : ℝ → ℝ} (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRpos : ∀ x > 0, 1/x ≤ 2/x+R x) (T : ℝ≥0) :
    ∃ U : IterPaths F z, ∀ᵐ ω ∂P,
      ExtendedPairPath q μ l r R (B · ω) (fun t => (U.1 t ω).1)
        (fun t => (U.1 t ω).2.1) (fun t => (U.1 t ω).2.2) T := by
  classical
  obtain ⟨c,hc,hcb,hce⟩ := exists_trunc_extended_cot hR hRb (show 0 < m/4 by positivity)
  let M := (2/(m/4)+5).toNNReal
  have hcb' (y : ℝ) : |c y| ≤ (M:ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 2/(m/4)+5)]
    exact hcb y
  let A := max |r/(r+2)| |l/(l+2)|
  have hA : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  let D := m/(16*(1+A))
  have hD : 0 < D := by dsimp [D]; positivity
  have hDsmall : D*(1+A) = m/16 := by
    dsimp [D]
    have hn : 1+A ≠ 0 := by linarith
    field_simp
  let N (n : ℕ) : ℕ := n+1
  let h (n : ℕ) : ℝ≥0 := T/(N n:ℕ)
  have hN (n : ℕ) : (0:ℝ≥0) < (N n:ℕ) := by exact_mod_cast Nat.succ_pos n
  have hgrid (n : ℕ) : (N n:ℝ≥0)*h n = T := mul_div_cancel₀ _ (hN n).ne'
  let cost (p η a : ℝ) : ℝ :=
    let M' := D+η*a
    M'+|p/(p+2)| *(M'+Real.sqrt (2*(p+2)*a))
  let K₁ := extendedDriftBound q μ l r M
  let K₂ := extendedDriftBound q (-μ) r l M
  have hcostc (p η : ℝ) : Continuous (cost p η) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).add
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))
  have hcost0 (p η : ℝ) (hp : |p/(p+2)| ≤ A) : cost p η 0 < m/4 := by
    have hle := mul_le_mul_of_nonneg_left (show 1+|p/(p+2)| ≤ 1+A by linarith) hD.le
    simp only [cost,mul_zero,add_zero,Real.sqrt_zero] 
    rw [← show D*(1+|p/(p+2)|) = D+|p/(p+2)| *D by ring]
    linarith
  have hlim : Tendsto (fun n => (h n:ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      (fun n => ?_)
    change (T:ℝ)/((n+1:ℕ):ℝ) = (h n:ℝ)
    simp only [h,N,NNReal.coe_div,NNReal.coe_natCast]
  have hev : ∀ᶠ n in atTop, cost r K₁ (h n) < m/4 ∧ cost l K₂ (h n) < m/4 :=
    (((hcostc r K₁).continuousAt.tendsto.comp hlim).eventually_lt_const (hcost0 r K₁ (le_max_left _ _))).and
      (((hcostc l K₂).continuousAt.tendsto.comp hlim).eventually_lt_const (hcost0 l K₂ (le_max_right _ _)))
  let Good (n : ℕ) (ω : Ω) (U : IterPaths F z) :=
    ((∀ j < N n, ∀ s ≤ h n, |Real.sqrt q*(B ((j:ℝ≥0)*h n+s) ω-B ((j:ℝ≥0)*h n) ω)| ≤ D) ∧
      cost r K₁ (h n) < m/4 ∧ cost l K₂ (h n) < m/4) →
      ExtendedPairPath q μ l r R (B · ω) (fun t => (U.1 t ω).1)
        (fun t => (U.1 t ω).2.1) (fun t => (U.1 t ω).2.2) T
  have hExists (n : ℕ) : ∃ U : IterPaths F z, ∀ᵐ ω ∂P, Good n ω U := by
    by_cases hn : cost r K₁ (h n) < m/4 ∧ cost l K₂ (h n) < m/4
    · obtain ⟨U,-,hU⟩ := exists_extended_finite_grid (μ := μ) (l := l) (r := r) hq hl hr hm hD.le
        hzm hz hzw hnull hB hBc hB₀ hR hRb hRpos hc hcb' hce (h n) hn.1 hn.2 (N n)
      refine ⟨U,hU.mono fun ω hw hn' => ?_⟩
      simpa only [hgrid n] using hw hn'.1
    · let U : IterPaths F z := ⟨fun _ => z,fun t => hzm.mono (F.mono zero_le) le_rfl,fun _ => continuous_const,fun _ => rfl⟩
      exact ⟨U,ae_of_all _ fun ω hw => (hn hw.2).elim⟩
  choose U hU using hExists
  have hgood : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ExtendedPairPath q μ l r R (B · ω) (fun t => ((U n).1 t ω).1)
        (fun t => ((U n).1 t ω).2.1) (fun t => ((U n).1 t ω).2.2) T := by
    filter_upwards [ae_all_iff.2 hU] with ω hu
    have hnoise := eventual_grid_noise (B := fun t => Real.sqrt q*B t ω)
      (continuous_const.mul (hBc ω)) hD T
    filter_upwards [hnoise,hev] with n hn he
    apply hu n
    refine ⟨fun j hj s hs => ?_,he⟩
    have hh := hn j hj s hs
    simpa only [← mul_sub] using hh
  have hstable : ∀ᵐ ω ∂P, ∃ n, ∀ k ≥ n, ∀ t ≤ T, (U k).1 t ω = (U n).1 t ω := by
    filter_upwards [hgood] with ω hw
    obtain ⟨n,hn⟩ := eventually_atTop.1 hw
    refine ⟨n,fun k hk t ht => ?_⟩
    have he : (U k).1 0 ω = (U n).1 0 ω := ((U k).2.2.2 ω).trans ((U n).2.2.2 ω).symm
    have hc₁ := (U k).2.2.1 ω
    have hc₂ := (U n).2.2.1 ω
    have hpos : 0 < ((U k).1 0 ω).1+((U k).1 0 ω).2.1 := by
      rw [(U k).2.2.2]
      exact hm.trans_le (hzw ω)
    have hh := extended_pair_uniqueness hl hr hR hRb hRpos (hn k hk) (hn n le_rfl)
      hc₁.fst hc₂.fst hc₁.snd.fst hc₂.snd.fst hc₁.snd.snd hc₂.snd.snd
      (congrArg Prod.fst he) (congrArg (fun v => v.2.1) he) (congrArg (fun v => v.2.2) he) hpos t ht
    exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)
  obtain ⟨V,hV⟩ := exists_eventual_grid_limit hzm hnull T U hstable
  refine ⟨V,?_⟩
  filter_upwards [hV,hgood] with ω hV' hgood'
  obtain ⟨n,hn⟩ := hV'
  obtain ⟨j,hj⟩ := eventually_atTop.1 hgood'
  let k := max n j
  have hk := hn k (le_max_left _ _)
  exact (hj k (le_max_right _ _)).congr
    (fun t ht => congrArg Prod.fst (hk t ht).symm)
    (fun t ht => congrArg (fun v => v.2.1) (hk t ht).symm)
    (fun t ht => congrArg (fun v => v.2.2) (hk t ht).symm)

end IGBlueprint.Lib.N21_1Pair

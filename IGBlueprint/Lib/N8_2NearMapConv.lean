import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2NearMark

/-!
# Node 8.2: the restart states converge in law

When the clock paths converge in law, the mark positions converge and the shift of the driver tends
to zero, the restart states built from them converge in law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec2.Assembly3 InteractingSLE.Sec2.TwoSeed InteractingSLE.Sec2.Jacobi
open InteractingSLE.Supp12.Aux4 InteractingSLE.Supp12.DS3Reach

/-- The restart states converge in law when the marks and the clock paths do. -/
theorem tendsto_nearMap {R : ℝ≥0} (hR : 0 < R) {nL nR : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hk : (R:ℝ) ^ 2 / (8 * δ ^ 2) < 1) (yL : Fin nL → ℝ) (yR : Fin nR → ℝ) {pL : ℕ → Fin nL → ℝ}
    {pR : ℕ → Fin nR → ℝ} (hpL : ∀ i, yL i ≠ 0 → Tendsto (fun n => pL n i) atTop (𝓝 (yL i)))
    (hpR : ∀ j, yR j ≠ 0 → Tendsto (fun n => pR n j) atTop (𝓝 (yR j))) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) {Q : ℕ → ProbabilityMeasure C(Icc (0 : ℝ≥0) R, ℝ)}
    {Q₀ : ProbabilityMeasure C(Icc (0 : ℝ≥0) R, ℝ)} (hQ : Tendsto Q atTop (𝓝 Q₀))
    (g : BoundedContinuousFunction (St nL nR) ℝ) :
    Tendsto (fun n => ∫ V, g (e n + (nearMap δ yL yR (pL n) (pR n) V).1,
        (nearMap δ yL yR (pL n) (pR n) V).2)
      ∂(Q n : Measure C(Icc (0 : ℝ≥0) R, ℝ))) atTop
      (𝓝 (∫ V, g (restartMap δ yL yR V) ∂(Q₀ : Measure C(Icc (0 : ℝ≥0) R, ℝ)))) := by
  classical
  set xL : ℕ → Fin nL → ℝ := fun n i => if yL i = 0 then 0 else pL n i with hxL
  set xR : ℕ → Fin nR → ℝ := fun n j => if yR j = 0 then 0 else pR n j with hxR
  set Φ₀ : C(Icc (0 : ℝ≥0) R, ℝ) → St nL nR := restartMap δ yL yR with hΦ₀
  set Φ : ℕ → C(Icc (0 : ℝ≥0) R, ℝ) → St nL nR := fun n V =>
    (e n + (restartMap δ (xL n) (xR n) V).1, (restartMap δ (xL n) (xR n) V).2) with hΦ
  have hΦ₀c : Continuous Φ₀ := continuous_restartMap hR hδ hk yL yR
  have hΦc : ∀ n, Continuous (Φ n) := fun n => by
    have h := continuous_restartMap hR hδ hk (xL n) (xR n)
    exact (continuous_const.add h.fst).prodMk h.snd
  -- eventually the marks away from the start do not vanish
  have hne : ∀ᶠ n in atTop, (∀ i, yL i ≠ 0 → pL n i ≠ 0) ∧ ∀ j, yR j ≠ 0 → pR n j ≠ 0 := by
    refine Eventually.and (eventually_all.2 fun i => ?_) (eventually_all.2 fun j => ?_)
    · by_cases h : yL i = 0
      · exact Eventually.of_forall fun n h' => absurd h h'
      · exact ((hpL i h).eventually_ne h).mono fun n hn _ => hn
    · by_cases h : yR j = 0
      · exact Eventually.of_forall fun n h' => absurd h h'
      · exact ((hpR j h).eventually_ne h).mono fun n hn _ => hn
  have hcongr : ∀ᶠ n in atTop, ∀ V : C(Icc (0 : ℝ≥0) R, ℝ),
      Φ n V = (e n + (nearMap δ yL yR (pL n) (pR n) V).1, (nearMap δ yL yR (pL n) (pR n) V).2) := by
    filter_upwards [hne] with n hn V
    have : restartMap δ (xL n) (xR n) V = nearMap δ yL yR (pL n) (pR n) V := by
      unfold restartMap nearMap
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
      · by_cases h : yL i = 0
        · simp [hxL, h]
        · simp [hxL, h, hn.1 i h]
      · by_cases h : yR j = 0
        · simp [hxR, h]
        · simp [hxR, h, hn.2 j h]
    simp only [hΦ, this]
  set C : ℝ := (1 - (R:ℝ) ^ 2 / (8 * δ ^ 2))⁻¹ with hC
  have hC0 : 0 ≤ C := inv_nonneg.2 (by linarith)
  set aL : ℕ → Fin nL → ℝ := fun n i => if yL i = 0 then 0 else |pL n i - yL i| with haL
  set aR : ℕ → Fin nR → ℝ := fun n j => if yR j = 0 then 0 else |pR n j - yR j| with haR
  set ε : ℕ → ℝ := fun n => |e n| + C * ((∑ i, aL n i) + ∑ j, aR n j) with hε
  have haL0 : ∀ n i, 0 ≤ aL n i := fun n i => by
    simp only [haL]; split <;> positivity
  have haR0 : ∀ n j, 0 ≤ aR n j := fun n j => by
    simp only [haR]; split <;> positivity
  have hε0 : ∀ n, 0 ≤ ε n := fun n => add_nonneg (abs_nonneg _) (mul_nonneg hC0 (add_nonneg
    (Finset.sum_nonneg fun i _ => haL0 n i) (Finset.sum_nonneg fun j _ => haR0 n j)))
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ i, aL n i) atTop (𝓝 (∑ _i : Fin nL, (0:ℝ))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      by_cases h : yL i = 0
      · simp [haL, h]
      · have := ((hpL i h).sub_const (yL i)).abs
        rw [sub_self, abs_zero] at this
        simpa [haL, h] using this
    have h2 : Tendsto (fun n => ∑ j, aR n j) atTop (𝓝 (∑ _j : Fin nR, (0:ℝ))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      by_cases h : yR j = 0
      · simp [haR, h]
      · have := ((hpR j h).sub_const (yR j)).abs
        rw [sub_self, abs_zero] at this
        simpa [haR, h] using this
    have h3 := he.abs.add ((h1.add h2).const_mul C)
    simpa [hε] using h3
  have hRmem : (R : ℝ) ∈ Icc (0 : ℝ) R := ⟨NNReal.coe_nonneg R, le_rfl⟩
  have hdist : ∀ᶠ n in atTop, ∀ V, dist (Φ n V) (Φ₀ V) ≤ ε n := by
    filter_upwards [hcongr] with n hn V
    rw [hn V]
    have hsL : ∀ i, aL n i ≤ (∑ i, aL n i) + ∑ j, aR n j := fun i =>
      (Finset.single_le_sum (fun i _ => haL0 n i) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => haR0 n j))
    have hsR : ∀ j, aR n j ≤ (∑ i, aL n i) + ∑ j, aR n j := fun j =>
      (Finset.single_le_sum (fun j _ => haR0 n j) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => haL0 n i))
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · have : dist (e n + drv V R) (drv V R) = |e n| := by
        rw [Real.dist_eq, add_sub_cancel_right]
      change dist (e n + drv V R) (drv V R) ≤ ε n
      rw [this]
      exact le_add_of_nonneg_right (mul_nonneg hC0 (add_nonneg
        (Finset.sum_nonneg fun i _ => haL0 n i) (Finset.sum_nonneg fun j _ => haR0 n j)))
    rw [Prod.dist_eq]
    refine max_le ((dist_pi_le_iff (hε0 n)).2 fun i => ?_) ((dist_pi_le_iff (hε0 n)).2 fun j => ?_)
    · change dist ((if yL i = 0 then InteractingSLE.Supp12.Aux4.low V R else mark (FL δ) (pL n i) V R)
          - drv V R)
        ((if yL i = 0 then InteractingSLE.Supp12.Aux4.low V R else mark (FL δ) (yL i) V R) - drv V R)
          ≤ ε n
      by_cases h : yL i = 0
      · rw [if_pos h, if_pos h, dist_self]; exact hε0 n
      rw [if_neg h, if_neg h, Real.dist_eq, sub_sub_sub_cancel_right]
      refine (abs_mark_sub_mark_le (isCut_FL hδ) hk V (pL n i) (yL i) hRmem).trans ?_
      have hi : aL n i = |pL n i - yL i| := by simp [haL, h]
      rw [← hC, ← hi]
      exact (mul_le_mul_of_nonneg_left (hsL i) hC0).trans (le_add_of_nonneg_left (abs_nonneg _))
    · change dist ((if yR j = 0 then InteractingSLE.Supp12.Aux4.upp V R else mark (FR δ) (pR n j) V R)
          - drv V R)
        ((if yR j = 0 then InteractingSLE.Supp12.Aux4.upp V R else mark (FR δ) (yR j) V R) - drv V R)
          ≤ ε n
      by_cases h : yR j = 0
      · rw [if_pos h, if_pos h, dist_self]; exact hε0 n
      rw [if_neg h, if_neg h, Real.dist_eq, sub_sub_sub_cancel_right]
      refine (abs_mark_sub_mark_le (isCut_FR hδ) hk V (pR n j) (yR j) hRmem).trans ?_
      have hj : aR n j = |pR n j - yR j| := by simp [haR, h]
      rw [← hC, ← hj]
      exact (mul_le_mul_of_nonneg_left (hsR j) hC0).trans (le_add_of_nonneg_left (abs_nonneg _))
  -- weak convergence of the image laws
  have hlaw : Tendsto (fun n => (Q n).map (Φ n)) atTop
      (𝓝 (Q₀.map Φ₀)) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f ⟨B, hB⟩ ⟨L, hL⟩ => ?_
    have hfc := hL.continuous
    have hmap : ∀ (ν : ProbabilityMeasure C(Icc (0 : ℝ≥0) R, ℝ))
        (φ : C(Icc (0 : ℝ≥0) R, ℝ) → St nL nR) (hφ : Continuous φ),
        ∫ x, f x ∂((ν.map φ : ProbabilityMeasure (St nL nR)) :
            Measure (St nL nR))
          = ∫ V, f (φ V) ∂(ν : Measure C(Icc (0 : ℝ≥0) R, ℝ)) := fun ν φ hφ => by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map hφ.measurable.aemeasurable hfc.aestronglyMeasurable
    simp only [hmap _ _ (hΦc _), hmap _ _ hΦ₀c]
    have h0 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ
      (BoundedContinuousFunction.mkOfBound ⟨fun V => f (Φ₀ V), hfc.comp hΦ₀c⟩ B fun x y => hB _ _)
    change Tendsto (fun n => ∫ V, f (Φ₀ V) ∂(Q n : Measure C(Icc (0 : ℝ≥0) R, ℝ))) atTop
      (𝓝 (∫ V, f (Φ₀ V) ∂(Q₀ : Measure C(Icc (0 : ℝ≥0) R, ℝ)))) at h0
    have hint : ∀ (n : ℕ) (φ : C(Icc (0 : ℝ≥0) R, ℝ) → St nL nR), Continuous φ →
        Integrable (fun V => f (φ V)) (Q n : Measure C(Icc (0 : ℝ≥0) R, ℝ)) := fun n φ hφ =>
      (BoundedContinuousFunction.mkOfBound ⟨fun V => f (φ V), hfc.comp hφ⟩ B
        fun x y => hB _ _).integrable _
    have hd : Tendsto (fun n => (∫ V, f (Φ n V) ∂(Q n : Measure C(Icc (0 : ℝ≥0) R, ℝ)))
        - ∫ V, f (Φ₀ V) ∂(Q n : Measure C(Icc (0 : ℝ≥0) R, ℝ))) atTop (𝓝 0) := by
      have hLε : Tendsto (fun n => (L : ℝ) * ε n) atTop (𝓝 0) := by
        simpa using hεt.const_mul (L : ℝ)
      refine squeeze_zero_norm' ?_ hLε
      filter_upwards [hdist] with n hn
      rw [← integral_sub (hint n _ (hΦc n)) (hint n _ hΦ₀c)]
      refine (norm_integral_le_of_norm_le_const (C := (L : ℝ) * ε n)
        (Eventually.of_forall fun V => ?_)).trans_eq (by simp)
      rw [← dist_eq_norm]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hn V) L.coe_nonneg)
    have := hd.add h0
    simpa using this
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlaw g
  have hmapg : ∀ (ν : ProbabilityMeasure C(Icc (0 : ℝ≥0) R, ℝ))
      (φ : C(Icc (0 : ℝ≥0) R, ℝ) → St nL nR) (hφ : Continuous φ),
      ∫ x, g x ∂((ν.map φ : ProbabilityMeasure (St nL nR)) :
          Measure (St nL nR))
        = ∫ V, g (φ V) ∂(ν : Measure C(Icc (0 : ℝ≥0) R, ℝ)) := fun ν φ hφ => by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map hφ.measurable.aemeasurable g.continuous.aestronglyMeasurable
  simp only [hmapg _ _ (hΦc _), hmapg _ _ hΦ₀c] at hg
  refine hg.congr' ?_
  filter_upwards [hcongr] with n hn
  simp only [hn]

end IGBlueprint.Lib.N8_2Arc

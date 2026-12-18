import IGBlueprint.Lib.N21_1DiskProcessSum
import IGBlueprint.Lib.N21_1DiskMaximal
import MathFin.Probability.Analysis.FiniteMeasureCauchySchwarz
import InteractingSLE.Spec.Sec6.Prop65DDSLimit

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- A sequence of continuous martingales which stabilize at deterministic
horizons and whose terminal values are square-Cauchy has a deterministic
subsequence converging uniformly on the whole time axis almost surely. -/
theorem exists_uniform_martingale_subseq (S : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℕ → Ω → ℝ) (T : ℕ → ℝ≥0)
    (hS : ∀ n,Martingale (S n) F P ∧ ∀ ω,Continuous (S n · ω))
    (hT : ∀ n t,T n ≤ t → S n t=Y n) (hL : ∀ n,MemLp (Y n) 2 P)
    (hC : Tendsto (fun p : ℕ × ℕ => ∫ ω,(Y p.1 ω-Y p.2 ω)^2 ∂P) atTop (𝓝 0)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ᵐ ω ∂P, let J : ℝ≥0 → ℝ := fun t => limUnder atTop fun n => S (f n) t ω
        Continuous J ∧ TendstoUniformly (fun n t => S (f n) t ω) J atTop := by
  let e (k : ℕ) := (1/2:ℝ)^k
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have hcut (k : ℕ) : ∃ N : ℕ,∀ m n, N ≤ m → N ≤ n → ∫ ω,(Y m ω-Y n ω)^2 ∂P ≤ (e k)^4 := by
    have hh := hC.eventually (gt_mem_nhds (show 0 < (e k)^4 by positivity))
    obtain ⟨p,hp⟩ := eventually_atTop.1 hh
    refine ⟨max p.1 p.2,fun m n hm hn => ?_⟩
    exact (hp (m,n) ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hn⟩).le
  choose N hN using hcut
  let f : ℕ → ℕ := Nat.rec (N 0) (fun k j => max (j+1) (N (k+1)))
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun k => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hfN (k : ℕ) : N k ≤ f k := by cases k <;> simp [f]
  let D (k : ℕ) := S (f (k+1))-S (f k)
  let U (k : ℕ) := max (T (f (k+1))) (T (f k))
  let E (k : ℕ) : Set Ω := {ω | ∃ t ≤ U k,e k ≤ |D k t ω|}
  have hD (k : ℕ) : Martingale (D k) F P := (hS _).1.sub (hS _).1
  have hDc (k : ℕ) (ω : Ω) : Continuous (D k · ω) := ((hS _).2 ω).sub ((hS _).2 ω)
  have hDU (k : ℕ) : D k (U k)=Y (f (k+1))-Y (f k) := by
    unfold D U
    simp only [Pi.sub_apply]
    rw [hT _ _ (le_max_left _ _),hT _ _ (le_max_right _ _)]
  have hprob (k : ℕ) : P (E k) ≤ ENNReal.ofReal (e k) := by
    have hbound := (radial_martingale_maximal (hD k) (hDc k) (U k) (he k)).2
    change e k * P.real (E k) ≤ _ at hbound
    have hh : MemLp (D k (U k)) 2 P := by rw [hDU]; exact (hL _).sub (hL _)
    have h1 := MathFin.integral_abs_le_sqrt_integral_sq hh
    have h2 : (∫ ω,D k (U k) ω ^2 ∂P) ≤ (e k)^4 := by
      simp only [hDU,Pi.sub_apply]
      exact hN k _ _ ((hfN k).trans (hf.monotone (Nat.le_succ k))) (hfN k)
    have hr : Real.sqrt (∫ ω,D k (U k) ω ^2 ∂P) ≤ (e k)^2 := by
      refine (Real.sqrt_le_sqrt h2).trans ?_
      rw [show (e k)^4=((e k)^2)^2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h3 : P.real (E k) ≤ e k := by
      have h := hbound.trans (h1.trans hr)
      exact (le_of_mul_le_mul_left (by simpa only [pow_two] using h) (he k))
    have h4 := ENNReal.ofReal_le_ofReal h3
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h4
  have hsum : ∑' k,P (E k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hprob)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (he k).le) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  refine ⟨f,hf,?_⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  have hincr : ∀ᶠ k in atTop,∀ t ∈ (univ : Set ℝ≥0),|S (f (k+1)) t ω-S (f k) t ω| ≤ e k := by
    filter_upwards [hω] with k hk t _
    have hle (t : ℝ≥0) (ht : t ≤ U k) : |D k t ω| ≤ e k := by
      apply le_of_lt
      exact lt_of_not_ge fun h => hk ⟨t,ht,h⟩
    change |D k t ω| ≤ e k
    by_cases ht : t ≤ U k
    · exact hle t ht
    · have hgt := (not_le.1 ht).le
      have hEq : D k t=D k (U k) := by
        rw [hDU]
        unfold D
        simp only [Pi.sub_apply]
        rw [hT _ _ ((le_max_left _ _).trans hgt),hT _ _ ((le_max_right _ _).trans hgt)]
      rw [hEq]
      exact hle _ le_rfl
  have hlim := (InteractingSLE.Sec6.Prop65.tendstoUniformlyOn_limUnder_of_geometric (f := fun k t => S (f k) t ω) (s := univ) hincr).2
  rw [tendstoUniformlyOn_univ] at hlim
  exact ⟨hlim.continuous (Frequently.of_forall fun n => (hS _).2 ω),hlim⟩

end IGBlueprint.Lib.N21_1Pair

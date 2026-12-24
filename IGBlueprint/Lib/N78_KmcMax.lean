import IGBlueprint.Lib.N78_KmvBal

/-!
# Node 78.1, convergence of the means: Doob's inequality from a stop on

`grid_max`: along a discrete filtration the conditional means of `f` leave the first one by `ε` with probability at most the `L¹`
distance of the first one to the conditional mean given a larger σ-algebra, divided by `ε`. `liminf_le`: sets of small probability which
contain a point from some index on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmc

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem grid_max {f : Ω → ℝ} (𝒢 : Filtration ℕ mΩ) {g : Ω → ℝ} (hg : Integrable g P)
    (hgf : ∀ i, P[g | 𝒢 i] =ᵐ[P] P[f | 𝒢 i]) (ε : ℝ≥0) (N : ℕ) :
    ε * P {ω | ∃ i ≤ N, (ε : ℝ) ≤ |(P[f | 𝒢 i]) ω - (P[f | 𝒢 0]) ω|} ≤ eLpNorm (g - P[f | 𝒢 0]) 1 P := by
  set M₀ := P[f | 𝒢 0] with hM₀
  set d : Ω → ℝ := g - M₀ with hd
  have hdi : Integrable d P := hg.sub integrable_condExp
  have hM : Martingale (fun i => P[d | 𝒢 i]) 𝒢 P := martingale_condExp d 𝒢 P
  have hsub : Submartingale (fun i => P[d | 𝒢 i] ⊔ -P[d | 𝒢 i]) 𝒢 P := hM.submartingale.sup hM.neg.submartingale
  have habs : ∀ i ω, (P[d | 𝒢 i] ⊔ -P[d | 𝒢 i]) ω = |(P[d | 𝒢 i]) ω| := fun i ω => rfl
  have heq : ∀ i, ∀ᵐ ω ∂P, (P[d | 𝒢 i]) ω = (P[f | 𝒢 i]) ω - M₀ ω := fun i => by
    have h1 := condExp_sub hg (integrable_condExp (m := 𝒢 0) (μ := P) (f := f)) (𝒢 i)
    have h2 : P[M₀ | 𝒢 i] = M₀ :=
      condExp_of_stronglyMeasurable (𝒢.le i) (stronglyMeasurable_condExp.mono (𝒢.mono (Nat.zero_le i))) integrable_condExp
    filter_upwards [h1, hgf i] with ω a b
    rw [hd, a, Pi.sub_apply, b, h2]
  have h1 := MeasureTheory.maximal_ineq hsub (fun i ω => (abs_nonneg _).trans_eq (habs i ω).symm) (ε := ε) N
  refine (mul_le_mul_right (measure_mono_ae ?_) _).trans (h1.trans ?_)
  · filter_upwards [ae_all_iff.2 heq] with ω h2
    rintro ⟨i, hi, h3⟩
    refine h3.trans ?_
    rw [← h2 i, ← habs]
    exact Finset.le_sup' (fun k => (P[d | 𝒢 k] ⊔ -P[d | 𝒢 k]) ω) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · have h3 : Integrable (fun ω => |(P[d | 𝒢 N]) ω|) P := integrable_condExp.abs
    refine le_trans (ENNReal.ofReal_le_ofReal (setIntegral_le_integral h3 (Eventually.of_forall fun ω => abs_nonneg _))) ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_condExp_le_eLpNorm (m := 𝒢 N) d le_rfl)
    show ENNReal.ofReal (∫ ω, |(P[d | 𝒢 N]) ω| ∂P) = _
    rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun ω => abs_nonneg _)]
    exact lintegral_congr fun ω => (Real.enorm_eq_ofReal_abs _).symm

omit [IsProbabilityMeasure P] in
/-- A set whose points are in `A n` from some `n` on has at most the common bound of the `P (A n)`. -/
theorem liminf_le {A : ℕ → Set Ω} {b : ℝ≥0∞} (hA : ∀ n, P (A n) ≤ b) {D : Set Ω} (hD : ∀ᵐ ω ∂P, ω ∈ D → ∀ᶠ n in atTop, ω ∈ A n) :
    P D ≤ b := by
  have h1 : P D ≤ P (⋃ m, ⋂ n ≥ m, A n) := by
    refine measure_mono_ae ?_
    filter_upwards [hD] with ω h hω
    obtain ⟨m, hm⟩ := eventually_atTop.1 (h hω)
    exact mem_iUnion.2 ⟨m, mem_iInter₂.2 hm⟩
  have hmono : Monotone fun m => ⋂ n ≥ m, A n := fun m m' hmm => biInter_mono (fun n (hn : m' ≤ n) => hmm.trans hn) fun _ _ => le_rfl
  rw [hmono.measure_iUnion] at h1
  exact h1.trans (iSup_le fun m => (measure_mono (biInter_subset_of_mem (le_refl m))).trans (hA m))

end IGBlueprint.Lib.N78_Kmc

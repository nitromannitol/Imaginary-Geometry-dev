import IGBlueprint.Laws
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Node 12.1: total variation on decreasing observations

`tv_small`: two probability laws which agree on the intersection of a decreasing sequence of
`σ`-algebras are close in total variation on a late one (Hilbert space form of the convergence of a
reverse martingale).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

/-- A function measurable for every member of a decreasing sequence of `σ`-algebras, modulo null sets,
is measurable for the intersection, modulo null sets. -/
theorem aesm_iInf {X : Type*} [mX : MeasurableSpace X] {ρ : Measure X} {m : ℕ → MeasurableSpace X}
    (ha : Antitone m) {f : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable[m n] f ρ) :
    ∃ g : X → ℝ, Measurable[⨅ n, m n] g ∧ f =ᵐ[ρ] g := by
  choose g hg hfg using hf
  refine ⟨fun x => limsup (fun n => g n x) atTop, ?_, ?_⟩
  · refine measurable_iff_comap_le.2 (le_iInf fun N => ?_)
    rw [← measurable_iff_comap_le]
    have e : (fun x => limsup (fun n => g n x) atTop) =
        fun x => limsup (fun n => g (n + N) x) atTop :=
      funext fun x => (limsup_nat_add (fun n => g n x) N).symm
    rw [e]
    have h1 : ∀ n, Measurable[m N] (g (n + N)) := fun n =>
      ((hg (n + N)).measurable).mono (ha (Nat.le_add_left N n)) le_rfl
    exact @Measurable.limsup ℝ X _ _ _ (m N) _ _ _ (fun n x => g (n + N) x) h1
  · filter_upwards [ae_all_iff.2 hfg] with x hx
    simp only [← hx, limsup_const]

theorem tv_small {X : Type*} [mX : MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {m : ℕ → MeasurableSpace X} (hm : ∀ n, m n ≤ mX) (ha : Antitone m)
    (hT : ∀ A, MeasurableSet[⨅ n, m n] A → P A = Q A) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ A, MeasurableSet[m n] A → |(P A).toReal - (Q A).toReal| ≤ ε := by
  set ρ : Measure X := P + Q with hρ
  have hPρ : P ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQρ : Q ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hP1 : ∀ᵐ x ∂ρ, P.rnDeriv ρ x ≤ 1 := Measure.rnDeriv_le_one_of_le (Measure.le_add_right le_rfl)
  have hQ1 : ∀ᵐ x ∂ρ, Q.rnDeriv ρ x ≤ 1 := Measure.rnDeriv_le_one_of_le (Measure.le_add_left le_rfl)
  set φ : X → ℝ := fun x => (P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal with hφ
  have hφm : Measurable φ := (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hφ1 : ∀ᵐ x ∂ρ, ‖φ x‖ ≤ 1 := by
    filter_upwards [hP1, hQ1] with x h1 h2
    have h3 : (P.rnDeriv ρ x).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    have h4 : (Q.rnDeriv ρ x).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h2)
    have h5 := ENNReal.toReal_nonneg (a := P.rnDeriv ρ x)
    have h6 := ENNReal.toReal_nonneg (a := Q.rnDeriv ρ x)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simp only [hφ]; linarith, by simp only [hφ]; linarith⟩
  have hφL : MemLp φ 2 ρ := MemLp.of_bound hφm.aestronglyMeasurable 1 hφ1
  -- the pairing with the difference of the densities
  have pair : ∀ f : X → ℝ, Integrable f ρ → ∫ x, f x * φ x ∂ρ = ∫ x, f x ∂P - ∫ x, f x ∂Q := by
    intro f hf
    have h1 : Integrable (fun x => f x * (P.rnDeriv ρ x).toReal) ρ :=
      hf.mul_bdd (c := 1) (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable
        (hP1.mono fun x h => by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h))
    have h2 : Integrable (fun x => f x * (Q.rnDeriv ρ x).toReal) ρ :=
      hf.mul_bdd (c := 1) (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable
        (hQ1.mono fun x h => by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h))
    simp only [hφ, mul_sub]
    rw [integral_sub h1 h2]
    congr 1
    · rw [← integral_toReal_rnDeriv_mul hPρ]; simp only [mul_comm]
    · rw [← integral_toReal_rnDeriv_mul hQρ]; simp only [mul_comm]
  set Φ : Lp ℝ 2 ρ := hφL.toLp φ with hΦ
  let V : ℕ → Submodule ℝ (Lp ℝ 2 ρ) := fun n => lpMeas ℝ ℝ (m n) 2 ρ
  have hV : ∀ n, CompleteSpace (V n) := fun n => by
    have : Fact (m n ≤ mX) := ⟨hm n⟩
    exact inferInstanceAs (CompleteSpace (lpMeas ℝ ℝ (m n) 2 ρ))
  have hVa : Antitone V := fun a b hab f hf =>
    mem_lpMeas_iff_aestronglyMeasurable.2 ((mem_lpMeas_iff_aestronglyMeasurable.1 hf).mono (ha hab))
  have hO : Monotone fun n => (V n)ᗮ := fun a b hab => Submodule.orthogonal_le (hVa hab)
  set S : Submodule ℝ (Lp ℝ 2 ρ) := (⨆ n, (V n)ᗮ).topologicalClosure with hS
  have hSc : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hlim := Submodule.starProjection_tendsto_closure_iSup (fun n => (V n)ᗮ) hO Φ
  -- the limit is measurable for every member
  set Ψ : Lp ℝ 2 ρ := Φ - S.starProjection Φ with hΨ
  have hΨS : Ψ ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hΨV : ∀ n, Ψ ∈ V n := fun n => by
    have h1 : (V n)ᗮ ≤ S := (le_iSup (fun n => (V n)ᗮ) n).trans (Submodule.le_topologicalClosure _)
    have h2 := Submodule.orthogonal_le h1 hΨS
    rwa [Submodule.orthogonal_orthogonal] at h2
  have hΨ0 : Ψ = 0 := by
    obtain ⟨g, hg, hfg⟩ := aesm_iInf ha fun n => mem_lpMeas_iff_aestronglyMeasurable.1 (hΨV n)
    have hΨi : Integrable (Ψ : X → ℝ) ρ := (Lp.memLp Ψ).integrable (by norm_num)
    have h1 : ∫ x, Ψ x * φ x ∂ρ = 0 := by
      rw [pair _ hΨi, sub_eq_zero, integral_congr_ae (hPρ.ae_eq hfg), integral_congr_ae (hQρ.ae_eq hfg)]
      have hle : (⨅ n, m n) ≤ mX := (iInf_le m 0).trans (hm 0)
      have e : P.trim hle = Q.trim hle := by
        refine @Measure.ext X (⨅ n, m n) _ _ fun A hA => ?_
        rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA, hT A hA]
      rw [integral_trim hle hg.stronglyMeasurable, integral_trim hle hg.stronglyMeasurable, e]
    have h2 : inner ℝ Ψ Φ = 0 := by
      rw [L2.inner_def, ← h1]
      refine integral_congr_ae ?_
      filter_upwards [hφL.coeFn_toLp] with x hx
      rw [hΦ, hx]
      simp [mul_comm]
    have h3 : inner ℝ Ψ Ψ = 0 := by
      have h4 : inner ℝ Ψ (S.starProjection Φ) = 0 := by
        rw [real_inner_comm]
        exact hΨS _ (Submodule.starProjection_apply_mem _ _)
      calc inner ℝ Ψ Ψ = inner ℝ Ψ Φ - inner ℝ Ψ (S.starProjection Φ) := by rw [← inner_sub_right]
        _ = 0 := by rw [h2, h4, sub_zero]
    exact inner_self_eq_zero.1 h3
  -- the projections tend to zero
  have hp : ∀ n, (V n).starProjection Φ = Φ - (V n)ᗮ.starProjection Φ := fun n => by
    rw [Submodule.starProjection_orthogonal_val]; abel
  have hlim' : Tendsto (fun n => (V n).starProjection Φ) atTop (𝓝 0) := by
    simp only [hp]
    have := (tendsto_const_nhds (x := Φ)).sub hlim
    rwa [show Φ - (⨆ n, (V n)ᗮ).topologicalClosure.starProjection Φ = 0 from hΨ0] at this
  obtain ⟨n, hn⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 hlim').eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))).exists
  refine ⟨n, fun A hA => ?_⟩
  have hAm := hm n A hA
  have hAL : MemLp (A.indicator fun _ => (1 : ℝ)) 2 ρ := memLp_indicator_const 2 hAm 1 (Or.inr (measure_ne_top _ _))
  set a : Lp ℝ 2 ρ := hAL.toLp _ with haL
  have haV : a ∈ V n := by
    refine mem_lpMeas_iff_aestronglyMeasurable.2 ⟨A.indicator fun _ => 1, ?_, hAL.coeFn_toLp⟩
    exact stronglyMeasurable_const.indicator hA
  have e1 : (P A).toReal - (Q A).toReal = inner ℝ a Φ := by
    have h1 := pair (A.indicator fun _ => (1 : ℝ)) (hAL.integrable (by norm_num))
    rw [integral_indicator_const _ hAm, integral_indicator_const _ hAm] at h1
    simp only [smul_eq_mul, mul_one] at h1
    rw [show (P A).toReal = P.real A from rfl, show (Q A).toReal = Q.real A from rfl, ← h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφL.coeFn_toLp, hAL.coeFn_toLp] with x hx hx'
    rw [hΦ, hx, haL, hx']
    simp [mul_comm]
  have e2 : inner ℝ a Φ = inner ℝ a ((V n).starProjection Φ) := by
    have h1 : inner ℝ a (Φ - (V n).starProjection Φ) = 0 :=
      Submodule.sub_starProjection_mem_orthogonal (K := V n) Φ a haV
    rw [inner_sub_right, sub_eq_zero] at h1
    exact h1
  have hna : ‖a‖ ≤ 2 := by
    rw [haL, Lp.norm_toLp, eLpNorm_indicator_const hAm (by norm_num) (by norm_num)]
    have h1 : ρ A ≤ 2 := (measure_mono (subset_univ _)).trans (by rw [hρ]; simp; norm_num)
    have h2 : (ρ A) ^ (1 / (2 : ℝ≥0∞).toReal) ≤ 2 := by
      calc (ρ A) ^ (1 / (2 : ℝ≥0∞).toReal) ≤ (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) := by gcongr
        _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by simp
    simp only [enorm_one, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using h2)
  rw [e1, e2, ← Real.norm_eq_abs]
  calc _ ≤ ‖a‖ * ‖(V n).starProjection Φ‖ := norm_inner_le_norm _ _
    _ ≤ 2 * (ε / 2) := by gcongr
    _ = ε := by ring

end IGBlueprint.Lib.N12_1Fin

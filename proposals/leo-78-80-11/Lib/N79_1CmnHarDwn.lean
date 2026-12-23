import InteractingSLE.Stochastic.Martingale.Backward
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# `HarmonicPart` of 79.1: almost sure convergence along a decreasing sequence of sigma fields

For `f` in `L²` the conditional expectations given a decreasing sequence `𝒢 n` converge almost surely, along the whole
sequence, to the one given the intersection: the maximal inequality for the reversed sequence and convergence in `L¹`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1CmnHar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : ℕ → MeasurableSpace Ω}

/-- The sigma fields in reversed order from `M` on. -/
def rev (hle : ∀ n, 𝒢 n ≤ mΩ) (hanti : Antitone 𝒢) (M : ℕ) : Filtration ℕ mΩ where
  seq k := 𝒢 (M - k)
  mono' _ _ h := hanti (Nat.sub_le_sub_left h M)
  le' _ := hle _

/-- The maximal inequality for the reversed sequence. -/
theorem max_rev (hle : ∀ n, 𝒢 n ≤ mΩ) (hanti : Antitone 𝒢) (g : Ω → ℝ) (ε : ℝ≥0) (N K : ℕ) :
    ε * P {ω | ∃ n, N ≤ n ∧ n ≤ N + K ∧ (ε : ℝ) ≤ |(P[g | 𝒢 n]) ω|} ≤ ENNReal.ofReal (∫ ω, |(P[g | 𝒢 N]) ω| ∂P) := by
  set F := rev hle hanti (N + K)
  have hm : Martingale (fun k => P[g | F k]) F P := martingale_condExp g F P
  have hs : Submartingale ((fun k => P[g | F k]) ⊔ -(fun k => P[g | F k])) F P := hm.submartingale.sup hm.neg.submartingale
  have he : ∀ k ω, ((fun k => P[g | F k]) ⊔ -(fun k => P[g | F k])) k ω = |(P[g | 𝒢 (N + K - k)]) ω| := fun k ω => rfl
  have h := maximal_ineq hs (fun k ω => by rw [he]; exact abs_nonneg _) (ε := ε) K
  refine le_trans ?_ (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine mul_le_mul_right (measure_mono ?_) _
    rintro ω ⟨n, h1, h2, h3⟩
    show (ε : ℝ) ≤ (Finset.range (K + 1)).sup' _ _
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.2 (show N + K - n < K + 1 by omega)))
    rw [he, show N + K - (N + K - n) = n by omega]
    exact h3
  · simp only [he, Nat.add_sub_cancel]
    exact setIntegral_le_integral integrable_condExp.abs (Eventually.of_forall fun ω => abs_nonneg _)

/-- The same for the whole tail. -/
theorem max_tail (hle : ∀ n, 𝒢 n ≤ mΩ) (hanti : Antitone 𝒢) (g : Ω → ℝ) (ε : ℝ≥0) (N : ℕ) :
    ε * P {ω | ∃ n, N ≤ n ∧ (ε : ℝ) ≤ |(P[g | 𝒢 n]) ω|} ≤ ENNReal.ofReal (∫ ω, |(P[g | 𝒢 N]) ω| ∂P) := by
  have e : {ω | ∃ n, N ≤ n ∧ (ε : ℝ) ≤ |(P[g | 𝒢 n]) ω|} =
      ⋃ K, {ω | ∃ n, N ≤ n ∧ n ≤ N + K ∧ (ε : ℝ) ≤ |(P[g | 𝒢 n]) ω|} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨n, h1, h2⟩ => ⟨n, n, h1, by omega, h2⟩, fun ⟨_, n, h1, _, h2⟩ => ⟨n, h1, h2⟩⟩
  have hmono : Monotone fun K => {ω | ∃ n, N ≤ n ∧ n ≤ N + K ∧ (ε : ℝ) ≤ |(P[g | 𝒢 n]) ω|} := fun a b hab ω => by
    rintro ⟨n, h1, h2, h3⟩
    exact ⟨n, h1, h2.trans (by omega), h3⟩
  rw [e, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun K => max_rev hle hanti g ε N K

/-- **Almost sure convergence along a decreasing sequence.** -/
theorem tendsto_down (hle : ∀ n, 𝒢 n ≤ mΩ) (hanti : Antitone 𝒢) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (P[f | 𝒢 n]) ω) atTop (𝓝 ((P[f | ⨅ n, 𝒢 n]) ω)) := by
  have hT : ∀ n, (⨅ n, 𝒢 n) ≤ 𝒢 n := fun n => iInf_le _ n
  have hfi : Integrable f P := hf.integrable one_le_two
  set f₀ := P[f | (⨅ n, 𝒢 n)] with hf₀
  set g := f - f₀ with hg
  have hgn : ∀ n, P[g | 𝒢 n] =ᵐ[P] fun ω => (P[f | 𝒢 n]) ω - f₀ ω := fun n => by
    refine (condExp_sub hfi integrable_condExp (𝒢 n)).trans ?_
    rw [condExp_of_stronglyMeasurable (hle n) (stronglyMeasurable_condExp.mono (hT n)) integrable_condExp]
    exact Eventually.of_forall fun ω => rfl
  -- convergence in `L¹`
  have hL : Tendsto (fun n => ∫ ω, |(P[g | 𝒢 n]) ω| ∂P) atTop (𝓝 0) := by
    obtain ⟨y, hy, hyc⟩ := InteractingSLE.Martingale.tendsto_condExpL2_iInf hle hanti hf
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hy
    have h2 : ∀ n, ENNReal.ofReal (∫ ω, |(P[g | 𝒢 n]) ω| ∂P) ≤
        eLpNorm (((condExpL2 ℝ ℝ (hle n) (hf.toLp f) : Lp ℝ 2 P) : Ω → ℝ) - (y : Ω → ℝ)) 2 P := fun n => by
      have e : (((condExpL2 ℝ ℝ (hle n) (hf.toLp f) : Lp ℝ 2 P) : Ω → ℝ) - (y : Ω → ℝ)) =ᵐ[P] P[g | 𝒢 n] := by
        filter_upwards [hgn n, hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) (hle n), hyc] with ω a b c
        rw [a, Pi.sub_apply, b, c]
      have h3 : ENNReal.ofReal (∫ ω, |(P[g | 𝒢 n]) ω| ∂P) = eLpNorm (P[g | 𝒢 n]) 1 P := by
        rw [eLpNorm_one_eq_lintegral_enorm]
        exact ofReal_integral_norm_eq_lintegral_enorm (integrable_condExp (m := 𝒢 n) (f := g) (μ := P))
      rw [eLpNorm_congr_ae e, h3]
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two (integrable_condExp (m := 𝒢 n) (f := g) (μ := P)).aestronglyMeasurable
    have h3 : Tendsto (fun n => ENNReal.ofReal (∫ ω, |(P[g | 𝒢 n]) ω| ∂P)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) h2
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    refine h4.congr fun n => ?_
    exact ENNReal.toReal_ofReal (integral_nonneg fun ω => abs_nonneg _)
  -- small tails
  have key : ∀ j : ℕ, ∀ᵐ ω ∂P, ∃ N, ∀ n, N ≤ n → |(P[g | 𝒢 n]) ω| < 1 / ((j : ℝ) + 1) := by
    intro j
    set ε : ℝ≥0 := 1 / ((j : ℝ≥0) + 1) with hε
    have hε0 : (ε : ℝ≥0∞) ≠ 0 := by
      have : 0 < ε := by positivity
      exact_mod_cast this.ne'
    have hεr : (ε : ℝ) = 1 / ((j : ℝ) + 1) := by rw [hε]; push_cast; rfl
    set B := {ω | ∀ N, ∃ n, N ≤ n ∧ (ε : ℝ) ≤ |(P[g | 𝒢 n]) ω|} with hB
    have h1 : ∀ N, ε * P B ≤ ENNReal.ofReal (∫ ω, |(P[g | 𝒢 N]) ω| ∂P) := fun N =>
      le_trans (by gcongr; exact fun ω hω => hω N) (max_tail hle hanti g ε N)
    have h2 : ε * P B ≤ 0 := by
      have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp hL
      rw [ENNReal.ofReal_zero] at h3
      exact ge_of_tendsto' h3 h1
    have h4 : P B = 0 := by
      rcases mul_eq_zero.1 (le_antisymm h2 bot_le) with h | h
      · exact absurd h hε0
      · exact h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with ω hω
    by_contra hcon
    push Not at hcon
    exact hω fun N => by
      obtain ⟨n, h1, h2⟩ := hcon N
      exact ⟨n, h1, by rw [hεr]; exact h2⟩
  filter_upwards [ae_all_iff.2 key, ae_all_iff.2 hgn] with ω h1 h2
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := h1 j
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, ← h2 n]
  exact (hN n hn).trans hj

end IGBlueprint.Lib.N79_1CmnHar

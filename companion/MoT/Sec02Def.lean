import MoT.LevRegenDef

/-! # Definitions and lemmas for `Sec02` -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Càdlàg paths, with the σ-algebra of the evaluations. -/
abbrev CadPath (E : Type*) [TopologicalSpace E] := {e : ℝ≥0 → E // IsCadlag e}

/-- A function as a càdlàg path; `0` if it is not càdlàg. -/
noncomputable def toD (f : ℝ≥0 → E) : CadPath E := if h : IsCadlag f then ⟨f, h⟩ else ⟨fun _ => 0, continuous_const.isCadlag⟩

/-- The mark of the gap with label `v`: the increment path with the value at the closing time, and the lifetime. -/
noncomputable def gapMarkC (ℓ : ℝ≥0 → ℝ≥0) (x : ℝ≥0 → E) (v : ℝ≥0) : CadPath E × ℝ≥0 :=
  (toD (piece x (invL ℓ v) (invR ℓ v)), invR ℓ v - invL ℓ v)

/-- The evaluation of a càdlàg path is jointly measurable: limit from the right along dyadic times. -/
theorem measurable_cadEval [BorelSpace E] : Measurable fun q : CadPath E × ℝ≥0 => q.1.1 q.2 := by
  set d : ℕ → ℝ≥0 → ℝ≥0 := fun n s => (⌈s * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n with hd
  have hm : ∀ n, Measurable fun q : CadPath E × ℝ≥0 => q.1.1 (d n q.2) := by
    intro n
    have h1 : Measurable fun p : CadPath E × ℕ => p.1.1 ((p.2 : ℝ≥0) / 2 ^ n) :=
      measurable_from_prod_countable_left fun k =>
        (measurable_pi_apply ((k : ℝ≥0) / 2 ^ n)).comp measurable_subtype_coe
    exact h1.comp (measurable_fst.prodMk ((measurable_snd.mul_const _).nat_ceil))
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun q => ?_)
  have hge : ∀ n, q.2 ≤ d n q.2 := fun n => by
    rw [hd]; exact (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)
  have hle : ∀ n, d n q.2 ≤ q.2 + (1 / 2) ^ n := fun n => by
    rw [hd]; dsimp only
    rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow]
    norm_num
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hlim : Tendsto (fun n => d n q.2) atTop (𝓝[≥] q.2) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hge⟩
    have h0 : Tendsto (fun n : ℕ => q.2 + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 q.2) := by
      simpa using tendsto_const_nhds.add
        (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hge hle
  exact ((continuousWithinAt_Ioi_iff_Ici.1 (q.1.2.isRightContinuous q.2)).tendsto).comp hlim

end MoT.Lev

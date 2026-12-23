import IGBlueprint.Lib.ExtMillerWuOneA

/-!
# Miller–Wu, interior dimension: hitting a region after a stopping time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
open IGBlueprint.Lib.ExtBeffara
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {b : E → E} {u e : E} {U : ℝ≥0 → Ω → E}
  {σ : Ω → ℝ≥0} {f : E → ℝ} {c : ℝ} {N : ℝ≥0}

/-- The increase of `f` along `U` after `σ`, with the frozen state. -/
def aft (U : ℝ≥0 → Ω → E) (σ : Ω → ℝ≥0) (f : E → ℝ) (t : ℝ≥0) (ω : Ω) : E × ℝ :=
  (U (min t (σ ω)) ω, f (U t ω) - f (U (min t (σ ω)) ω))

/-- The first time after `σ` at which `f` is nonnegative and has increased by `c`. -/
def rhoA (U : ℝ≥0 → Ω → E) (σ : Ω → ℝ≥0) (f : E → ℝ) (c : ℝ) (N : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  hittingBtwn (aft U σ f) {p : E × ℝ | c ≤ p.2 ∧ 0 ≤ p.2 + f p.1} 0 N ω

theorem Dyn.cont_aft (h : Dyn P 𝓕 B b u e U) (hf : Continuous f) (ω : Ω) :
    Continuous (aft U σ f · ω) := by
  have h1 := h.cont ω
  have h2 : Continuous fun t : ℝ≥0 => U (min t (σ ω)) ω := h1.comp (continuous_id.min continuous_const)
  exact h2.prodMk ((hf.comp h1).sub (hf.comp h2))

theorem Dyn.rhoA_st (h : Dyn P 𝓕 B b u e U)
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hf : Continuous f) :
    IsStoppingTime 𝓕 fun ω => (rhoA U σ f c N ω : WithTop ℝ≥0) := by
  refine ItoLite.isStoppingTime_hittingBtwn_of_isClosed (fun t => ?_) (h.cont_aft hf)
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_const (continuous_snd.add (hf.comp continuous_fst)))) N
  have h1 : Measurable[𝓕 t] fun ω => U (min t (σ ω)) ω := by
    have h2 := (h.prog.stronglyAdapted_stoppedProcess hσ t).measurable
    have e : stoppedProcess U (fun ω => (σ ω : WithTop ℝ≥0)) t = fun ω => U (min t (σ ω)) ω := by
      funext ω
      simp only [stoppedProcess, ← WithTop.coe_min]
      rfl
    rwa [e] at h2
  exact h1.prodMk ((hf.measurable.comp (h.meas t)).sub (hf.measurable.comp h1))

theorem Dyn.rhoA_spec (h : Dyn P 𝓕 B b u e U) (hf : Continuous f) (hσN : ∀ ω, σ ω ≤ N) (hc : 0 < c)
    (ω : Ω) : σ ω ≤ rhoA U σ f c N ω ∧ rhoA U σ f c N ω ≤ N ∧
      (∀ t, σ ω ≤ t → t ≤ rhoA U σ f c N ω → f (U t ω) ≤ max 0 (c + f (U (σ ω) ω))) ∧
      (0 ≤ f (U (rhoA U σ f c N ω) ω) ∨ rhoA U σ f c N ω = N) := by
  have hcl : IsClosed {p : E × ℝ | c ≤ p.2 ∧ 0 ≤ p.2 + f p.1} :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_const (continuous_snd.add (hf.comp continuous_fst)))
  obtain ⟨h1, h2, h3⟩ := hit_spec hcl (h.cont_aft (σ := σ) hf ω) N
  have hle : σ ω ≤ rhoA U σ f c N ω := by
    by_contra hlt
    push Not at hlt
    rcases h3 with h3 | h3
    · have h4 : c ≤ f (U (rhoA U σ f c N ω) ω) - f (U (min (rhoA U σ f c N ω) (σ ω)) ω) := h3.1
      rw [min_eq_left hlt.le, sub_self] at h4
      linarith
    · exact absurd (hσN ω) (not_le.2 (h3 ▸ hlt))
  have h4 : ∀ t, σ ω ≤ t → t < rhoA U σ f c N ω → f (U t ω) ≤ max 0 (c + f (U (σ ω) ω)) := by
    intro t ht ht2
    have h5 := h2 t ht2
    simp only [mem_ofPred_eq, aft, min_eq_right ht, sub_add_cancel, not_and_or, not_le] at h5
    rcases h5 with h5 | h5
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left h5.le
  refine ⟨hle, h1, fun t ht ht2 => ?_, ?_⟩
  · rcases ht2.lt_or_eq with h5 | h5
    · exact h4 t ht h5
    rcases ht.lt_or_eq with h6 | h6
    · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, h6⟩
      refine le_of_tendsto (x := 𝓝[<] t) ((hf.comp (h.cont ω)).continuousWithinAt) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h6)] with q hq hq2
      exact h4 q (le_of_lt hq2) (hq.trans_eq h5)
    · rw [← h6]; exact le_max_of_le_right (by linarith)
  · rcases h3 with h3 | h3
    · left
      have h5 : 0 ≤ f (U (rhoA U σ f c N ω) ω) - f (U (min (rhoA U σ f c N ω) (σ ω)) ω) +
        f (U (min (rhoA U σ f c N ω) (σ ω)) ω) := h3.2
      linarith
    · exact Or.inr h3

end IGBlueprint.Lib.ExtMillerWu

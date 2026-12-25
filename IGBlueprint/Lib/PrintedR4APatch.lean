import IGBlueprint.Lib.PrintedR4AOpt
import InteractingSLE.Foundations.Measure.StoppedPathExtension
import InteractingSLE.Spec.Coupling.AnnounceLifetime

/-!
# The law obtained by weighting with a density up to a sequence of stopping times

A nonnegative process with value one at time zero which has the optional sampling property up to
each of a nondecreasing sequence of stopping times defines consistent laws of the stopped path.
Hence there is one probability measure on path space with the stopped laws
`M (σ n) · P`, although the limit of the `σ n` need not be reached under `P`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology InteractingSLE InteractingSLE.StoppedPath
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {M : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → ℝ≥0}
  {E : Type*} [Zero E] [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {X : ℝ≥0 → Ω → E}

/-- The law which weights with the density at a time. -/
def doleans (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (b : Ω → ℝ≥0) : Measure Ω :=
  P.withDensity fun o => ENNReal.ofReal (M (b o) o)

theorem doleans_absolutelyContinuous (b : Ω → ℝ≥0) : doleans P M b ≪ P :=
  withDensity_absolutelyContinuous _ _

theorem doleans_apply {b : Ω → ℝ≥0} (hi : Integrable (fun o => M (b o) o) P)
    (hnn : ∀ t o, 0 ≤ M t o) {S : Set Ω} (hS : MeasurableSet S) :
    doleans P M b S = ENNReal.ofReal (∫ o in S, M (b o) o ∂P) := by
  rw [doleans, withDensity_apply _ hS,
    ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall fun o => hnn _ _)]

theorem integral_eq_one_of_opt [IsProbabilityMeasure P] {a b : Ω → ℝ≥0} (h : Opt P 𝓖 M a)
    (hb : IsST 𝓖 b) (hba : ∀ o, b o ≤ a o) (h0 : ∀ᵐ o ∂P, M 0 o = 1) :
    ∫ o, M (b o) o ∂P = 1 := by
  have e := h.eq b (fun _ => 0) (isStoppingTime_const _ 0) hb (fun _ => zero_le) hba univ
    MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at e
  rw [e, integral_congr_ae h0]
  simp

theorem isProbabilityMeasure_doleans [IsProbabilityMeasure P] {a b : Ω → ℝ≥0} (h : Opt P 𝓖 M a)
    (hb : IsST 𝓖 b) (hba : ∀ o, b o ≤ a o) (h0 : ∀ᵐ o ∂P, M 0 o = 1)
    (hnn : ∀ t o, 0 ≤ M t o) : IsProbabilityMeasure (doleans P M b) := by
  constructor
  rw [doleans_apply (h.int b hb hba) hnn MeasurableSet.univ, setIntegral_univ,
    integral_eq_one_of_opt h hb hba h0, ENNReal.ofReal_one]

/-- The stopped path is known at the stopping time. -/
theorem measurable_observe_stopped (hσ : ∀ n, IsST 𝓖 (σ n)) (hmono : ∀ o, Monotone fun n => σ n o)
    (had : ∀ n (t : ℝ≥0) (A : Set E), MeasurableSet A →
      MeasurableSet[𝓖 t] {o | t < σ n o ∧ X t o ∈ A})
    (hX : ∀ t, Measurable (X t)) (n : ℕ) :
    Measurable[(hσ n).measurableSpace] (observe X (fun k o => (σ k o : ℝ≥0∞)) n) := by
  have hle : (hσ n).measurableSpace ≤ mΩ := (hσ n).measurableSpace_le
  have hmin : ∀ k, Measurable[(hσ n).measurableSpace]
      fun o => (Min.min (σ k o) (σ n o) : ℝ≥0) := by
    intro k
    have h := IsST.min (hσ k) (hσ n)
    have h1 : Measurable[h.measurableSpace]
        fun o => ((Min.min (σ k o) (σ n o) : ℝ≥0) : WithTop ℝ≥0) := h.measurable
    have h2 := h1.mono (h.measurableSpace_mono (hσ n) fun o =>
      WithTop.coe_le_coe.2 (min_le_right (σ k o) (σ n o))) le_rfl
    have h3 := (WithTop.measurable_untopD (0 : ℝ≥0)).comp h2
    exact h3
  have hlt : ∀ (t : ℝ≥0) (A : Set E), MeasurableSet A →
      MeasurableSet[(hσ n).measurableSpace] {o | t < σ n o ∧ X t o ∈ A} := by
    intro t A hA
    refine ⟨(le_iSup (fun i => 𝓖 i) t) _ (had n t A hA), fun i => ?_⟩
    by_cases hti : t < i
    · refine MeasurableSet.inter (𝓖.mono hti.le _ (had n t A hA)) ?_
      exact hσ n i
    · have e : {o | t < σ n o ∧ X t o ∈ A} ∩ {o | ((σ n o : ℝ≥0) : WithTop ℝ≥0) ≤ i} = ∅ := by
        refine eq_empty_of_forall_notMem fun o ho => hti ?_
        have h2 : σ n o ≤ i := by exact_mod_cast ho.2
        exact lt_of_lt_of_le ho.1.1 h2
      rw [e]
      exact @MeasurableSet.empty Ω (𝓖 i)
  have hlt' : ∀ t : ℝ≥0, MeasurableSet[(hσ n).measurableSpace] {o | t < σ n o} := by
    intro t
    have h := hlt t univ MeasurableSet.univ
    simpa using h
  letI : MeasurableSpace Ω := (hσ n).measurableSpace
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) (measurable_pi_iff.2 fun k => ?_)
  · intro A hA
    have e : (fun o => killAt (σ n o : ℝ≥0∞) (fun s => X s o) t) ⁻¹' A
        = {o | t < σ n o ∧ X t o ∈ A} ∪ ({o | t < σ n o}ᶜ ∩ {_o | (0 : E) ∈ A}) := by
      ext o
      by_cases h : t < σ n o
      · have h' : (t : ℝ≥0∞) < σ n o := by exact_mod_cast h
        simp [killAt, h]
      · have h' : ¬(t : ℝ≥0∞) < σ n o := by exact_mod_cast h
        simp [killAt, h]
    show MeasurableSet ((fun o => killAt (σ n o : ℝ≥0∞) (fun s => X s o) t) ⁻¹' A)
    rw [e]
    exact (hlt t A hA).union ((hlt' t).compl.inter (MeasurableSet.const _))
  · exact (@measurable_coe_nnreal_ennreal).comp (hmin k)

/-- **The weighted laws of the stopped paths are consistent**, so that there is one law on path
space with all of them. -/
theorem exists_doleans_law [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t))
    (h0 : ∀ᵐ o ∂P, M 0 o = 1) (hnn : ∀ t o, 0 ≤ M t o) (hσ : ∀ n, IsST 𝓖 (σ n))
    (hmono : ∀ o, Monotone fun n => σ n o) (hO : ∀ n, Opt P 𝓖 M (σ n))
    (had : ∀ n (t : ℝ≥0) (A : Set E), MeasurableSet A →
      MeasurableSet[𝓖 t] {o | t < σ n o ∧ X t o ∈ A})
    (hcont : ∀ n, ∀ᵐ o ∂P, ContinuousOn (fun t => X t o) {t | t < σ n o}) :
    ∃ Q : Measure (SkelObs E), IsProbabilityMeasure Q ∧
      (∀ n, Q.map (observe canonX canonT n)
        = (doleans P M (σ n)).map (observe X (fun k o => (σ k o : ℝ≥0∞)) n)) ∧
      ∀ᵐ z ∂Q, Monotone z.2 ∧
        ContinuousOn (fun t => canonX t z) {t | (t : ℝ≥0∞) < life z.2} := by
  have hp : ∀ n, IsProbabilityMeasure (doleans P M (σ n)) := fun n =>
    isProbabilityMeasure_doleans (hO n) (hσ n) (fun _ => le_rfl) h0 hnn
  have hτ : ∀ n, Measurable fun o => (σ n o : ℝ≥0∞) := by
    intro n
    have h1 : Measurable fun o => ((σ n o : ℝ≥0) : WithTop ℝ≥0) :=
      (hσ n).measurable.mono (hσ n).measurableSpace_le le_rfl
    exact (@measurable_coe_nnreal_ennreal).comp ((WithTop.measurable_untopD (0 : ℝ≥0)).comp h1)
  refine exists_patched_law (fun n => doleans P M (σ n)) X hX (fun n o => (σ n o : ℝ≥0∞)) hτ
    (fun o i j hij => ENNReal.coe_le_coe.2 (hmono o hij)) (fun n => ?_) (fun n => ?_)
  · refine (doleans_absolutelyContinuous (σ n)).ae_le ((hcont n).mono fun o h => ?_)
    refine h.mono fun t ht => ?_
    exact ENNReal.coe_lt_coe.1 ht
  · have hm := measurable_observe (E := E) (X := X) (τ := fun k o => (σ k o : ℝ≥0∞)) hX hτ n
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hm hA, Measure.map_apply hm hA,
      doleans_apply ((hO (n + 1)).int _ (hσ (n + 1)) fun _ => le_rfl) hnn (hm hA),
      doleans_apply ((hO n).int _ (hσ n) fun _ => le_rfl) hnn (hm hA)]
    congr 1
    exact (hO (n + 1)).eq (σ (n + 1)) (σ n) (hσ n) (hσ (n + 1)) (fun o => hmono o n.le_succ)
      (fun _ => le_rfl) _ (measurable_observe_stopped hσ hmono had hX n hA)

end IGBlueprint.PrintedIV.R4A

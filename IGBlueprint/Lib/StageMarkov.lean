import IGBlueprint.Lib.N2_1
import InteractingSLE.Spec.Sec2.RestartLaw

/-!
# The Markov property of an integrated evolution at a fixed time

Probabilistic part of (P1) (`stage_markov`, report 0351), at the level of the killed history.

* `histLaw a ρL ρR s` is the law of the killed history of an integrated evolution started from the
  ordered separated positions `s` (relative to the tip). It is characterised by its cylinder values,
  Leo's canonical `Sec2.Restart.restartLaw` (`histSpec_histLaw`, `histLaw_eq_map`), and it is a
  measurable kernel in `s` (`measurable_histLaw`, by a π-λ argument from the cylinders).
* `hist_markov`: for a fixed time `t > 0` and an event `A ∈ 𝓕_t` inside `{t < ζ}`, the killed history of
  the evolution restarted at `t` (recentred at the tip) has conditional law `histLaw` at the positions
  `V_t - W_t`. This is Leo's `Sec2.Restart.measure_restart_killedState` for cylinder events, extended to
  all measurable events of the history space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StageMarkov

open InteractingSLE.LawUnique

variable {nL nR : ℕ}

/-- Positions of the left and right marks, relative to the tip. -/
abbrev St (nL nR : ℕ) := (Fin nL → ℝ) × (Fin nR → ℝ)

/-- Forget the Brownian coordinate of a state. -/
abbrev dropB : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) × ℝ → DrivingValue nL nR :=
  fun p => (p.1, p.2.1, p.2.2.1)

theorem measurable_dropB : Measurable (dropB (nL := nL) (nR := nR)) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)

/-- Ordered and separated positions. -/
def GoodStart : Set (St nL nR) :=
  {s | InteractingSLE.IsOrderedForceWord s.1 s.2 ∧ InteractingSLE.Sec2.Assembly.SepStart s}

theorem measurableSet_goodStart : MeasurableSet (GoodStart (nL := nL) (nR := nR)) := by
  have hc : ∀ (p : Prop) (f g : St nL nR → ℝ), Continuous f → Continuous g →
      IsClosed {s | p → f s ≤ g s} := by
    intro p f g hf hg
    by_cases hp : p
    · simpa only [hp, true_implies] using isClosed_le hf hg
    · simpa only [hp, false_implies, setOf_true] using isClosed_univ
  have cL : ∀ i : Fin nL, Continuous fun s : St nL nR => s.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have cR : ∀ j : Fin nR, Continuous fun s : St nL nR => s.2 j :=
    fun j => (continuous_apply j).comp continuous_snd
  have h1 : IsClosed {s : St nL nR | InteractingSLE.IsOrderedForceWord s.1 s.2} := by
    have e : {s : St nL nR | InteractingSLE.IsOrderedForceWord s.1 s.2} =
        (⋂ i, ⋂ j, {s : St nL nR | i ≤ j → s.1 j ≤ s.1 i}) ∩
          ((⋂ i, {s : St nL nR | s.1 i ≤ 0}) ∩
          ((⋂ i, ⋂ j, {s : St nL nR | i ≤ j → s.2 i ≤ s.2 j}) ∩
            ⋂ j, {s : St nL nR | 0 ≤ s.2 j})) := by
      ext s
      simp only [InteractingSLE.IsOrderedForceWord, Antitone, Monotone, mem_setOf_eq,
        mem_inter_iff, mem_iInter]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => hc _ _ _ (cL j) (cL i)).inter
      ((isClosed_iInter fun i => isClosed_le (cL i) continuous_const).inter
        ((isClosed_iInter fun i => isClosed_iInter fun j => hc _ _ _ (cR i) (cR j)).inter
          (isClosed_iInter fun j => isClosed_le continuous_const (cR j))))
  have h2 : IsOpen {s : St nL nR | InteractingSLE.Sec2.Assembly.SepStart s} := by
    have e : {s : St nL nR | InteractingSLE.Sec2.Assembly.SepStart s} =
        ⋂ i, ⋂ j, {s : St nL nR | s.1 i < s.2 j} := by
      ext s
      simp only [InteractingSLE.Sec2.Assembly.SepStart, mem_setOf_eq, mem_iInter]
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt (cL i) (cR j)
  exact h1.measurableSet.inter h2.measurableSet

/-! ### The killed-history kernel -/

/-- A killed-history law from the start `s`: a probability measure, unchanged by normalization,
whose cylinder values are the canonical `restartLaw`. -/
def HistSpec (a : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (s : St nL nR)
    (μ : Measure (HistorySpace nL nR)) : Prop :=
  IsProbabilityMeasure μ ∧ μ.map historyNormalize = μ ∧
    ∀ (n : ℕ) (ts : Fin n → ℕ × ℕ) (A : Fin n → Set (DrivingValue nL nR)),
      (∀ j, MeasurableSet (A j)) →
      μ {x | ∀ j, (dyadicTime (ts j) : ℝ≥0∞) < x.1 ∧ x.2 (ts j) ∈ A j} =
        InteractingSLE.Sec2.Restart.restartLaw a ρL ρR (fun j => dyadicTime (ts j))
          (fun j => dropB ⁻¹' A j) s

/-- **The killed-history kernel**: the law of the killed history of an integrated evolution
from ordered separated positions `s` (and `0` elsewhere). -/
def histLaw (a : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (s : St nL nR) :
    Measure (HistorySpace nL nR) :=
  if 0 < a ∧ s ∈ GoodStart then Classical.epsilon (HistSpec a ρL ρR s) else 0

variable {a : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}

theorem exists_histSpec (ha : 0 < a) {s : St nL nR} (hs : s ∈ GoodStart) :
    ∃ μ, HistSpec a ρL ρR s μ := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, W, VL, VR, B, ζ, hE⟩ :=
    InteractingSLE.exists_isIntegratedSLEEvolution ha s.1 s.2 ρL ρR hs.1
  haveI := hP
  have hX := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE
  have hm := measurable_killedHistory hX
  refine ⟨P.map (killedHistory W VL VR ζ), inferInstance, ?_, ?_⟩
  · rw [Measure.map_map (measurable_historyNormalize nL nR) hm]
    congr 1
    funext ω
    exact historyNormalize_killedHistory W VL VR ζ ω
  · intro n ts A hA
    rw [Measure.map_apply hm (measurableSet_of_mem_historyCylinders ⟨n, ts, A, hA, rfl⟩),
      killedHistory_preimage_cylinder W VL VR B ζ ts A]
    exact InteractingSLE.Sec2.Restart.measure_killedState_eq_restartLaw ha hs.2 hE _
      (fun j => measurable_dropB (hA j))

theorem histSpec_histLaw (ha : 0 < a) {s : St nL nR} (hs : s ∈ GoodStart) :
    HistSpec a ρL ρR s (histLaw a ρL ρR s) := by
  rw [histLaw, if_pos ⟨ha, hs⟩]
  exact Classical.epsilon_spec (exists_histSpec ha hs)

theorem histLaw_of_not {s : St nL nR} (hs : s ∉ GoodStart) : histLaw a ρL ρR s = 0 := by
  rw [histLaw, if_neg fun h => hs h.2]

theorem histLaw_univ_le (s : St nL nR) : histLaw a ρL ρR s univ ≤ 1 := by
  by_cases h : 0 < a ∧ s ∈ GoodStart
  · haveI := (histSpec_histLaw (ρL := ρL) (ρR := ρR) h.1 h.2).1
    rw [measure_univ]
  · rw [histLaw, if_neg h, Measure.coe_zero, Pi.zero_apply]
    exact zero_le_one

instance isFiniteMeasure_histLaw (s : St nL nR) : IsFiniteMeasure (histLaw a ρL ρR s) :=
  ⟨lt_of_le_of_lt (histLaw_univ_le s) ENNReal.one_lt_top⟩

theorem map_histLaw (ha : 0 < a) (s : St nL nR) :
    (histLaw a ρL ρR s).map historyNormalize = histLaw a ρL ρR s := by
  by_cases hs : s ∈ GoodStart
  · exact (histSpec_histLaw ha hs).2.1
  · rw [histLaw_of_not hs, Measure.map_zero]

/-- The kernel is the history law of every integrated evolution from the start. -/
theorem histLaw_eq_map (ha : 0 < a) {s : St nL nR} (hs : s ∈ GoodStart) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution a s.1 s.2 ρL ρR P 𝓕 W VL VR B ζ) :
    P.map (killedHistory W VL VR ζ) = histLaw a ρL ρR s := by
  have hX := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE
  have hm := measurable_killedHistory hX
  have hH := histSpec_histLaw (ρL := ρL) (ρR := ρR) ha hs
  haveI := hH.1
  refine measure_eq_of_historyCylinders ?_ hH.2.1 ?_ (by rw [measure_univ, measure_univ])
  · rw [Measure.map_map (measurable_historyNormalize nL nR) hm]
    congr 1
    funext ω
    exact historyNormalize_killedHistory W VL VR ζ ω
  · rintro _ ⟨n, ts, A, hA, rfl⟩
    rw [Measure.map_apply hm (measurableSet_of_mem_historyCylinders ⟨n, ts, A, hA, rfl⟩),
      killedHistory_preimage_cylinder W VL VR B ζ ts A, hH.2.2 n ts A hA]
    exact InteractingSLE.Sec2.Restart.measure_killedState_eq_restartLaw ha hs.2 hE _
      (fun j => measurable_dropB (hA j))

theorem measurable_histLaw_univ (ha : 0 < a) :
    Measurable fun s : St nL nR => histLaw a ρL ρR s univ := by
  have e : (fun s : St nL nR => histLaw a ρL ρR s univ) =
      fun s => if s ∈ GoodStart then 1 else 0 := by
    funext s
    by_cases hs : s ∈ GoodStart
    · rw [if_pos hs]
      haveI := (histSpec_histLaw (ρL := ρL) (ρR := ρR) ha hs).1
      exact measure_univ
    · rw [if_neg hs, histLaw_of_not hs, Measure.coe_zero, Pi.zero_apply]
  rw [e]
  exact Measurable.ite measurableSet_goodStart measurable_const measurable_const

theorem measurable_histLaw_gen (ha : 0 < a) {S : Set (HistorySpace nL nR)}
    (hS : MeasurableSet[MeasurableSpace.generateFrom (historyCylinders nL nR)] S) :
    Measurable fun s => histLaw a ρL ρR s S := by
  have hle := generateFrom_historyCylinders_le nL nR
  induction S, hS using MeasurableSpace.induction_on_inter rfl
    (isPiSystem_historyCylinders nL nR) with
  | empty => simp only [measure_empty]; exact measurable_const
  | basic S hS =>
    obtain ⟨n, ts, A, hA, rfl⟩ := hS
    have e : (fun s => histLaw a ρL ρR s
        {x | ∀ j, (dyadicTime (ts j) : ℝ≥0∞) < x.1 ∧ x.2 (ts j) ∈ A j}) =
        fun s => if s ∈ GoodStart then InteractingSLE.Sec2.Restart.restartLaw a ρL ρR
          (fun j => dyadicTime (ts j)) (fun j => dropB ⁻¹' A j) s else 0 := by
      funext s
      by_cases hs : s ∈ GoodStart
      · rw [if_pos hs]
        exact (histSpec_histLaw ha hs).2.2 n ts A hA
      · rw [if_neg hs, histLaw_of_not hs, Measure.coe_zero, Pi.zero_apply]
    rw [e]
    exact Measurable.ite measurableSet_goodStart
      (InteractingSLE.Sec2.Restart.measurable_restartLaw _ fun j => measurable_dropB (hA j))
      measurable_const
  | compl S hSm ih =>
    have e : (fun s => histLaw a ρL ρR s Sᶜ) =
        fun s => histLaw a ρL ρR s univ - histLaw a ρL ρR s S := by
      funext s
      exact measure_compl (hle _ hSm) (measure_ne_top _ _)
    rw [e]
    exact (measurable_histLaw_univ ha).sub ih
  | iUnion f hdisj hfm ih =>
    have e : (fun s => histLaw a ρL ρR s (⋃ i, f i)) =
        fun s => ∑' i, histLaw a ρL ρR s (f i) := by
      funext s
      exact measure_iUnion hdisj fun i => hle _ (hfm i)
    rw [e]
    exact Measurable.ennreal_tsum ih

theorem measurable_histLaw_apply (ha : 0 < a) {S : Set (HistorySpace nL nR)}
    (hS : MeasurableSet S) : Measurable fun s => histLaw a ρL ρR s S := by
  have e : (fun s => histLaw a ρL ρR s S) =
      fun s => histLaw a ρL ρR s (historyNormalize ⁻¹' S) := by
    funext s
    rw [← Measure.map_apply (μ := histLaw a ρL ρR s) (measurable_historyNormalize nL nR) hS,
      map_histLaw ha s]
  rw [e]
  exact measurable_histLaw_gen ha (measurable_historyNormalize_generateFrom nL nR hS)

/-- **The kernel is measurable.** -/
theorem measurable_histLaw (ha : 0 < a) : Measurable (histLaw (nL := nL) (nR := nR) a ρL ρR) :=
  Measure.measurable_of_measurable_coe _ fun _ hS => measurable_histLaw_apply ha hS

/-! ### The restarted history -/

section Shift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The killed history of the evolution restarted at `t`, recentred at the tip. -/
def shiftHist (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (t : ℝ≥0) : Ω → HistorySpace nL nR :=
  killedHistory (fun s ω => W (t + s) ω - W t ω) (fun i s ω => VL i (t + s) ω - W t ω)
    (fun j s ω => VR j (t + s) ω - W t ω) (fun ω => ζ ω - t)

/-- The positions of the marks at time `t`, relative to the tip. -/
def startAt (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : St nL nR :=
  ((fun i => VL i t ω - W t ω), fun j => VR j t ω - W t ω)

theorem isMeasurableKilledDriving_shift {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hW : InteractingSLE.AdaptedBefore 𝓕 ζ W) (hL : ∀ i, InteractingSLE.AdaptedBefore 𝓕 ζ (VL i))
    (hR : ∀ j, InteractingSLE.AdaptedBefore 𝓕 ζ (VR j)) (t : ℝ≥0) :
    InteractingSLE.IsMeasurableKilledDriving (fun s ω => W (t + s) ω - W t ω)
      (fun i s ω => VL i (t + s) ω - W t ω) (fun j s ω => VR j (t + s) ω - W t ω)
      (fun ω => ζ ω - t) := by
  intro r K hK
  have hζ : Measurable ζ := InteractingSLE.Sec2.Assembly.measurable_lifetime hW
  have kW := fun u => InteractingSLE.Sec2.Assembly.measurable_killedAt hW u
  have kL := fun i u => InteractingSLE.Sec2.Assembly.measurable_killedAt (hL i) u
  have kR := fun j u => InteractingSLE.Sec2.Assembly.measurable_killedAt (hR j) u
  have hgm := ((kW (t + r)).sub (kW t)).prodMk
    ((measurable_pi_iff.2 fun i => (kL i (t + r)).sub (kW t)).prodMk
      (measurable_pi_iff.2 fun j => (kR j (t + r)).sub (kW t)))
  have hm := (measurableSet_lt (measurable_const (a := (((t + r : ℝ≥0)) : ℝ≥0∞))) hζ).inter
    (hgm hK)
  convert hm using 1
  ext ω
  simp only [mem_setOf_eq, mem_inter_iff, mem_preimage]
  have hiff : (r : ℝ≥0∞) < ζ ω - t ↔ ((t + r : ℝ≥0) : ℝ≥0∞) < ζ ω := by
    rw [ENNReal.coe_add]
    exact lt_tsub_iff_left
  rw [hiff]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : (t : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 le_self_add) h1
    refine ⟨h1, ?_⟩
    have h1' : (t : ℝ≥0∞) + r < ζ ω := by rw [← ENNReal.coe_add]; exact h1
    simpa [h1', h0] using h2
  · rintro ⟨h1, h2⟩
    have h0 : (t : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 le_self_add) h1
    refine ⟨h1, ?_⟩
    have h1' : (t : ℝ≥0∞) + r < ζ ω := by rw [← ENNReal.coe_add]; exact h1
    simpa [h1', h0] using h2

/-- **The Markov property at a fixed time, for the killed history.** For an integrated evolution,
a time `t > 0` and an event `A ∈ 𝓕_t` inside `{t < ζ}`, the killed history restarted at `t` has,
given `𝓕_t`, the law `histLaw` at the positions `V_t - W_t`. -/
theorem hist_markov (ha : 0 < a) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {t : ℝ≥0} (ht : 0 < t) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A)
    (hAζ : ∀ ω ∈ A, (t : ℝ≥0∞) < ζ ω) {S : Set (HistorySpace nL nR)} (hS : MeasurableSet S) :
    P (A ∩ shiftHist W VL VR ζ t ⁻¹' S) =
      ∫⁻ ω in A, histLaw a ρL ρR (startAt W VL VR t ω) S ∂P := by
  have hAm : MeasurableSet A := 𝓕.le t _ hA
  have hN := measurable_historyNormalize nL nR
  have hsh : Measurable (shiftHist W VL VR ζ t) :=
    measurable_killedHistory (isMeasurableKilledDriving_shift hE.2.1 hE.2.2.1 hE.2.2.2.1 t)
  -- the start is measurable on `A`, through the killed values
  have hst : AEMeasurable (startAt W VL VR t) (P.restrict A) := by
    refine ⟨fun ω => ((fun i => (if (t : ℝ≥0∞) < ζ ω then VL i t ω else 0) -
        (if (t : ℝ≥0∞) < ζ ω then W t ω else 0)),
      fun j => (if (t : ℝ≥0∞) < ζ ω then VR j t ω else 0) -
        (if (t : ℝ≥0∞) < ζ ω then W t ω else 0)), ?_, ?_⟩
    · exact (measurable_pi_iff.2 fun i =>
        (InteractingSLE.Sec2.Assembly.measurable_killedAt (hE.2.2.1 i) t).sub
          (InteractingSLE.Sec2.Assembly.measurable_killedAt hE.2.1 t)).prodMk
        (measurable_pi_iff.2 fun j =>
          (InteractingSLE.Sec2.Assembly.measurable_killedAt (hE.2.2.2.1 j) t).sub
            (InteractingSLE.Sec2.Assembly.measurable_killedAt hE.2.1 t))
    · refine (ae_restrict_iff' hAm).2 (Eventually.of_forall fun ω hω => ?_)
      simp only [startAt, if_pos (hAζ ω hω)]
  have hκ : AEMeasurable (fun ω => histLaw a ρL ρR (startAt W VL VR t ω)) (P.restrict A) :=
    (measurable_histLaw ha).comp_aemeasurable hst
  -- the start is ordered and separated
  have hgood : ∀ᵐ ω ∂P, ω ∈ A → startAt W VL VR t ω ∈ GoodStart := by
    filter_upwards [hE.2.2.2.2] with ω hp hω
    have htζ := hAζ ω hω
    refine ⟨⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_⟩, ?_⟩
    · have h := hp.2.2.2.2.2.2.1 t htζ hij
      simp only [startAt]
      simp only at h
      linarith
    · have h := hp.2.2.2.2.2.2.2.1 t htζ i
      simp only [startAt]
      linarith
    · have h := hp.2.2.2.2.2.2.2.2.2.1 t htζ hij
      simp only [startAt]
      simp only at h
      linarith
    · have h := hp.2.2.2.2.2.2.2.2.1 t htζ j
      simp only [startAt]
      linarith
    · exact InteractingSLE.Sec2.Restart.sepStart_restart hp ht htζ
  set μ₁ := (P.restrict A).map (shiftHist W VL VR ζ t) with hμ₁
  set μ₂ := (P.restrict A).bind fun ω => histLaw a ρL ρR (startAt W VL VR t ω) with hμ₂
  haveI : IsFiniteMeasure μ₁ := by rw [hμ₁]; infer_instance
  have h₂ : ∀ T, MeasurableSet T →
      μ₂ T = ∫⁻ ω in A, histLaw a ρL ρR (startAt W VL VR t ω) T ∂P :=
    fun T hT => Measure.bind_apply hT hκ
  haveI : IsFiniteMeasure μ₂ := ⟨by
    rw [h₂ univ MeasurableSet.univ]
    calc ∫⁻ ω in A, histLaw a ρL ρR (startAt W VL VR t ω) univ ∂P ≤ ∫⁻ _ in A, 1 ∂P :=
          lintegral_mono fun ω => histLaw_univ_le _
      _ < ⊤ := by rw [lintegral_one]; exact measure_lt_top _ _⟩
  have hcyl : ∀ T ∈ historyCylinders nL nR, μ₁ T = μ₂ T := by
    rintro _ ⟨n, ts, A', hA', rfl⟩
    have hT := measurableSet_of_mem_historyCylinders ⟨n, ts, A', hA', rfl⟩
    rw [h₂ _ hT, hμ₁, Measure.map_apply hsh hT, Measure.restrict_apply (hsh hT), inter_comm]
    have hL := InteractingSLE.Sec2.Restart.measure_restart_killedState (T := fun _ => t) ha hE
      (isStoppingTime_const 𝓕 t) (A := A)
      (by rw [IsStoppingTime.measurableSpace_const]; exact hA)
      (fun ω hω => ⟨hAζ ω hω, Or.inl ht⟩) (fun j => dyadicTime (ts j))
      (K := fun j => dropB ⁻¹' A' j) (fun j => measurable_dropB (hA' j))
    rw [shiftHist, killedHistory_preimage_cylinder _ _ _ (fun s ω => B (t + s) ω - B t ω) _ ts A']
    refine hL.trans (setLIntegral_congr_fun_ae hAm ?_)
    filter_upwards [hgood] with ω hω hωA
    exact ((histSpec_histLaw ha (hω hωA)).2.2 n ts A' hA').symm
  have heq : μ₁ = μ₂ := by
    refine measure_eq_of_historyCylinders ?_ ?_ hcyl
      (hcyl univ ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by ext x; simp⟩)
    · rw [hμ₁, Measure.map_map hN hsh]
      congr 1
      funext ω
      exact historyNormalize_killedHistory _ _ _ _ ω
    · ext T hT
      rw [Measure.map_apply hN hT, h₂ _ (hN hT), h₂ _ hT]
      refine lintegral_congr fun ω => ?_
      rw [← Measure.map_apply (μ := histLaw a ρL ρR (startAt W VL VR t ω)) hN hT, map_histLaw ha]
  calc P (A ∩ shiftHist W VL VR ζ t ⁻¹' S) = μ₁ S := by
        rw [hμ₁, Measure.map_apply hsh hS, Measure.restrict_apply (hsh hS), inter_comm]
    _ = μ₂ S := by rw [heq]
    _ = _ := h₂ S hS

end Shift

end IGBlueprint.Lib.StageMarkov

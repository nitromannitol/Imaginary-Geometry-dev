import IGBlueprint.Lib.N4_1Rec
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.SemimartStop

/-! # Node 4.1, stop facts: the trace is adapted to the driving filtration

IG.tex 1489-1494. The driving filtration of IG I (`driveInfo`) is the usual augmentation of the
filtration of the killed driver. The trace `η` of a generated stage is read from the killed driver
(`N4_1Rec.history_eq_histRead`). So a continuous version `etaC` of the trace is adapted
(`adapted_etaC`) and progressive. Its values stopped at a stop `τ` are `𝓕_τ`-measurable
(`measurable_stopped_etaC`), and its capped hitting times of closed sets are stops
(`isStoppingTime_hit`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_1Hit

open IGBlueprint IGBlueprint.Lib.N4_1Rec IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The usual augmentation contains every measurable set a.e. equal to a set of the filtration. -/
theorem measurableSet_aug_of_ae {F : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {A E : Set Ω}
    (hA : MeasurableSet A) (hE : MeasurableSet[F t] E) (hAE : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ E) :
    MeasurableSet[InteractingSLE.usualAugmentation F P t] A := by
  set N := toMeasurable P {ω | ¬ (ω ∈ A ↔ ω ∈ E)}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hAE
  have e : A = (E ∩ Nᶜ) ∪ (A ∩ N) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp [hω]
    · have : ω ∈ A ↔ ω ∈ E := by
        by_contra hc
        exact hω (subset_toMeasurable _ _ hc)
      simp [hω, this]
  rw [e]
  refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) ?_
  · exact InteractingSLE.Ito.le_usualAugmentation F P t _ hE
  · exact (InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hNm hN0 t).compl
  · exact InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (hA.inter hNm)
      (measure_mono_null inter_subset_right hN0) t

/-! ### The continuous trace -/

/-- The trace if it is continuous, `0` otherwise. -/
def etaC (X : Ω → Stage) (t : ℝ≥0) (ω : Ω) : ℂ :=
  if Continuous (X ω).η then (X ω).η t else 0

theorem continuous_etaC (X : Ω → Stage) (ω : Ω) : Continuous fun t => etaC X t ω := by
  unfold etaC
  split_ifs with h
  · exact h
  · exact continuous_const

theorem etaC_eq {X : Ω → Stage} {ω : Ω} (h : Continuous (X ω).η) (t : ℝ≥0) :
    etaC X t ω = (X ω).η t := by
  unfold etaC; rw [if_pos h]

theorem measurable_etaC {X : Ω → Stage} (hXm : Measurable X) (t : ℝ≥0) :
    Measurable (etaC X t) := by
  unfold etaC
  exact Measurable.ite (hXm PathMeasurable.measurableSet_cont)
    ((PathMeasurable.measurable_eta_at t).comp hXm) measurable_const

/-- Almost sure regularity of the stages of a coupling. -/
def Regular (X : Ω → Stage) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, ContinuousOn (fun u => (X ω).W u) {s | (s : ℝ≥0∞) < (X ω).life} ∧
    (X ω).W 0 = 0 ∧ (X ω).generated

variable {w : Word} {X : Ω → Stage}

/-- **The continuous trace is adapted to the driving filtration.** -/
theorem adapted_etaC (r : RecordedDrive w X) (hXm : Measurable X) (hreg : Regular X P)
    (t : ℝ≥0) : Measurable[driveInfo P w X r t] (etaC X t) := by
  intro B hB
  set g : Ω → ℂ := fun ω =>
    (histRead t (lifeAt t (X ω).life, killAt t (X ω).life (fun u => (X ω).W u))).1 t
  have hg : Measurable[InteractingSLE.killedDrivingFiltration r t] g := by
    have hread : Measurable[InteractingSLE.killedDrivingFiltration r t]
        fun ω => histRead t (lifeAt t (X ω).life, killAt t (X ω).life (fun u => (X ω).W u)) :=
      (measurable_histRead t).comp ((measurable_lifeAt t).prodMk (measurable_killAt t))
    exact (measurable_pi_apply t).comp (measurable_fst.comp hread)
  refine measurableSet_aug_of_ae (measurable_etaC hXm t hB) (hg hB) ?_
  filter_upwards [hreg] with ω ⟨hc, h0, hgen⟩
  have hh := history_eq_histRead (a := X ω) hc h0 hgen t
  have hη : Continuous (X ω).η := N4_3Start.eta_continuous hgen
  have h1 : g ω = (X ω).η t := by
    show (histRead t (lifeAt t (X ω).life, killAt t (X ω).life (X ω).W)).1 t = _
    rw [← hh]
    simp [hist]
  show etaC X t ω ∈ B ↔ g ω ∈ B
  rw [h1, etaC_eq hη]

theorem isStronglyProgressive_etaC (r : RecordedDrive w X) (hXm : Measurable X)
    (hreg : Regular X P) :
    IsStronglyProgressive (driveInfo P w X r) fun t ω => etaC X t ω :=
  StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t => (adapted_etaC r hXm hreg t).stronglyMeasurable) (continuous_etaC X)

/-- **The trace stopped at a stop is measurable for the stopped σ-algebra.** -/
theorem measurable_stopped_etaC (r : RecordedDrive w X) (hXm : Measurable X)
    (hreg : Regular X P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (driveInfo P w X r) τ)
    (s : ℝ≥0) :
    Measurable[hτ.measurableSpace] fun ω => etaC X (min (τ ω) (s : WithTop ℝ≥0)).untopA ω := by
  have hτs := hτ.min_const s
  have h := measurable_stoppedValue (isStronglyProgressive_etaC r hXm hreg) hτs
  exact h.mono (hτs.measurableSpace_mono hτ fun ω => min_le_left _ _) le_rfl

/-- **Capped hitting times of closed sets are stops.** -/
theorem isStoppingTime_hit (r : RecordedDrive w X) (hXm : Measurable X) (hreg : Regular X P)
    {K : Set Sph} (hK : IsClosed K) (T : ℝ≥0) :
    IsStoppingTime (driveInfo P w X r) fun ω =>
      ((hittingBtwn (fun t ω => pt (etaC X t ω)) K 0 T ω : ℝ≥0) : WithTop ℝ≥0) :=
  Semimart.isStoppingTime_exit (fun t => PathMeasurable.measurable_pt.comp
      (adapted_etaC r hXm hreg t))
    (fun ω => OnePoint.continuous_coe.comp (continuous_etaC X ω)) hK T

/-- The stages of a completed coupling are regular. -/
theorem regular_of_coupling {q : ℝ} {h : Ω → HField} (hC : CompletedCoupling q w P X h) :
    Regular X P := by
  obtain ⟨-, ⟨F, B, hS⟩, hae⟩ := hC
  filter_upwards [hS.2.1.1.2.2.2.2, hae] with ω hp hg
  exact ⟨hp.2.2.2.1, hp.1, hg.2⟩

end IGBlueprint.Lib.N4_1Hit

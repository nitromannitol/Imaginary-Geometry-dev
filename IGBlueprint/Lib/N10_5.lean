import IGBlueprint.Bands
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N9_2Flow
import QuantumZipper.Proofs.Loewner.CaraRZ
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Foundations.Loewner.YuanCorollary13Tip

/-!
# Node 10.5: the trace radius from the driver

The printed proof of 10.5 (IG.tex 4330-4357) bounds the hull radius "by the driver and time
bounds". Deterministically, for a generated stage with continuous driver started at `0`:

* `norm_eta_le`: if `|W| ≤ M` up to time `T`, the trace through `T` stays in the closed ball of
  radius `M + 3 √T` (Leo's `CaraR.fwdHull_subset_closedBall` and the tip limit of a generating
  trace, extended to the lifetime by continuity of the trace);
* `driveEv_of_far`: on a generated stage the event of node 10.5 at radius `ρ` implies the event
  `DriveEv ρ` on the drive alone: finite lifetime, and the driver exceeds `ρ/2` before the lifetime
  or the lifetime exceeds `(ρ/6)^2`;
* `far_subset`, `measurableSet_farQ`: on continuous traces the event has a countable measurable
  description, so it is measured along the run realizing `stageLaw` (`real_far_le`);
* `n10_5_of_driveTail`: node 10.5 from `DriveTail`, the drive estimate along every run.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open IGBlueprint
open QuantumZipper (fwdMapInv fwdHull)

/-- The trace at a time strictly before the lifetime lies in the closed ball given by a driver
bound up to that time. -/
theorem norm_eta_le_of_lt {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {M : ℝ} {t : ℝ≥0} (hM : ∀ s : ℝ≥0, s ≤ t → |a.W s| ≤ M) (ht : (t : ℝ≥0∞) < a.life) :
    ‖a.η t‖ ≤ M + 3 * Real.sqrt t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
  · subst h0
    rw [hg.1.1, norm_zero]
    have := hM 0 le_rfl
    simp only [NNReal.coe_zero, Real.sqrt_zero, mul_zero, add_zero]
    exact (abs_nonneg _).trans this
  have hW' : Continuous fun s : ℝ => a.W s.toNNReal := hW.comp continuous_real_toNNReal
  have hW0' : (fun s : ℝ => a.W s.toNNReal) 0 = 0 := by simp [hW0]
  have htip := hg.1.tendsto_fwdMapInv_tip hW.continuousOn hW0 ht
  have hpos' : (0 : ℝ) < t := by exact_mod_cast hpos
  have hcl := InteractingSLE.YuanCorollary13.mem_closure_fwdHull_of_tendsto hW' hW0' hpos' htip
  have hsub : fwdHull (fun s : ℝ => a.W s.toNNReal) t ⊆ closedBall 0 (M + 3 * Real.sqrt t) :=
    QuantumZipper.CaraR.fwdHull_subset_closedBall hW' hpos' fun r hr => by
      refine hM _ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
      exact hr.2
  have := (isClosed_closedBall.closure_subset_iff.2 hsub) hcl
  rwa [mem_closedBall, dist_zero_right] at this

/-- **The trace radius from the driver.** If the driver is bounded by `M ≥ 0` before the
lifetime up to time `T`, every trace point through the lifetime and through `T` lies in the
closed ball of radius `M + 3 √T`. -/
theorem norm_eta_le {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {M : ℝ} (hM0 : 0 ≤ M) {T : ℝ≥0} (hM : ∀ s : ℝ≥0, s ≤ T → (s : ℝ≥0∞) < a.life → |a.W s| ≤ M)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) (htT : t ≤ T) :
    ‖a.η t‖ ≤ M + 3 * Real.sqrt T := by
  have hmono : ∀ u : ℝ≥0, u ≤ T → (u : ℝ≥0∞) < a.life → ‖a.η u‖ ≤ M + 3 * Real.sqrt T := by
    intro u huT hu
    refine (norm_eta_le_of_lt hg hW hW0 (t := u) (fun s hs => hM s (hs.trans huT)
      (lt_of_le_of_lt (by exact_mod_cast hs) hu)) hu).trans ?_
    gcongr
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
  · subst h0
    rw [hg.1.1, norm_zero]
    positivity
  rcases eq_or_lt_of_le ht with heq | hlt
  · -- the lifetime itself: a limit of earlier trace points
    have hcont : ContinuousWithinAt a.η {s : ℝ≥0 | (s : ℝ≥0∞) ≤ a.life} t :=
      hg.1.2.1 t ht
    have hlim : Tendsto a.η (𝓝[<] t) (𝓝 (a.η t)) := by
      refine hcont.mono_of_mem_nhdsWithin ?_
      exact eventually_nhdsWithin_of_forall fun s (hs : s < t) => by
        show (s : ℝ≥0∞) ≤ a.life
        rw [← heq]; exact_mod_cast hs.le
    have hev : ∀ᶠ s in 𝓝[<] t, ‖a.η s‖ ≤ M + 3 * Real.sqrt T :=
      eventually_nhdsWithin_of_forall fun s (hs : s < t) =>
        hmono s (hs.le.trans htT) (by rw [← heq]; exact_mod_cast hs)
    have : (𝓝[<] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio' (⟨0, hpos⟩ : (Iio t).Nonempty)]
      exact mem_Iic.2 le_rfl
    exact le_of_tendsto hlim.norm hev
  · exact hmono t htT hlt

/-! ### The event of node 10.5 on the drive -/

/-- The event on the drive alone: finite lifetime, and the driver exceeds `ρ/2` before the
lifetime or the lifetime exceeds `(ρ/6)^2`. -/
def DriveEv (ρ : ℝ) (a : Drive) : Prop :=
  a.life < ⊤ ∧ ((∃ s : ℝ≥0, (s : ℝ≥0∞) < a.life ∧ ρ / 2 < |a.W s|) ∨ (ρ / 6) ^ 2 < a.life.toReal)

/-- The event of node 10.5 at radius `ρ`. -/
def FarEv (ρ : ℝ) : Set Stage :=
  {a | a.life < ⊤ ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ ρ < ‖a.η t‖}

/-- **Pathwise inclusion.** On a generated stage with continuous driver started at `0`, the
event of node 10.5 at radius `ρ ≥ 0` implies the drive event. -/
theorem driveEv_of_far {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : a ∈ FarEv ρ) : DriveEv ρ a.toDrive := by
  obtain ⟨hl, t, ht, hfar⟩ := ha
  refine ⟨hl, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hW', hT⟩ := hno
  set T : ℝ≥0 := a.life.toNNReal with hTdef
  have hlT : a.life = (T : ℝ≥0∞) := (ENNReal.coe_toNNReal hl.ne).symm
  have htT : t ≤ T := by
    have : (t : ℝ≥0∞) ≤ (T : ℝ≥0∞) := hlT ▸ ht
    exact_mod_cast this
  have hb := norm_eta_le hg hW hW0 (M := ρ / 2) (by positivity) (T := T)
    (fun s _ hs => hW' s hs) ht htT
  have hT' : Real.sqrt T ≤ ρ / 6 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : a.life.toReal = (T : ℝ) := rfl
    linarith
  linarith

/-- A countable description of the event of node 10.5 on continuous traces. -/
def FarQ (ρ : ℝ) : Set Stage :=
  ⋃ q : ℚ, {a | a.life < ⊤ ∧ ((((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life) ∧
    ρ < ‖a.η (q : ℝ).toNNReal‖}

theorem measurableSet_farQ (ρ : ℝ) : MeasurableSet (FarQ ρ) := by
  refine MeasurableSet.iUnion fun q => ?_
  refine (measurableSet_lt PathMeasurable.measurable_life measurable_const).inter
    ((measurableSet_le measurable_const PathMeasurable.measurable_life).inter ?_)
  exact measurableSet_lt measurable_const
    (PathMeasurable.measurable_eta_at _).norm

theorem farQ_subset (ρ : ℝ) : FarQ ρ ⊆ FarEv ρ := by
  intro a ha
  obtain ⟨q, hl, hq, hρ⟩ := mem_iUnion.1 ha
  exact ⟨hl, (q : ℝ).toNNReal, hq, hρ⟩

/-- On continuous traces the event has a countable description. -/
theorem far_subset (ρ : ℝ) : FarEv ρ ⊆ {a | ¬ Continuous a.η} ∪ FarQ ρ := by
  intro a ⟨hl, t, ht, hfar⟩
  by_cases hc : Continuous a.η
  swap
  · exact Or.inl hc
  right
  -- the open set of times where the trace is far
  set U : Set ℝ≥0 := {s | ρ < ‖a.η s‖} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp hc)
  have htU : t ∈ U := hfar
  -- the times at most the lifetime, near `t`, contain a rational point of `U`
  have key : ∃ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life ∧ (q : ℝ).toNNReal ∈ U := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
    · subst h0
      exact ⟨0, by simp, by simpa using htU⟩
    -- a rational time in `U ∩ (0, t)`
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo t htU
    have hpos' : (0 : ℝ) < t := by exact_mod_cast hpos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((t : ℝ) - ε / 2) < t from
      max_lt hpos' (by linarith))
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
    have hqe : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0.le
    refine ⟨q, ?_, hball ?_⟩
    · refine le_trans ?_ ht
      have : (q : ℝ).toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe, hqe]; exact hq2.le
      exact_mod_cast this
    · rw [Metric.mem_ball, NNReal.dist_eq, hqe, abs_lt]
      have := le_max_right 0 ((t : ℝ) - ε / 2)
      constructor <;> linarith
  obtain ⟨q, hq, hqU⟩ := key
  exact mem_iUnion.2 ⟨q, hl, hq, hqU⟩

/-- **Transfer to the drive.** A bound on the drive event along every run bounds the event of
node 10.5 under the stage law. -/
theorem real_far_le {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) {ρ B : ℝ} (hρ : 0 ≤ ρ)
    (hB0 : 0 ≤ B)
    (hB : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      e.law {ω | DriveEv ρ (X ω).toDrive} ≤ ENNReal.ofReal B) :
    (stageLaw k w).real (FarEv ρ) ≤ B := by
  obtain ⟨e, X, hR, hXa, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
  have e1 : stageLaw k w = e.law.map X := hmap.symm
  have hXm : Measurable X := hR.1
  have hmeas : MeasurableSet ({a : Stage | ¬ Continuous a.η} ∪ FarQ ρ) :=
    PathMeasurable.measurableSet_cont.compl.union (measurableSet_farQ ρ)
  have hdr := N9_2Flow.ae_driver hR
  have hle : stageLaw k w (FarEv ρ) ≤ ENNReal.ofReal B := by
    calc stageLaw k w (FarEv ρ)
        ≤ stageLaw k w ({a : Stage | ¬ Continuous a.η} ∪ FarQ ρ) := measure_mono (far_subset ρ)
      _ = e.law (X ⁻¹' ({a : Stage | ¬ Continuous a.η} ∪ FarQ ρ)) := by
          rw [e1, Measure.map_apply hXm hmeas]
      _ ≤ e.law {ω | DriveEv ρ (X ω).toDrive} := by
          refine measure_mono_ae ?_
          filter_upwards [hdr] with ω ⟨hg, hWc, hW0⟩ hω
          have hc : Continuous (X ω).η := N4_3Start.eta_continuous hg
          rcases hω with h | h
          · exact absurd hc h
          · exact driveEv_of_far hg hWc hW0 hρ (farQ_subset ρ h)
      _ ≤ ENNReal.ofReal B := hB e X hR
  have hfin : stageLaw k w (FarEv ρ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [Measure.real]
  exact (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hle |>.trans
    (ENNReal.toReal_ofReal hB0).le

/-! ### Node 10.5 from the drive estimate -/

/-- **The remaining estimate of node 10.5, on the drive.** Uniformly in the positions, along every
run of a ready word with the given weights and protected left side, the drive event at radius
`R b` has probability at most `C R^{-c}`. -/
def DriveTail (k : ℝ) (l r : List ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    ∀ b R : ℝ, 0 < b → (∀ x ∈ w.sites .right, x ≤ b) → 2 ≤ R →
    ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      e.law {ω | DriveEv (R * b) (X ω).toDrive} ≤ ENNReal.ofReal (C * R ^ (-c))

/-- **Node 10.5 from the drive estimate.** -/
theorem n10_5_of_driveTail {k : ℝ} (hk : 0 < k) {l r : List ℝ} (h : DriveTail k l r) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    ∀ b R : ℝ, 0 < b → (∀ x ∈ w.sites .right, x ≤ b) → 2 ≤ R →
      (stageLaw k w).real {a | a.life < ⊤ ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧
        R*b < ‖a.η t‖} ≤ C*R^(-c) := by
  obtain ⟨C, c, hC, hc, hT⟩ := h
  refine ⟨C, c, hC, hc, fun w hwl hw hp b R hb hsite hR => ?_⟩
  have hRb : 0 ≤ R * b := mul_nonneg (by linarith) hb.le
  have hB0 : 0 ≤ C * R ^ (-c) := mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)
  exact real_far_le hk hw.1 hRb hB0 fun e X hX => hT w hwl hw hp b R hb hsite hR e X hX

end IGBlueprint.Lib.N10_5

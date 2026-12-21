import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N8_2Up
import IGBlueprint.Lib.N8_2DensCoup
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# Node 8.2, C1: the agreement event on continuous stages is measurable

`N8_2Up.AgreeWithin w R a b` quantifies over all real times, so it is not measurable as it stands. On
stages whose trace and driving coordinates are continuous (an event, since `Drive` and `Stage`
observe `decide (Continuous …)`), it is equivalent to its form at the rational times together with a
separate end-of-life clause.

* `agreeWithin_iff`: on continuous stages, `AgreeWithin ↔ RatAgree ∧ EndAgree`;
* `measurableSet_agree`: `{p | Cont p.1 ∧ Cont p.2 ∧ AgreeWithin w R p.1 p.2}` is measurable;
* `exists_agree_coupling`: a tilt `weight P ρ` with observables `X, Y` that are a.s. continuous and in
  agreement gives a coupling of `P.map X` and `(weight P ρ).map Y` whose disagreement mass is at most
  `√(∫ ρ² dP - 1)`;
* `eta_eq_of_W_eq` (TiltData sub-item (T)): before both lifetimes, generated traces with drivers that
  agree on `[0, t]` agree at `t` (Leo's `LP.traceAt_eq_of_isGeneratingTrace`, `LP.traceAt_congr`);
* `TiltData`, `farStage_of_tiltData`: `N8_2Up.FarStage k` follows from one tilted splice per far
  mark with energies tending to `0`. This is row 10 item 2, the only analytic remainder of C1.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2AgreeMeas
open IGBlueprint IGBlueprint.Lib.N8_2Up

local instance : Countable Side := Function.Injective.countable
  (f := fun s : Side => match s with | .left => false | .right => true)
  (by intro s t h; cases s <;> cases t <;> simp_all)

/-! ### Rational times -/

/-- The rational sample times. -/
def rt (q : ℚ) : ℝ≥0 := Real.toNNReal q

theorem denseRange_rt : DenseRange rt := by
  have hs : Function.Surjective Real.toNNReal := fun r => ⟨r, Real.toNNReal_coe⟩
  show DenseRange (Real.toNNReal ∘ ((↑) : ℚ → ℝ))
  exact hs.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal

/-- Every time of `[0, t]` is a limit of rational times of `[0, t]`. -/
theorem mem_closure_rt {u t : ℝ≥0} (hut : u ≤ t) : u ∈ closure (range rt ∩ Iic t) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | h0
  · have hu : u = 0 := le_antisymm (by rw [h0]; exact hut) (zero_le : (0 : ℝ≥0) ≤ u)
    exact subset_closure (show u ∈ range rt ∩ Iic t from ⟨⟨0, by simp [rt, hu]⟩, hut⟩)
  · have h1 : Iio t ⊆ closure (Iio t ∩ range rt) :=
      denseRange_rt.open_subset_closure_inter isOpen_Iio
    have h3 : u ∈ closure (Iio t) := by
      rw [closure_Iio' (a := t) ⟨0, Set.mem_Iio.2 h0⟩]
      exact Set.mem_Iic.2 hut
    have h4 : Iio t ∩ range rt ⊆ range rt ∩ Iic t := fun x hx =>
      ⟨hx.2, Set.mem_Iic.2 (le_of_lt (Set.mem_Iio.1 hx.1))⟩
    exact closure_mono h4 (closure_minimal h1 isClosed_closure h3)

/-- A closed property of the rational times of `[0, t]` holds on `[0, t]`. -/
theorem of_closed {p : ℝ≥0 → Prop} (hp : IsClosed {u | p u}) {t : ℝ≥0}
    (h : ∀ q, rt q ≤ t → p (rt q)) {u : ℝ≥0} (hut : u ≤ t) : p u := by
  have hsub : range rt ∩ Iic t ⊆ {u | p u} := by
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    exact h q hq
  exact closure_minimal hsub hp (mem_closure_rt hut)

/-! ### Continuous stages and agreement -/

/-- All coordinates of a stage are continuous. -/
def Cont (a : Stage) : Prop :=
  Continuous a.η ∧ Continuous a.W ∧ ∀ s i, Continuous (a.V s i)

/-- Agreement of `b` with `a` at one time. -/
def Agr (w : Word) (a b : Stage) (t : ℝ≥0) : Prop :=
  (t : ℝ≥0∞) ≤ b.life ∧ b.η t = a.η t ∧ b.W t = a.W t ∧
    ∀ s i, i < (w.atSide s).length → b.V s i t = a.V s i t

/-- The rational form of `AgreeWithin` before the end of life. -/
def RatAgree (w : Word) (R : ℝ) (a b : Stage) : Prop :=
  ∀ q : ℚ, (rt q : ℝ≥0∞) ≤ a.life → (∀ q' : ℚ, rt q' ≤ rt q → ‖a.η (rt q')‖ ≤ R) →
    Agr w a b (rt q)

/-- The end-of-life clause of `AgreeWithin`, in rational form. -/
def EndAgree (R : ℝ) (a b : Stage) : Prop :=
  a.life ≠ ⊤ → (∀ q : ℚ, rt q ≤ a.life.toNNReal → ‖a.η (rt q)‖ ≤ R) → b.life = a.life

theorem isClosed_agr {w : Word} {a b : Stage} (ha : Cont a) (hb : Cont b) :
    IsClosed {t | Agr w a b t} := by
  have h1 : IsClosed {t : ℝ≥0 | (t : ℝ≥0∞) ≤ b.life} :=
    isClosed_le ENNReal.continuous_coe continuous_const
  have h2 : IsClosed {t | b.η t = a.η t} := isClosed_eq hb.1 ha.1
  have h3 : IsClosed {t | b.W t = a.W t} := isClosed_eq hb.2.1 ha.2.1
  have h4 : IsClosed {t : ℝ≥0 | ∀ s i, i < (w.atSide s).length → b.V s i t = a.V s i t} := by
    have e : {t : ℝ≥0 | ∀ s i, i < (w.atSide s).length → b.V s i t = a.V s i t} =
        ⋂ s, ⋂ i, {t | i < (w.atSide s).length → b.V s i t = a.V s i t} := by
      ext t
      simp only [mem_setOf_eq, mem_iInter]
    rw [e]
    exact isClosed_iInter fun s => isClosed_iInter fun i =>
      isClosed_imp isOpen_const (isClosed_eq (hb.2.2 s i) (ha.2.2 s i))
  exact h1.inter (h2.inter (h3.inter h4))

/-- A bound at the rational times of `[0, t]` holds on `[0, t]`. -/
theorem bound_of_rat {a : Stage} (ha : Continuous a.η) {R : ℝ} {t : ℝ≥0}
    (h : ∀ q : ℚ, rt q ≤ t → ‖a.η (rt q)‖ ≤ R) : ∀ u ≤ t, ‖a.η u‖ ≤ R := fun u hu =>
  of_closed (p := fun u => ‖a.η u‖ ≤ R) (isClosed_le (continuous_norm.comp ha) continuous_const)
    h hu

/-- **On continuous stages, agreement within `R` is its rational form.** -/
theorem agreeWithin_iff {w : Word} {R : ℝ} {a b : Stage} (ha : Cont a) (hb : Cont b) :
    AgreeWithin w R a b ↔ RatAgree w R a b ∧ EndAgree R a b := by
  constructor
  · intro h
    refine ⟨fun q hq hr => ?_, fun hne hr => ?_⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := h (rt q) hq (bound_of_rat ha.1 hr)
      exact ⟨h1, h2, h3, h4⟩
    · have hL : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hne
      exact (h a.life.toNNReal hL.le (bound_of_rat ha.1 hr)).2.2.2.2 hL
  · rintro ⟨hR, hE⟩ t ht hbd
    have hA : Agr w a b t := by
      refine of_closed (p := Agr w a b) (isClosed_agr ha hb) (fun q hq => ?_) le_rfl
      exact hR q ((ENNReal.coe_le_coe.2 hq).trans ht) fun q' hq' => hbd _ (hq'.trans hq)
    obtain ⟨h1, h2, h3, h4⟩ := hA
    refine ⟨h1, h2, h3, h4, fun hta => ?_⟩
    have hne : a.life ≠ ⊤ := by
      rw [← hta]
      exact ENNReal.coe_ne_top
    have htL : a.life.toNNReal = t := by
      rw [← hta, ENNReal.toNNReal_coe]
    exact hE hne fun q hq => hbd _ (by rw [← htL]; exact hq)

/-! ### Measurability -/

theorem measurable_stageObs :
    Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
  comap_measurable _

theorem measurable_eta_at (t : ℝ≥0) : Measurable fun a : Stage => a.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_stageObs))

theorem measurable_W_at (t : ℝ≥0) : Measurable fun a : Stage => a.W t :=
  (N2_3.measurable_drive_W_at t).comp N2_3.measurable_toDrive

theorem measurable_V_at (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable fun a : Stage => a.V s i t :=
  (N2_3.measurable_drive_V_at s i t).comp N2_3.measurable_toDrive

theorem measurable_life : Measurable fun a : Stage => a.life :=
  N2_3.measurable_drive_life.comp N2_3.measurable_toDrive

theorem measurableSet_cont : MeasurableSet {a : Stage | Cont a} := by
  have mdη : Measurable fun a : Stage => decide (Continuous a.η) :=
    measurable_snd.comp (measurable_snd.comp measurable_stageObs)
  have md : Measurable fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp N2_3.measurable_driveObs))).comp
      N2_3.measurable_toDrive
  have e : {a : Stage | Cont a} = (fun a : Stage => decide (Continuous a.η)) ⁻¹' {true} ∩
      (fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) ⁻¹' {true} := by
    ext a
    simp only [Cont, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
      decide_eq_true_eq]
  rw [e]
  exact (mdη (measurableSet_singleton true)).inter (md (measurableSet_singleton true))

theorem measurable_agr (w : Word) (t : ℝ≥0) :
    Measurable fun p : Stage × Stage => Agr w p.1 p.2 t := by
  simp only [Agr]
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact measurableSet_setOfPred.1
      (measurableSet_le measurable_const (measurable_life.comp measurable_snd))
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun ((measurable_eta_at t).comp measurable_snd)
      ((measurable_eta_at t).comp measurable_fst))
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun ((measurable_W_at t).comp measurable_snd)
      ((measurable_W_at t).comp measurable_fst))
  · refine Measurable.forall fun s => Measurable.forall fun i => Measurable.imp measurable_const ?_
    exact measurableSet_setOfPred.1 (measurableSet_eq_fun
      ((measurable_V_at s i t).comp measurable_snd) ((measurable_V_at s i t).comp measurable_fst))

theorem measurable_norm_eta (t : ℝ≥0) (R : ℝ) :
    Measurable fun p : Stage × Stage => ‖p.1.η t‖ ≤ R :=
  measurableSet_setOfPred.1
    (measurableSet_le ((measurable_eta_at t).comp measurable_fst).norm measurable_const)

theorem measurable_ratAgree (w : Word) (R : ℝ) :
    Measurable fun p : Stage × Stage => RatAgree w R p.1 p.2 := by
  simp only [RatAgree]
  refine Measurable.forall fun q => Measurable.imp ?_ (Measurable.imp ?_ (measurable_agr w _))
  · exact measurableSet_setOfPred.1
      (measurableSet_le measurable_const (measurable_life.comp measurable_fst))
  · exact Measurable.forall fun q' => Measurable.imp measurable_const (measurable_norm_eta _ R)

theorem measurable_endAgree (R : ℝ) :
    Measurable fun p : Stage × Stage => EndAgree R p.1 p.2 := by
  simp only [EndAgree]
  refine Measurable.imp ?_ (Measurable.imp ?_ ?_)
  · exact measurableSet_setOfPred.1
      ((measurable_life.comp measurable_fst) (measurableSet_singleton ⊤).compl)
  · refine Measurable.forall fun q => Measurable.imp ?_ (measurable_norm_eta _ R)
    exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
      (ENNReal.measurable_toNNReal.comp (measurable_life.comp measurable_fst)))
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_life.comp measurable_snd)
      (measurable_life.comp measurable_fst))

/-- **The agreement event on continuous stages is measurable.** -/
theorem measurableSet_agree (w : Word) (R : ℝ) :
    MeasurableSet {p : Stage × Stage | Cont p.1 ∧ Cont p.2 ∧ AgreeWithin w R p.1 p.2} := by
  have e : {p : Stage × Stage | Cont p.1 ∧ Cont p.2 ∧ AgreeWithin w R p.1 p.2} =
      {p : Stage × Stage | Cont p.1 ∧ Cont p.2 ∧ (RatAgree w R p.1 p.2 ∧ EndAgree R p.1 p.2)} := by
    ext p
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (agreeWithin_iff h1 h2).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (agreeWithin_iff h1 h2).2 h3⟩
  rw [e]
  have hc1 : Measurable fun p : Stage × Stage => Cont p.1 :=
    measurableSet_setOfPred.1 (measurable_fst measurableSet_cont)
  have hc2 : Measurable fun p : Stage × Stage => Cont p.2 :=
    measurableSet_setOfPred.1 (measurable_snd measurableSet_cont)
  exact measurableSet_setOfPred.2
    (hc1.and (hc2.and ((measurable_ratAgree w R).and (measurable_endAgree R))))

/-! ### The coupling and the reduction of `FarStage` -/

/-- **A tilt with a.s. agreement gives an agreement coupling.** -/
theorem exists_agree_coupling {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Ω → ℝ} (hρ0 : ∀ ω, 0 ≤ ρ ω) (hint : Integrable ρ P)
    (hint2 : Integrable (fun ω => ρ ω ^ 2) P) (h1 : ∫ ω, ρ ω ∂P = 1) {X Y : Ω → Stage}
    (hX : Measurable X) (hY : Measurable Y) (w : Word) (R : ℝ)
    (hXY : ∀ᵐ ω ∂P, Cont (X ω) ∧ Cont (Y ω) ∧ AgreeWithin w R (X ω) (Y ω)) :
    ∃ J : Measure (Stage × Stage), Coupling J (P.map X) ((weight P ρ).map Y) ∧
      J {p | ¬ AgreeWithin w R p.1 p.2} ≤ ENNReal.ofReal (√(∫ ω, ρ ω ^ 2 ∂P - 1)) :=
  N8_2DensCoup.exists_coupling_of_tilt hρ0 hint hint2 h1 hX hY (measurableSet_agree w R)
    (fun _ hp => hp.2.2) hXY

/-- **The splice data for one far mark** (row 10 item 2): on one probability space, the stage `X`
of `w` under `P`, the stage `Y` of `v` under the tilt `weight P ρ` with energy `e`, both continuous,
agreeing within `R`. -/
def TiltData (k : ℝ) (w v : Word) (R e : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ρ : Ω → ℝ) (X Y : Ω → Stage),
    IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
    (∀ ω, 0 ≤ ρ ω) ∧ Integrable ρ P ∧ Integrable (fun ω => ρ ω ^ 2) P ∧ ∫ ω, ρ ω ∂P = 1 ∧
    ∫ ω, ρ ω ^ 2 ∂P ≤ Real.exp e ∧
    P.map X = stageLaw k w ∧ (weight P ρ).map Y = stageLaw k v ∧
    ∀ᵐ ω ∂P, Cont (X ω) ∧ Cont (Y ω) ∧ AgreeWithin w R (X ω) (Y ω)

/-- One splice gives one coupling, with disagreement at most `√(exp e - 1)`. -/
theorem exists_coupling_of_tiltData {k : ℝ} {w v : Word} {R e : ℝ} (h : TiltData k w v R e) :
    ∃ J : Measure (Stage × Stage), Coupling J (stageLaw k w) (stageLaw k v) ∧
      J {p | ¬ AgreeWithin w R p.1 p.2} ≤ ENNReal.ofReal (√(Real.exp e - 1)) := by
  obtain ⟨Ω, mΩ, P, ρ, X, Y, hP, hX, hY, hρ0, hint, hint2, h1, he, hlX, hlY, hXY⟩ := h
  obtain ⟨J, hJ, hbad⟩ := exists_agree_coupling hρ0 hint hint2 h1 hX hY w R hXY
  refine ⟨J, ?_, hbad.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith)))⟩
  rw [← hlX, ← hlY]
  exact hJ

/-- **`FarStage` from one tilted splice per far mark**, with energies tending to `0`. -/
theorem farStage_of_tiltData {k : ℝ}
    (h : ∀ (w : Word) (c : ℝ) (x : ℕ → ℝ), w.ready → (∀ n, (farLeft w (x n) c).ready) →
      Tendsto x atTop atBot → ∀ R : ℝ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, TiltData k w (farLeft w (x n) c) R (e n)) :
    FarStage k := by
  intro w c x hw hv hx R
  obtain ⟨e, he, hT⟩ := h w c x hw hv hx R
  choose J hJ hbad using fun n => exists_coupling_of_tiltData (hT n)
  exact ⟨J, hJ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (N8_2DensCoup.tendsto_sqrt_exp_sub_one he) (fun n => zero_le) hbad⟩

/-! ### Traces from drivers (TiltData sub-item (T)) -/

/-- **Generated traces are read off the driver**: before both lifetimes, drivers that agree on
`[0, t]` give the same trace point at `t`. -/
theorem eta_eq_of_W_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W) (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0)
    {t : ℝ≥0} (hta : (t : ℝ≥0∞) < a.life) (htb : (t : ℝ≥0∞) < b.life)
    (hW : ∀ r ≤ t, b.W r = a.W r) : b.η t = a.η t := by
  rw [← InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hb.1 hbW.continuousOn hb0 htb,
    ← InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace ha.1 haW.continuousOn ha0 hta]
  exact InteractingSLE.LP.traceAt_congr hW

end IGBlueprint.Lib.N8_2AgreeMeas

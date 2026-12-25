import IGBlueprint.Lib.N19_4FinSup
import IGBlueprint.Lib.N76_1FinRefl
import MoT.S08AA
import MoT.S15A1B

/-!
# 15.A1, part D: the path up to the inverse time, read from the driver

`pst T w`: the stage with driver `w`, stopped at `T`. For a good chord it is `stopStage a T` (`pst_drv`), and for a stopping time `S` the stage `pst S` is known at
the time `S` (`measurable_pst`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A1

open MoT.S15A22 MoT.Sk15 MoT.S08A MoT.Anc
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {w : Dr} {γ W : ℝ} {T t s v r : ℝ≥0} {a : Stage}

/-- A continuous adapted process, stopped, is known at the stopping time. -/
theorem stopped {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Dr)} {Y : ℝ≥0 → Dr → E}
    (hY : ∀ t, Measurable[𝓕 t] (Y t)) (hc : ∀ w, Continuous (Y · w)) {S : Dr → ℝ≥0} (hS : IsStoppingTime 𝓕 fun w => (S w : WithTop ℝ≥0)) (u : ℝ≥0) :
    Measurable[hS.measurableSpace] fun w => Y (min (S w) u) w := by
  have hp : IsStronglyProgressive 𝓕 Y := StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t => (hY t).stronglyMeasurable) hc
  have hρ := hS.min_const u
  have h := measurable_stoppedValue hp hρ
  refine Measurable.mono ?_ (hρ.measurableSpace_mono hS fun ω => min_le_left _ _) le_rfl
  convert h using 1
  funext w
  simp only [stoppedValue]
  rw [← WithTop.coe_min]; rfl

/-- A continuous adapted process at a stopping time. -/
theorem at_stop {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Dr)} {Y : ℝ≥0 → Dr → E}
    (hY : ∀ t, Measurable[𝓕 t] (Y t)) (hc : ∀ w, Continuous (Y · w)) {S : Dr → ℝ≥0} (hS : IsStoppingTime 𝓕 fun w => (S w : WithTop ℝ≥0)) :
    Measurable[hS.measurableSpace] fun w => Y (S w) w :=
  measurable_stoppedValue (StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hY t).stronglyMeasurable) hc) hS

/-! ## The trace -/

/-- The trace of the driver, made continuous. -/
def tr (w : Dr) : ℝ≥0 → ℂ := Lib.StageLaw.creg fun s => LP.traceAt s w

theorem measurable_at (t : ℝ≥0) : Measurable fun w : Dr => LP.traceAt t w :=
  (LP.measurable_traceAt t).comp (measurable_pi_iff.2 measurable_ev)

theorem measurable_tr (t : ℝ≥0) : Measurable fun w : Dr => tr w t :=
  (measurable_pi_apply t).comp (Lib.StageLaw.measurable_creg (X := fun s (w : Dr) => LP.traceAt s w) measurable_at)

theorem at_drv (h : Chord a) (s : ℝ≥0) : LP.traceAt s (drv a) = a.η s := by
  have e : (drv a : ℝ≥0 → ℝ) = a.W := funext (drv_eq h.shore.cont)
  rw [e]
  exact LP.traceAt_eq_of_isGeneratingTrace h.shore.gen.1 h.shore.cont.continuousOn h.shore.zero (h.shore.lt s)

theorem tr_drv (h : Chord a) : tr (drv a) = a.η := by
  rw [tr, funext (at_drv h), Lib.StageLaw.creg_eq h.cont]

theorem ae_chord' (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∀ᵐ a ∂fwdLaw γ W, Chord a :=
  ae_chord (sq_pos hγ.1) (by nlinarith [hγ.1, hγ.2]) hW

theorem tr_adapted (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (t : ℝ≥0) : Measurable[FF γ W t] fun w : Dr => tr w t := by
  refine adapted_of_ae (g := fun w : Dr => LP.traceAt t w) (measurable_tr t) ?_ ?_
  · have e : (fun w : Dr => LP.traceAt t w) = fun w : Dr => LP.traceAt t fun u => w (min u t) :=
      funext fun w => LP.traceAt_congr fun r hr => by rw [min_eq_left hr]
    rw [e]
    exact (LP.measurable_traceAt t).comp ((@measurable_pi_iff _ _ _ (FF γ W t) _ _).2 fun u => (ev_adapted hγ.1 hW _).mono ((FF γ W).mono (min_le_right _ _)) le_rfl)
  · refine (ae_map_iff measurable_drv.aemeasurable (measurableSet_eq_fun (measurable_tr t) (measurable_at t))).2 ?_
    filter_upwards [ae_chord' hγ hW] with a h
    show tr (drv a) t = LP.traceAt t (drv a)
    rw [tr_drv h, at_drv h]

/-! ## The stopped stage -/

/-- The stage of the driver `w`, stopped at `T`. -/
def pst (T : ℝ≥0) (w : Dr) : Stage where
  W u := w (min T u)
  V s i u := match s, i with
    | .right, 0 => im 0 w (min T u)
    | _, _ => 0
  life := ⊤
  η u := tr w (min T u)

theorem pst_drv {ρ : ℝ} (h : Chord a) (hf : a.toDrive.frozen (fw ρ)) (T : ℝ≥0) : pst T (drv a) = stopStage a T := by
  have e1 : (pst T (drv a)).W = (stopStage a T).W := funext fun u => drv_eq h.shore.cont _
  have e2 : (pst T (drv a)).V = (stopStage a T).V := by
    funext s i u
    rcases s with _ | _
    · exact (congrFun (hf.2.2.1 .left i (Nat.zero_le _)) _).symm
    · rcases i with _ | i
      · show im 0 (drv a) (min T u) = a.V .right 0 (min T u)
        rw [h.force, im_apply, rl_drv h.shore.cont]
      · exact (congrFun (hf.2.2.1 .right (i + 1) (Nat.le_add_left 1 i)) _).symm
  have e3 : (pst T (drv a)).life = (stopStage a T).life := h.shore.top.symm
  have e4 : (pst T (drv a)).η = (stopStage a T).η := funext fun u => by
    show tr (drv a) (min T u) = a.η (min T u)
    rw [tr_drv h]
  have ext : ∀ {b c : Stage}, b.W = c.W → b.V = c.V → b.life = c.life → b.η = c.η → b = c := by
    rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h1 h2 h3 h4
    dsimp only at h1 h2 h3 h4
    subst h1 h2 h3 h4; rfl
  exact ext e1 e2 e3 e4

/-- A map into stages is measurable if its coordinates are, and all paths are continuous. -/
theorem measurable_to_stage {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Stage} (h1 : ∀ u, Measurable fun ω => (Y ω).W u) (h2 : ∀ s i u, Measurable fun ω => (Y ω).V s i u)
    (h3 : Measurable fun ω => (Y ω).life) (h4 : ∀ u, Measurable fun ω => (Y ω).η u) (h5 : ∀ ω, Continuous (Y ω).W ∧ ∀ s i, Continuous ((Y ω).V s i))
    (h6 : ∀ ω, Continuous (Y ω).η) : Measurable Y := by
  have hd : Measurable fun ω => (Y ω).toDrive := by
    refine measurable_comap_iff.2 ?_
    refine (measurable_pi_iff.2 h1).prodMk ((measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun u => h2 s i u).prodMk (h3.prodMk ?_))
    exact measurable_const' fun ω ω' => by rw [decide_eq_true (h5 ω), decide_eq_true (h5 ω')]
  refine measurable_comap_iff.2 ?_
  refine hd.prodMk ((measurable_pi_iff.2 h4).prodMk ?_)
  exact measurable_const' fun ω ω' => by rw [decide_eq_true (h6 ω), decide_eq_true (h6 ω')]

theorem im_adapted (hγ : 0 < γ) (hW : 0 < W) (t : ℝ≥0) : Measurable[FF γ W t] fun w : Dr => im 0 w t := by
  have h := ((X_adapted hγ hW t).const_mul γ).add (ev_adapted hγ hW t)
  convert h using 1
  funext w
  simp only [Pi.add_apply, X, gap0_apply]; field_simp; ring

/-- **The stopped stage is known at the stopping time.** -/
theorem measurable_pst (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {S : Dr → ℝ≥0} (hS : IsStoppingTime (FF γ W) fun w => (S w : WithTop ℝ≥0)) :
    Measurable[hS.measurableSpace] fun w => pst (S w) w := by
  have c : ∀ w : Dr, Continuous fun u : ℝ≥0 => min (S w) u := fun w => continuous_const.min continuous_id
  refine @measurable_to_stage Dr hS.measurableSpace _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun u => stopped (Y := fun t w => w t) (ev_adapted hγ.1 hW) (fun w => w.continuous) hS u
  · intro s i u
    rcases s with _ | _
    · exact @measurable_const _ _ _ hS.measurableSpace _
    · rcases i with _ | i
      · exact stopped (Y := fun t w => im 0 w t) (im_adapted hγ.1 hW) (fun w => (im 0 w).continuous) hS u
      · exact @measurable_const _ _ _ hS.measurableSpace _
  · exact @measurable_const _ _ _ hS.measurableSpace _
  · exact fun u => stopped (Y := fun t w => tr w t) (tr_adapted hγ hW) (fun w => Lib.StageLaw.continuous_creg _) hS u
  · refine fun w => ⟨w.continuous.comp (c w), fun s i => ?_⟩
    rcases s with _ | _
    · exact continuous_const
    · rcases i with _ | i
      · exact (im 0 w).continuous.comp (c w)
      · exact continuous_const
  · exact fun w => (Lib.StageLaw.continuous_creg _).comp (c w)

theorem gp_adapted (hγ : 0 < γ) (hW : 0 < W) (q : ℝ) (t : ℝ≥0) : Measurable[FF γ W t] fun w : Dr => gp q w t := by
  have e : (fun w : Dr => gp q w t) = (fun w : Dr => gp q w t) ∘ fun w => stopD w t := funext fun w =>
    gp_congr fun u hu => by show w u = w (min t u); rw [min_eq_right hu]
  rw [e]
  refine ((measurable_ev t).comp (measurable_gpD q)).comp ?_
  exact S15A22.meas_dr (FF γ W t) fun u => (ev_adapted hγ hW _).mono ((FF γ W).mono (min_le_left _ _)) le_rfl

theorem ae_frozen (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∀ᵐ a ∂fwdLaw γ W, a.toDrive.frozen (fw (W - 2)) :=
  (Lib.N8_2Fin.ae_cW ⟨sq_pos hγ.1, by nlinarith [hγ.1, hγ.2]⟩ (Lib.N23_1.legal_one_of_side (mem_insert _ _) (by linarith))).mono fun a h => h.2.1

end MoT.S15A1

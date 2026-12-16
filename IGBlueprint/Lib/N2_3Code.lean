import IGBlueprint.Lib.N2_3Couple

/-!
# Node 2.3: a standard Borel code of stages, decoded without the word

A stage is coded by its lifetime and the dyadic values of its driver and of all force paths
(`code`, into the standard Borel space `StageCode`). The decoding `decode` (continuous
regularizations of the dyadic codes, the trace read off the driver) does not use the word. On the
measurable set `Good` of stages with continuous paths whose trace is the trace of the driver,
`decode (code a) = a`; every regular stage is good, so `decode ∘ code` is the identity almost
surely under every coupled law (`ae_decode_coupled`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_3

open IGBlueprint InteractingSLE.Sec2.Assembly

/-! ### Regularization of a dyadic code -/

/-- The continuous path of a dyadic code (`0` off the uniformly continuous codes). -/
def regC (c : PCode) (t : ℝ≥0) : ℝ := if ∀ N : ℕ, UC c N then dec c t else 0

theorem reg_eq_regC (f : ℝ≥0 → ℝ) : StageLaw.reg f = regC (enc f) := rfl

theorem continuous_regC (c : PCode) : Continuous (regC c) := by
  by_cases h : ∀ N : ℕ, UC c N
  · have e : regC c = dec c := funext fun t => by simp only [regC, if_pos h]
    rw [e]
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact ((h N).continuousOn t (le_of_lt hN)).continuousAt (Iic_mem_nhds hN)
  · have e : regC c = fun _ => 0 := funext fun t => by simp only [regC, if_neg h]
    rw [e]; exact continuous_const

theorem measurable_regC : Measurable regC := by
  have hS : MeasurableSet {c : PCode | ∀ N : ℕ, UC c N} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun N => measurableSet_UC _
  refine measurable_pi_iff.2 fun t => ?_
  unfold regC
  exact Measurable.ite hS (measurable_dec.comp (measurable_id.prodMk measurable_const))
    measurable_const

theorem regC_enc {f : ℝ≥0 → ℝ} (hf : Continuous f) : regC (enc f) = f :=
  (reg_eq_regC f).symm.trans (StageLaw.reg_eq hf)

theorem measurable_enc_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0 → ℝ}
    (hf : ∀ t, Measurable fun a => f a t) : Measurable fun a => enc (f a) :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => hf _

/-! ### The code and the decoding -/

/-- The code space: lifetime, dyadic code of the driver, of the left and of the right force paths. -/
abbrev StageCode : Type := ℝ≥0∞ × PCode × (ℕ → PCode) × (ℕ → PCode)

/-- The code space is standard Borel (stated as a theorem: Lib files add no global instance). -/
theorem standardBorelSpace_stageCode : StandardBorelSpace StageCode := by
  haveI : StandardBorelSpace PCode := StandardBorelSpace.pi_countable
  haveI : StandardBorelSpace (ℕ → PCode) := StandardBorelSpace.pi_countable
  haveI : StandardBorelSpace ((ℕ → PCode) × (ℕ → PCode)) := StandardBorelSpace.prod
  haveI : StandardBorelSpace (PCode × (ℕ → PCode) × (ℕ → PCode)) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

/-- The code of a stage. -/
def code (a : Stage) : StageCode :=
  (a.life, enc a.W, fun i => enc (a.V .left i), fun i => enc (a.V .right i))

/-- The force codes of one side. -/
def sideC (c : StageCode) : Side → ℕ → PCode
  | .left => c.2.2.1
  | .right => c.2.2.2

/-- The drive of a code. -/
def decodeDrive (c : StageCode) : Drive where
  W := regC c.2.1
  V s i := regC (sideC c s i)
  life := c.1

/-- **The stage of a code.** -/
def decode (c : StageCode) : Stage :=
  { toDrive := decodeDrive c, η := StageLaw.ctrace (decodeDrive c) }

theorem measurable_code : Measurable code := by
  refine measurable_drive_life.comp measurable_toDrive |>.prodMk ?_
  refine (measurable_enc_comp fun t => (measurable_drive_W_at t).comp measurable_toDrive).prodMk ?_
  refine (measurable_pi_iff.2 fun i => measurable_enc_comp fun t =>
    (measurable_drive_V_at .left i t).comp measurable_toDrive).prodMk ?_
  exact measurable_pi_iff.2 fun i => measurable_enc_comp fun t =>
    (measurable_drive_V_at .right i t).comp measurable_toDrive

theorem measurable_sideC (s : Side) (i : ℕ) : Measurable fun c : StageCode => sideC c s i := by
  cases s
  · exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · exact (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

theorem measurable_decodeDrive_W : Measurable fun c : StageCode => (decodeDrive c).W :=
  measurable_regC.comp (measurable_fst.comp measurable_snd)

theorem measurable_decodeDrive : Measurable decodeDrive := by
  have hV : Measurable fun c : StageCode => (decodeDrive c).V :=
    measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i =>
      measurable_regC.comp (measurable_sideC s i)
  have hfl : Measurable fun c : StageCode => decide (Continuous (decodeDrive c).W ∧
      ∀ s i, Continuous ((decodeDrive c).V s i)) := by
    have e : (fun c : StageCode => decide (Continuous (decodeDrive c).W ∧
        ∀ s i, Continuous ((decodeDrive c).V s i))) = fun _ => true :=
      funext fun c => decide_eq_true ⟨continuous_regC _, fun s i => continuous_regC _⟩
    rw [e]
    exact measurable_const
  exact StageLaw.measurable_of_comap
    (measurable_decodeDrive_W.prodMk (hV.prodMk (measurable_fst.prodMk hfl)))

theorem measurable_decode : Measurable decode := by
  have hη : Measurable fun c : StageCode => (decode c).η :=
    measurable_ctrace_comp measurable_decodeDrive_W measurable_fst
  have hfl : Measurable fun c : StageCode => decide (Continuous (decode c).η) := by
    have e : (fun c : StageCode => decide (Continuous (decode c).η)) = fun _ => true :=
      funext fun c => decide_eq_true (StageLaw.continuous_creg _)
    rw [e]
    exact measurable_const
  exact StageLaw.measurable_of_comap (measurable_decodeDrive.prodMk (hη.prodMk hfl))

/-! ### Good stages -/

/-- Stages with continuous paths whose trace agrees with the trace of the driver at dyadic times. -/
def Good (a : Stage) : Prop :=
  (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) ∧ Continuous a.η ∧
    ∀ n k : ℕ, a.η (dyad n k) = StageLaw.ctrace a.toDrive (dyad n k)

theorem measurableSet_good : MeasurableSet {a : Stage | Good a} := by
  have h1 : MeasurableSet {a : Stage | Continuous a.W ∧ ∀ s i, Continuous (a.V s i)} := by
    have hm : Measurable fun a : Stage =>
        decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_driveObs))).comp
        measurable_toDrive
    have e : {a : Stage | Continuous a.W ∧ ∀ s i, Continuous (a.V s i)} =
        (fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) ⁻¹' {true} := by
      ext a; simp
    rw [e]; exact hm (measurableSet_singleton _)
  have hobs : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
    comap_measurable _
  have hηm : Measurable fun a : Stage => a.η := measurable_fst.comp (measurable_snd.comp hobs)
  have h2 : MeasurableSet {a : Stage | Continuous a.η} := by
    have hm : Measurable fun a : Stage => decide (Continuous a.η) :=
      measurable_snd.comp (measurable_snd.comp hobs)
    have e : {a : Stage | Continuous a.η} =
        (fun a : Stage => decide (Continuous a.η)) ⁻¹' {true} := by
      ext a; simp
    rw [e]; exact hm (measurableSet_singleton _)
  have hct : Measurable fun a : Stage => StageLaw.ctrace a.toDrive :=
    measurable_ctrace_comp ((measurable_pi_iff.2 fun t => measurable_drive_W_at t).comp
      measurable_toDrive) (measurable_drive_life.comp measurable_toDrive)
  have h3 : MeasurableSet {a : Stage | ∀ n k : ℕ,
      a.η (dyad n k) = StageLaw.ctrace a.toDrive (dyad n k)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      measurableSet_eq_fun ((measurable_pi_apply _).comp hηm) ((measurable_pi_apply _).comp hct)
  exact h1.inter (h2.inter h3)

theorem eq_of_enc_eq {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n k : ℕ, f (dyad n k) = g (dyad n k)) : f = g := by
  have e : enc f = enc g := funext fun n => funext fun k => h n k
  rw [← regC_enc hf, ← regC_enc hg, e]

theorem ceq_of_dyad {f g : ℝ≥0 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n k : ℕ, f (dyad n k) = g (dyad n k)) : f = g := by
  have hre := eq_of_enc_eq (Complex.continuous_re.comp hf) (Complex.continuous_re.comp hg)
    fun n k => by simp only [Function.comp_apply, h n k]
  have him := eq_of_enc_eq (Complex.continuous_im.comp hf) (Complex.continuous_im.comp hg)
    fun n k => by simp only [Function.comp_apply, h n k]
  funext t
  exact Complex.ext (congrFun hre t) (congrFun him t)

theorem decodeDrive_code {a : Stage} (ha : Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :
    decodeDrive (code a) = a.toDrive := by
  refine drive_ext (regC_enc ha.1) ?_ rfl
  funext s i
  cases s
  · exact regC_enc (ha.2 .left i)
  · exact regC_enc (ha.2 .right i)

/-- **A good stage is the stage of its code.** -/
theorem decode_code {a : Stage} (ha : Good a) : decode (code a) = a := by
  have hd := decodeDrive_code ha.1
  refine stage_ext hd ?_
  show StageLaw.ctrace (decodeDrive (code a)) = a.η
  rw [hd]
  exact (ceq_of_dyad ha.2.1 (StageLaw.continuous_creg _) ha.2.2).symm

theorem good_of_regular {w : Word} {a : Stage} (ha : Regular w a) : Good a := by
  have hη := ctrace_eq ha
  refine ⟨⟨ha.1.1, ha.1.2.1⟩, ?_, fun n k => by rw [hη]⟩
  rw [← hη]
  exact StageLaw.continuous_creg _

/-- **Under the coupled law, the stage is decoded from its code**, without the word. -/
theorem ae_decode_coupled {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    ∀ᵐ x ∂coupled q w, decode (code x.1) = x.1 := by
  have hμ : IsCoupledLaw q w (coupled q w) := Classical.epsilon_spec (exists_isCoupledLaw hq hw)
  obtain ⟨e, X, h, F, B, hP, hXm, hC, hr, hμe⟩ := isCoupledLaw_data hμ
  have hφ : Measurable fun ω => (X ω, h ω) := hXm.prodMk hC.2.1
  have hG : ∀ᵐ x ∂coupled q w, Good x.1 := by
    rw [hμe]
    refine (ae_map_iff (p := fun x : Stage × HField => x.1 ∈ {a | Good a}) hφ.aemeasurable
      (measurable_fst measurableSet_good)).2 ?_
    filter_upwards [hr] with ω hω
    exact good_of_regular hω
  filter_upwards [hG] with x hx
  exact decode_code hx

end IGBlueprint.Lib.N2_3

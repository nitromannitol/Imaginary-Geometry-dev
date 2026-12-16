import IGBlueprint.Couplings
import IGBlueprint.Lib.PathMeasurable
import InteractingSLE.Spec.Exist.DetField
import InteractingSLE.Spec.Coupling.LawUniqueHistory
import InteractingSLE.Spec.Sec4.HistBorel

/-!
# Node 2.3, clause 1: the stage read off its paths, and uniqueness of the stage law

* `stageOfPaths w p`: the stage whose drive is the paths `p = (ζ, W, V^L, V^R)` frozen at `ζ`
  (`StageLaw.mkDrive`) and whose trace is read off the driver (`StageLaw.ctrace`). It is a
  measurable function of `p` (`measurable_stageOfPaths`), continuous for every `p`.
* `stageOfPaths_eq`: a frozen generated stage whose paths start at the marks is `stageOfPaths`
  of any paths that agree with its own before its lifetime.
* `stageOfHist`: the same read off a killed dyadic history (`LawUnique.killedHistory`).
* `isStageLaw_unique`: two stage laws of an ordered word are equal (Theorem 2.2's uniqueness in
  law, Leo's `LawUnique.map_killedHistory_eq` with `Sec4.killedStateLawUnique_of_isOrderedForceWord`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_3

open IGBlueprint

/-! ### Frozen paths (as in the stage graph of node 37.3) -/

theorem frzPath_of_frozen {x₀ : ℝ} {T : ℝ≥0∞} {f g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hfr : ∀ t : ℝ≥0, T ≤ t → g t = g T.toNNReal) (h0 : T = 0 → g 0 = x₀)
    (hfg : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → f t = g t) : StageLaw.frzPath x₀ T f = g := by
  have hv : StageLaw.frzVal x₀ T f = g := by
    funext t
    by_cases hT0 : T = 0
    · subst hT0
      rw [StageLaw.frzVal, if_pos rfl, hfr t zero_le, ENNReal.toNNReal_zero]
      exact (h0 rfl).symm
    by_cases ht : (t : ℝ≥0∞) < T
    · rw [StageLaw.frzVal, if_neg hT0, if_pos ht]
      exact hfg t ht
    · have hle : T ≤ t := not_lt.1 ht
      have htop : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
      have hx : 0 < T.toNNReal := ENNReal.toNNReal_pos hT0 htop
      rw [StageLaw.frzVal, if_neg hT0, if_neg ht, hfr t hle]
      unfold StageLaw.endVal
      have e : (fun n => f (StageLaw.dB n T.toNNReal)) = fun n => g (StageLaw.dB n T.toNNReal) :=
        funext fun n => hfg _ (StageLaw.dB_lt_of_ne hT0 n)
      rw [e]
      exact ((hg.tendsto _).comp ((StageLaw.tendsto_dB hx).mono_right
        nhdsWithin_le_nhds)).limUnder_eq
  rw [StageLaw.frzPath, hv]
  exact StageLaw.reg_eq hg

theorem measurable_frzPath' {α : Type*} [MeasurableSpace α] (x₀ : ℝ) {T : α → ℝ≥0∞}
    {f : α → ℝ≥0 → ℝ} (hT : Measurable T) (hf : Measurable f) :
    Measurable fun a => StageLaw.frzPath x₀ (T a) (f a) :=
  StageLaw.measurable_reg (X := fun u a => StageLaw.frzVal x₀ (T a) (f a) u) fun s =>
    (StageLaw.measurable_frzVal x₀ s).comp (hT.prodMk hf)

theorem drive_ext {a b : Drive} (hW : a.W = b.W) (hV : a.V = b.V) (hl : a.life = b.life) :
    a = b := by
  obtain ⟨W, V, l⟩ := a
  obtain ⟨W', V', l'⟩ := b
  dsimp only at hW hV hl
  subst hW hV hl
  rfl

theorem stage_ext {a b : Stage} (hd : a.toDrive = b.toDrive) (hη : a.η = b.η) : a = b := by
  obtain ⟨d, η⟩ := a
  obtain ⟨d', η'⟩ := b
  dsimp only at hd hη
  subst hd hη
  rfl

/-- A trace frozen at the lifetime is its own stopped trace. -/
theorem eta_min {a : Stage} (hg : a.generated) (t : ℝ≥0) :
    a.η (min (t : ℝ≥0∞) a.life).toNNReal = a.η t := by
  rcases le_total (t : ℝ≥0∞) a.life with h | h
  · rw [min_eq_left h, ENNReal.toNNReal_coe]
  · rw [min_eq_right h, hg.2.2.1 t h]

/-! ### The stage of paths -/

variable {w : Word}

/-- Paths `(ζ, W, V^L, V^R)`. -/
abbrev Paths (w : Word) : Type :=
  ℝ≥0∞ × (ℝ≥0 → ℝ) × (Fin w.left.length → ℝ≥0 → ℝ) × (Fin w.right.length → ℝ≥0 → ℝ)

/-- The drive of paths, frozen at the lifetime. -/
def driveOfPaths (w : Word) (p : Paths w) : Drive :=
  StageLaw.mkDrive w p.1 p.2.1 p.2.2.1 p.2.2.2

/-- **The stage of paths**: the frozen drive and the trace read off its driver. -/
def stageOfPaths (w : Word) (p : Paths w) : Stage :=
  { toDrive := driveOfPaths w p, η := StageLaw.ctrace (driveOfPaths w p) }

theorem continuous_stageOfPaths (p : Paths w) :
    (Continuous (stageOfPaths w p).W ∧ ∀ s i, Continuous ((stageOfPaths w p).V s i)) ∧
      Continuous (stageOfPaths w p).η :=
  ⟨⟨StageLaw.continuous_frzPath _ _ _, StageLaw.continuous_mkV _ _ _ _⟩,
    StageLaw.continuous_creg _⟩

theorem measurable_driveOfPaths_W : Measurable fun p : Paths w => (driveOfPaths w p).W :=
  measurable_frzPath' 0 measurable_fst (measurable_fst.comp measurable_snd)

theorem measurable_driveOfPaths_V : Measurable fun p : Paths w => (driveOfPaths w p).V := by
  refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => ?_
  cases s
  · by_cases hi : i < w.left.length
    · simp only [driveOfPaths, StageLaw.mkDrive, StageLaw.mkV, dif_pos hi]
      exact measurable_frzPath' _ measurable_fst
        ((measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    · simp only [driveOfPaths, StageLaw.mkDrive, StageLaw.mkV, dif_neg hi]
      exact measurable_const
  · by_cases hi : i < w.right.length
    · simp only [driveOfPaths, StageLaw.mkDrive, StageLaw.mkV, dif_pos hi]
      exact measurable_frzPath' _ measurable_fst
        ((measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    · simp only [driveOfPaths, StageLaw.mkDrive, StageLaw.mkV, dif_neg hi]
      exact measurable_const

theorem measurable_driveOfPaths : Measurable (driveOfPaths w) := by
  have hdec : Measurable fun p : Paths w => decide (Continuous (driveOfPaths w p).W ∧
      ∀ s i, Continuous ((driveOfPaths w p).V s i)) := by
    have e : (fun p : Paths w => decide (Continuous (driveOfPaths w p).W ∧
        ∀ s i, Continuous ((driveOfPaths w p).V s i))) = fun _ => true :=
      funext fun p => decide_eq_true (continuous_stageOfPaths p).1
    rw [e]
    exact measurable_const
  exact StageLaw.measurable_of_comap (measurable_driveOfPaths_W.prodMk
    (measurable_driveOfPaths_V.prodMk ((show Measurable fun p : Paths w => (driveOfPaths w p).life
      from measurable_fst).prodMk hdec)))

theorem measurable_ctrace_comp {α : Type*} [MeasurableSpace α] {d : α → Drive}
    (hW : Measurable fun a => (d a).W) (hl : Measurable fun a => (d a).life) :
    Measurable fun a => StageLaw.ctrace (d a) := by
  have hdt : Measurable fun a => (InteractingSLE.LP.drivingTrace ((d a).life, (d a).W)).2 :=
    measurable_snd.comp (InteractingSLE.LP.measurable_drivingTrace.comp (hl.prodMk hW))
  exact StageLaw.measurable_creg fun s => (measurable_pi_apply s).comp hdt

theorem measurable_stageOfPaths : Measurable (stageOfPaths w) := by
  have hη : Measurable fun p : Paths w => (stageOfPaths w p).η :=
    measurable_ctrace_comp measurable_driveOfPaths_W measurable_fst
  have hfl : Measurable fun p : Paths w => decide (Continuous (stageOfPaths w p).η) := by
    have e : (fun p : Paths w => decide (Continuous (stageOfPaths w p).η)) = fun _ => true :=
      funext fun p => decide_eq_true (continuous_stageOfPaths p).2
    rw [e]
    exact measurable_const
  exact StageLaw.measurable_of_comap (measurable_driveOfPaths.prodMk (hη.prodMk hfl))

/-- Paths that agree with a stage before its lifetime. -/
def AgreeWith (w : Word) (p : Paths w) (a : Stage) : Prop :=
  p.1 = a.life ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
    p.2.1 t = a.W t ∧ (∀ i, p.2.2.1 i t = a.toDrive.left w i t) ∧
      ∀ j, p.2.2.2 j t = a.toDrive.right w j t

/-- The conditions on a stage under which it is read off its paths. -/
def Regular (w : Word) (a : Stage) : Prop :=
  a.toDrive.frozen w ∧ a.generated ∧ a.W 0 = 0 ∧ (∀ i, a.toDrive.left w i 0 = w.xL i) ∧
    ∀ j, a.toDrive.right w j 0 = w.xR j

theorem driveOfPaths_eq {a : Stage} (ha : Regular w a) {p : Paths w} (hp : AgreeWith w p a) :
    driveOfPaths w p = a.toDrive := by
  obtain ⟨hfr, -, h0W, h0L, h0R⟩ := ha
  obtain ⟨hl, hΨt⟩ := hp
  refine drive_ext ?_ ?_ hl
  · show StageLaw.frzPath 0 p.1 p.2.1 = a.W
    rw [hl]
    exact frzPath_of_frozen hfr.1 (fun t ht => (hfr.2.2.2 t ht).1) (fun _ => h0W)
      fun t ht => (hΨt t ht).1
  · funext s i
    cases s
    · show StageLaw.mkV w p.1 p.2.2.1 p.2.2.2 .left i = a.V .left i
      by_cases hi : i < w.left.length
      · simp only [StageLaw.mkV, dif_pos hi]
        rw [hl]
        exact frzPath_of_frozen (hfr.2.1 _ i) (fun t ht => (hfr.2.2.2 t ht).2 _ i)
          (fun _ => h0L ⟨i, hi⟩) fun t ht => (hΨt t ht).2.1 ⟨i, hi⟩
      · simp only [StageLaw.mkV, dif_neg hi]
        have hlen : (w.atSide .left).length ≤ i := by
          simp only [Word.atSide, Side.select, if_true]
          omega
        rw [hfr.2.2.1 _ i hlen]
        rfl
    · show StageLaw.mkV w p.1 p.2.2.1 p.2.2.2 .right i = a.V .right i
      by_cases hi : i < w.right.length
      · simp only [StageLaw.mkV, dif_pos hi]
        rw [hl]
        exact frzPath_of_frozen (hfr.2.1 _ i) (fun t ht => (hfr.2.2.2 t ht).2 _ i)
          (fun _ => h0R ⟨i, hi⟩) fun t ht => (hΨt t ht).2.2 ⟨i, hi⟩
      · simp only [StageLaw.mkV, dif_neg hi]
        have hlen : (w.atSide .right).length ≤ i := by
          simp only [Word.atSide, Side.select, reduceCtorEq, if_false]
          omega
        rw [hfr.2.2.1 _ i hlen]
        rfl

/-- The trace read off the driver of a regular stage is its trace. -/
theorem ctrace_eq {a : Stage} (ha : Regular w a) : StageLaw.ctrace a.toDrive = a.η := by
  obtain ⟨hfr, hgen, h0W, -, -⟩ := ha
  have hdt : (InteractingSLE.LP.drivingTrace (a.life, a.W)).2 =
      fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) a.life).toNNReal :=
    congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq hgen.1 hfr.1.continuousOn h0W
      fun _ _ => rfl)
  unfold StageLaw.ctrace
  rw [hdt, StageLaw.creg_eq (InteractingSLE.Exist.continuous_trace_min hgen.1.2.1)]
  funext t
  exact eta_min hgen t

/-- **A regular stage is the stage of any paths that agree with it before its lifetime.** -/
theorem stageOfPaths_eq {a : Stage} (ha : Regular w a) {p : Paths w} (hp : AgreeWith w p a) :
    stageOfPaths w p = a := by
  have hd := driveOfPaths_eq ha hp
  refine stage_ext hd ?_
  show StageLaw.ctrace (driveOfPaths w p) = a.η
  rw [hd]
  exact ctrace_eq ha

/-! ### The stage of a killed dyadic history -/

open InteractingSLE.LawUnique in
/-- A coordinate path read off a killed dyadic history by limits along lower dyadic times. -/
def histCoord {nL nR : ℕ} (sel : DrivingValue nL nR → ℝ) (γ : HistorySpace nL nR) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun n => sel (γ.2 (lowerDyadic t n))

open InteractingSLE.LawUnique in
theorem measurable_histCoord {nL nR : ℕ} {sel : DrivingValue nL nR → ℝ} (hsel : Measurable sel) :
    Measurable (histCoord sel) := by
  refine measurable_pi_iff.2 fun t => ?_
  unfold histCoord
  refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
  exact hsel.comp ((measurable_pi_apply _).comp measurable_snd)

open InteractingSLE.LawUnique in
/-- The paths of a killed dyadic history. -/
def histPaths (w : Word) (γ : HistorySpace w.left.length w.right.length) : Paths w :=
  (γ.1, histCoord (fun v => v.1) γ, (fun i => histCoord (fun v => v.2.1 i) γ),
    fun j => histCoord (fun v => v.2.2 j) γ)

open InteractingSLE.LawUnique in
theorem measurable_histPaths : Measurable (histPaths w) := by
  refine measurable_fst.prodMk ((measurable_histCoord measurable_fst).prodMk
    ((measurable_pi_iff.2 fun i => measurable_histCoord ?_).prodMk
      (measurable_pi_iff.2 fun j => measurable_histCoord ?_)))
  · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)

open InteractingSLE.LawUnique in
/-- **The stage of a killed dyadic history.** -/
def stageOfHist (w : Word) (γ : HistorySpace w.left.length w.right.length) : Stage :=
  stageOfPaths w (histPaths w γ)

theorem measurable_stageOfHist : Measurable (stageOfHist w) :=
  measurable_stageOfPaths.comp measurable_histPaths

/-- The killed history of one stage. -/
def stageHist (w : Word) (a : Stage) :
    InteractingSLE.LawUnique.HistorySpace w.left.length w.right.length :=
  InteractingSLE.LawUnique.killedHistory (fun t (b : Stage) => b.W t)
    (fun i t (b : Stage) => b.toDrive.left w i t) (fun j t (b : Stage) => b.toDrive.right w j t)
    (fun b : Stage => b.life) a

open InteractingSLE.LawUnique in
theorem histCoord_eq {nL nR : ℕ} {sel : DrivingValue nL nR → ℝ} {γ : HistorySpace nL nR}
    {f : ℝ≥0 → ℝ} {t : ℝ≥0} (hf : ContinuousAt f t)
    (hγ : ∀ n, sel (γ.2 (lowerDyadic t n)) = f (dyadicTime (lowerDyadic t n))) :
    histCoord sel γ t = f t := by
  unfold histCoord
  rw [funext hγ]
  exact (hf.tendsto.comp (tendsto_dyadicTime_lowerDyadic t)).limUnder_eq

theorem agreeWith_stageHist {a : Stage} (ha : Regular w a) :
    AgreeWith w (histPaths w (stageHist w a)) a := by
  have hopen : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < a.life} :=
    isOpen_lt ENNReal.continuous_coe continuous_const
  refine ⟨rfl, fun t ht => ?_⟩
  have hlt : ∀ n, ((InteractingSLE.LawUnique.dyadicTime
      (InteractingSLE.LawUnique.lowerDyadic t n) : ℝ≥0) : ℝ≥0∞) < a.life := fun n =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (InteractingSLE.LawUnique.dyadicTime_lowerDyadic_le t n)) ht
  have hnhds : {s : ℝ≥0 | (s : ℝ≥0∞) < a.life} ∈ 𝓝 t := hopen.mem_nhds ht
  refine ⟨histCoord_eq (ha.1.1.continuousAt) fun n => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [stageHist, InteractingSLE.LawUnique.killedHistory, if_pos (hlt n)]
  · simp only [histPaths, Drive.left]
    refine histCoord_eq ((ha.1.2.1 .left i.val).continuousAt) fun n => ?_
    simp only [stageHist, InteractingSLE.LawUnique.killedHistory, if_pos (hlt n), Drive.left]
  · simp only [histPaths, Drive.right]
    refine histCoord_eq ((ha.1.2.1 .right j.val).continuousAt) fun n => ?_
    simp only [stageHist, InteractingSLE.LawUnique.killedHistory, if_pos (hlt n), Drive.right]

/-- **A regular stage is the stage of its killed history.** -/
theorem stageOfHist_stageHist {a : Stage} (ha : Regular w a) : stageOfHist w (stageHist w a) = a :=
  stageOfPaths_eq ha (agreeWith_stageHist ha)

/-! ### Uniqueness of the stage law -/

theorem measurable_toDrive : Measurable fun a : Stage => a.toDrive :=
  measurable_fst.comp (comap_measurable (m := inferInstance)
    fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)))

theorem measurable_driveObs : Measurable fun a : Drive =>
    (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) :=
  comap_measurable _

theorem measurable_drive_W_at (t : ℝ≥0) : Measurable fun a : Drive => a.W t :=
  (measurable_pi_apply t).comp (measurable_fst.comp measurable_driveObs)

theorem measurable_drive_V_at (s : Side) (i : ℕ) (t : ℝ≥0) :
    Measurable fun a : Drive => a.V s i t := by
  have hV : Measurable fun a : Drive => a.V := measurable_fst.comp (measurable_snd.comp measurable_driveObs)
  exact measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_pi_iff.1 hV s) i) t

theorem measurable_drive_life : Measurable fun a : Drive => a.life :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_driveObs))

/-- The killed driving of a measurable map to drives is measurable. -/
theorem isMeasurableKilledDriving_of {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Drive}
    (hX : Measurable X) :
    InteractingSLE.IsMeasurableKilledDriving (fun t ω => (X ω).W t)
      (fun i t ω => (X ω).left w i t) (fun j t ω => (X ω).right w j t) (fun ω => (X ω).life) := by
  intro r A hA
  have h1 : MeasurableSet {ω | (r : ℝ≥0∞) < (X ω).life} :=
    measurableSet_lt measurable_const (measurable_drive_life.comp hX)
  have h2 : Measurable fun ω => ((X ω).W r, (fun i => (X ω).left w i r),
      fun j => (X ω).right w j r) :=
    ((measurable_drive_W_at r).comp hX).prodMk
      ((measurable_pi_iff.2 fun i => (measurable_drive_V_at _ _ r).comp hX).prodMk
        (measurable_pi_iff.2 fun j => (measurable_drive_V_at _ _ r).comp hX))
  exact h1.inter (h2 hA)

/-- A stage law of an ordered word is the image of the law of the killed history. -/
theorem isStageLaw_eq_map {k : ℝ} {μ : Measure Stage} (hμ : IsStageLaw k w μ) :
    ∃ (e : Experiment) (X : e.space → Stage) (F : Filtration ℝ≥0 e.sigma) (B : ℝ≥0 → e.space → ℝ),
      IsProbabilityMeasure e.law ∧ Measurable X ∧
      InteractingSLE.IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR e.law F
        (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
        (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) ∧
      μ = (e.law.map (fun ω => stageHist w (X ω))).map (stageOfHist w) := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hP, hE⟩, hae⟩, -, rfl⟩ := hμ
  refine ⟨e, X, F, B, hP, hXm, hE, ?_⟩
  have hH : Measurable fun ω => stageHist w (X ω) :=
    InteractingSLE.LawUnique.measurable_killedHistory
      (isMeasurableKilledDriving_of (measurable_toDrive.comp hXm))
  rw [Measure.map_map measurable_stageOfHist hH]
  refine Measure.map_congr ?_
  filter_upwards [hae, hE.2.2.2.2] with ω hω hp
  exact (stageOfHist_stageHist ⟨hω.1, hω.2, hp.1, hp.2.1, hp.2.2.1⟩).symm

/-- **The stage law of an ordered word is unique** (IG I, Theorem 2.2, uniqueness in law). -/
theorem isStageLaw_unique {k : ℝ} (hk : 0 < k) (hw : w.ordered) {μ ν : Measure Stage}
    (hμ : IsStageLaw k w μ) (hν : IsStageLaw k w ν) : μ = ν := by
  obtain ⟨e₁, X₁, F₁, B₁, hP₁, hX₁, hE₁, rfl⟩ := isStageLaw_eq_map hμ
  obtain ⟨e₂, X₂, F₂, B₂, hP₂, hX₂, hE₂, rfl⟩ := isStageLaw_eq_map hν
  congr 1
  exact InteractingSLE.LawUnique.map_killedHistory_eq
    (InteractingSLE.Sec4.killedStateLawUnique_of_isOrderedForceWord hk w.ρL w.ρR hw) hE₁
    (isMeasurableKilledDriving_of (measurable_toDrive.comp hX₁)) hE₂
    (isMeasurableKilledDriving_of (measurable_toDrive.comp hX₂))

theorem existsUnique_isStageLaw {k : ℝ} (hk : 0 < k) (hw : w.ordered) :
    ∃! ν, IsStageLaw k w ν := by
  obtain ⟨μ, hμ⟩ := StageLaw.exists_isStageLaw hk hw
  exact ⟨μ, hμ, fun ν hν => isStageLaw_unique hk hw hν hμ⟩

end IGBlueprint.Lib.N2_3

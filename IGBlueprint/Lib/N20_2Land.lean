import IGBlueprint.Lib.N20_2Stop
import IGBlueprint.Lib.N2_5Stage
import IGBlueprint.Lib.N1_3M3

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-! # Node 20.2: the landing event of killed histories

Lemma overshoot (node 2.4, clause 3) says that for `ρ ≤ q/2 - 4` the chordal trace of the
one-point word `.one .right x ρ` is at the force point `x` at the first contact of the force
process with the driver. To read it through a window stopped at a rule `R`
(`N20_2Stop.ae_killedHistory_mem_of_stop`), it is stated here as an event of killed histories:
* `firstZero f`: the first zero of a path, measurable in a continuous parameter
  (`measurable_firstZero`);
* `LandSet w x`: if the first zero of the gap of the stage read off the history comes before its
  lifetime, the trace there is `x` (`measurableSet_landSet`);
* `ae_histKillAt_mem_landSet`: under the stage law, the history killed at any rule lies in
  `LandSet`. -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint InteractingSLE InteractingSLE.LawUnique

/-! ### The first zero of a continuous path -/

/-- The first zero of a path (`0` if there is none). -/
def firstZero (f : ℝ≥0 → ℝ) : ℝ≥0 := sInf {t | f t = 0}

theorem firstZero_mem {f : ℝ≥0 → ℝ} (hf : Continuous f) (h : ∃ t, f t = 0) :
    f (firstZero f) = 0 :=
  (isClosed_eq hf continuous_const).csInf_mem h (OrderBot.bddBelow _)

theorem ne_zero_of_lt_firstZero {f : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : t < firstZero f) : f t ≠ 0 :=
  fun h => not_le.2 ht (csInf_le (OrderBot.bddBelow _) h)

/-- A zero on `[0, s]` of a continuous parameterised path is detected on a countable dense set. -/
theorem measurableSet_exists_zero_le {α : Type*} [MeasurableSpace α] {g : α → ℝ≥0 → ℝ}
    (hc : ∀ a, Continuous (g a)) (hm : ∀ t, Measurable fun a => g a t) (s : ℝ≥0) :
    MeasurableSet {a | ∃ t ≤ s, g a t = 0} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ≥0) s)
  have e : {a | ∃ t ≤ s, g a t = 0} =
      ⋂ n : ℕ, ⋃ d ∈ D, {a | |g a (d : ℝ≥0)| < 1 / ((n : ℝ) + 1)} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, hts, ht⟩ n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hU : IsOpen {u : Icc (0 : ℝ≥0) s | |g a u| < 1 / ((n : ℝ) + 1)} :=
        isOpen_lt ((hc a).abs.comp continuous_subtype_val) continuous_const
      obtain ⟨d, hdU, hdD⟩ := hDd.exists_mem_open hU
        ⟨⟨t, zero_le, hts⟩, by simp only [mem_ofPred_eq, ht, abs_zero, hpos]⟩
      exact ⟨d, hdU, hdD⟩
    · intro h
      choose d hdD hd using h
      obtain ⟨t, ht, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).tendsto_subseq
        (x := fun n => ((d n : Icc (0 : ℝ≥0) s) : ℝ≥0)) fun n => (d n).2
      refine ⟨t, ht.2, ?_⟩
      have h1 : Tendsto (fun n => |g a ((d (φ n) : Icc (0 : ℝ≥0) s) : ℝ≥0)|) atTop
          (𝓝 |g a t|) := ((hc a).abs.tendsto t).comp hlim
      have h2 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      have h3 : |g a t| ≤ 0 :=
        le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => (hd (φ n)).le)
      exact abs_nonpos_iff.1 h3
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.biUnion hDc.to_subtype ?_
  · intro d _
    exact measurableSet_lt ((hm d).abs) measurable_const

theorem measurable_firstZero {α : Type*} [MeasurableSpace α] {g : α → ℝ≥0 → ℝ}
    (hc : ∀ a, Continuous (g a)) (hm : ∀ t, Measurable fun a => g a t) :
    Measurable fun a => firstZero (g a) := by
  refine measurable_of_Iic fun s => ?_
  have hnone : MeasurableSet {a | ¬ ∃ t, g a t = 0} := by
    have e : {a | ¬ ∃ t, g a t = 0} = ⋂ m : ℕ, {a | ∃ t ≤ (m : ℝ≥0), g a t = 0}ᶜ := by
      ext a
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, not_exists, not_and]
      constructor
      · exact fun h m t _ => h t
      · intro h t
        obtain ⟨m, hm⟩ := exists_nat_ge t
        exact h m t hm
    rw [e]
    exact MeasurableSet.iInter fun m => (measurableSet_exists_zero_le hc hm _).compl
  have e : (fun a => firstZero (g a)) ⁻¹' Iic s =
      {a | ¬ ∃ t, g a t = 0} ∪ {a | ∃ t ≤ s, g a t = 0} := by
    ext a
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq]
    constructor
    · intro h
      by_cases hz : ∃ t, g a t = 0
      · exact Or.inr ⟨firstZero (g a), h, firstZero_mem (hc a) hz⟩
      · exact Or.inl hz
    · rintro (h | ⟨t, hts, ht⟩)
      · have : {t | g a t = 0} = ∅ := eq_empty_iff_forall_notMem.2 fun t ht => h ⟨t, ht⟩
        simp only [firstZero, this, NNReal.sInf_empty, zero_le]
      · exact (csInf_le (OrderBot.bddBelow {t : ℝ≥0 | g a t = 0})
          (show t ∈ {t : ℝ≥0 | g a t = 0} from ht)).trans hts
  rw [e]
  exact hnone.union (measurableSet_exists_zero_le hc hm s)

/-! ### The landing event -/

/-- The gap of the first right force point of a stage. -/
def stageGapR (b : Stage) (t : ℝ≥0) : ℝ := b.V .right 0 t - b.W t

/-- The gap of the stage read off a history. -/
def histGap (w : Word) (γ : HistorySpace w.left.length w.right.length) : ℝ≥0 → ℝ :=
  stageGapR (N2_3.stageOfHist w γ)

/-- The first zero of the gap of the stage read off a history. -/
def landTime (w : Word) (γ : HistorySpace w.left.length w.right.length) : ℝ≥0 :=
  firstZero (histGap w γ)

/-- **The landing event**: if the first zero of the gap of the stage read off the history comes
before its lifetime, the trace is at `x` there. -/
def LandSet (w : Word) (x : ℂ) : Set (HistorySpace w.left.length w.right.length) :=
  {γ | ((landTime w γ : ℝ≥0) : ℝ≥0∞) < γ.1 → histGap w γ (landTime w γ) = 0 →
    (N2_3.stageOfHist w γ).η (landTime w γ) = x}

section Meas

variable {w : Word}

theorem measurable_stageOfHist_toDrive :
    Measurable fun γ : HistorySpace w.left.length w.right.length =>
      (N2_3.stageOfHist w γ).toDrive :=
  N2_3.measurable_toDrive.comp N2_3.measurable_stageOfHist

theorem continuous_histGap (γ : HistorySpace w.left.length w.right.length) :
    Continuous (histGap w γ) :=
  ((N2_3.continuous_stageOfPaths _).1.2 .right 0).sub (N2_3.continuous_stageOfPaths _).1.1

theorem measurable_histGap_apply (t : ℝ≥0) :
    Measurable fun γ : HistorySpace w.left.length w.right.length => histGap w γ t :=
  ((N2_3.measurable_drive_V_at .right 0 t).comp measurable_stageOfHist_toDrive).sub
    ((N2_3.measurable_drive_W_at t).comp measurable_stageOfHist_toDrive)

theorem measurable_landTime :
    Measurable fun γ : HistorySpace w.left.length w.right.length => landTime w γ :=
  measurable_firstZero continuous_histGap measurable_histGap_apply

theorem measurable_histGap_landTime :
    Measurable fun γ : HistorySpace w.left.length w.right.length => histGap w γ (landTime w γ) := by
  have hG : Measurable (Function.uncurry fun (t : ℝ≥0)
      (γ : HistorySpace w.left.length w.right.length) => histGap w γ t) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ≥0) (γ : HistorySpace w.left.length w.right.length) => histGap w γ t)
      (fun γ => continuous_histGap γ) measurable_histGap_apply
  have h := hG.comp (measurable_landTime.prodMk measurable_id)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id] using h

theorem measurable_eta_landTime :
    Measurable fun γ : HistorySpace w.left.length w.right.length =>
      (N2_3.stageOfHist w γ).η (landTime w γ) := by
  have hηm : ∀ t : ℝ≥0, Measurable fun γ : HistorySpace w.left.length w.right.length =>
      (N2_3.stageOfHist w γ).η t := fun t =>
    (measurable_pi_apply t).comp (N2_5.measurable_stage_obs.1.comp N2_3.measurable_stageOfHist)
  have hE : Measurable (Function.uncurry fun (t : ℝ≥0)
      (γ : HistorySpace w.left.length w.right.length) => (N2_3.stageOfHist w γ).η t) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ≥0) (γ : HistorySpace w.left.length w.right.length) =>
        (N2_3.stageOfHist w γ).η t)
      (fun γ => (N2_3.continuous_stageOfPaths _).2) hηm
  have h := hE.comp (measurable_landTime.prodMk measurable_id)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id] using h

theorem measurableSet_landSet (x : ℂ) : MeasurableSet (LandSet w x) := by
  have h1 : MeasurableSet {γ : HistorySpace w.left.length w.right.length |
      ((landTime w γ : ℝ≥0) : ℝ≥0∞) < γ.1} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_landTime) measurable_fst
  have h2 : MeasurableSet {γ : HistorySpace w.left.length w.right.length |
      histGap w γ (landTime w γ) = 0} :=
    measurableSet_eq_fun measurable_histGap_landTime measurable_const
  have h3 : MeasurableSet {γ : HistorySpace w.left.length w.right.length |
      (N2_3.stageOfHist w γ).η (landTime w γ) = x} :=
    measurableSet_eq_fun measurable_eta_landTime measurable_const
  exact h1.compl.union (h2.compl.union h3) |>.congr (by
    ext γ
    simp only [LandSet, mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto)

end Meas

/-! ### The stage of a history killed at a rule -/

section Agree

variable {w : Word}

theorem frzPath_eq_of_lt {x₀ : ℝ} {T : ℝ≥0∞} {f h : ℝ≥0 → ℝ} (hh : Continuous h) (h0 : h 0 = x₀)
    (hfh : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → f t = h t) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < T) :
    StageLaw.frzPath x₀ T f t = h t := by
  rcases eq_or_ne T ⊤ with hT | hT
  · subst hT
    rw [N2_3.frzPath_of_frozen hh (fun s hs => absurd hs (not_le.2 ENNReal.coe_lt_top))
      (fun h' => absurd h' ENNReal.top_ne_zero) hfh]
  · lift T to ℝ≥0 using hT
    have hg : Continuous fun s : ℝ≥0 => h (min s T) := hh.comp (continuous_id.min continuous_const)
    have e := N2_3.frzPath_of_frozen (x₀ := x₀) (T := (T : ℝ≥0∞)) (f := f) hg
      (fun s hs => by
        rw [ENNReal.toNNReal_coe, min_eq_right (ENNReal.coe_le_coe.1 hs), min_self])
      (fun _ => by rw [min_eq_left zero_le, h0])
      (fun s hs => by rw [hfh s hs, min_eq_left (ENNReal.coe_lt_coe.1 hs).le])
    rw [e]
    show h (min t T) = h t
    rw [min_eq_left (ENNReal.coe_lt_coe.1 ht).le]

variable {R : HistorySpace w.left.length w.right.length → ℝ≥0∞} {a : Stage}

theorem histCoord_histKillAt {sel : DrivingValue w.left.length w.right.length → ℝ}
    {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hval : ∀ p : ℕ × ℕ, (dyadicTime p : ℝ≥0∞) < a.life →
      sel (a.W (dyadicTime p), (fun i => a.toDrive.left w i (dyadicTime p)),
        fun j => a.toDrive.right w j (dyadicTime p)) = g (dyadicTime p))
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < min (R (N2_3.stageHist w a)) a.life) :
    N2_3.histCoord sel (histKillAt R (N2_3.stageHist w a)) t = g t := by
  refine N2_3.histCoord_eq hg.continuousAt fun n => ?_
  have hd : ((dyadicTime (lowerDyadic t n) : ℝ≥0) : ℝ≥0∞) < min (R (N2_3.stageHist w a)) a.life :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (dyadicTime_lowerDyadic_le t n)) ht
  have hd' := hd.trans_le (min_le_right _ _)
  simp only [histKillAt, N2_3.stageHist, killedHistory]
  rw [if_pos (by simpa only [N2_3.stageHist, killedHistory] using hd), if_pos hd']
  exact hval _ hd'

/-- The stage read off the history of `a` killed at `R`. -/
abbrev killStage (w : Word) (R : HistorySpace w.left.length w.right.length → ℝ≥0∞) (a : Stage) :
    Stage :=
  N2_3.stageOfHist w (histKillAt R (N2_3.stageHist w a))

theorem killStage_W (ha : N2_3.Regular w a) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < min (R (N2_3.stageHist w a)) a.life) : (killStage w R a).W t = a.W t := by
  show StageLaw.frzPath 0 (min (R (N2_3.stageHist w a)) a.life)
    (N2_3.histCoord (fun v => v.1) (histKillAt R (N2_3.stageHist w a))) t = a.W t
  exact frzPath_eq_of_lt ha.1.1 ha.2.2.1
    (fun s hs => histCoord_histKillAt ha.1.1 (fun p _ => rfl) hs) ht

theorem killStage_V (ha : N2_3.Regular w a) (h0 : 0 < w.right.length) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < min (R (N2_3.stageHist w a)) a.life) :
    (killStage w R a).V .right 0 t = a.V .right 0 t := by
  show StageLaw.mkV w (min (R (N2_3.stageHist w a)) a.life)
    (fun i => N2_3.histCoord (fun v => v.2.1 i) (histKillAt R (N2_3.stageHist w a)))
    (fun j => N2_3.histCoord (fun v => v.2.2 j) (histKillAt R (N2_3.stageHist w a))) .right 0 t =
      a.V .right 0 t
  simp only [StageLaw.mkV, dif_pos h0]
  exact frzPath_eq_of_lt (ha.1.2.1 .right 0) (ha.2.2.2.2 ⟨0, h0⟩)
    (fun s hs => histCoord_histKillAt (ha.1.2.1 .right 0) (fun p _ => rfl) hs) ht

theorem killStage_eta (ha : N2_3.Regular w a) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ min (R (N2_3.stageHist w a)) a.life) :
    (killStage w R a).η t = a.η t := by
  set T := min (R (N2_3.stageHist w a)) a.life with hT
  have hgen := ha.2.1
  have hη : IsGeneratingTrace a.W T a.η :=
    ⟨hgen.1.1, hgen.1.2.1.mono fun _ (hs : _ ≤ T) => le_trans hs (min_le_right _ _),
      fun s hs => hgen.1.2.2 s (lt_of_lt_of_le hs (min_le_right _ _))⟩
  have hdt : (LP.drivingTrace (T, (killStage w R a).W)).2 =
      fun s : ℝ≥0 => a.η (min (s : ℝ≥0∞) T).toNNReal :=
    congrArg Prod.snd (LP.drivingTrace_eq hη ha.1.1.continuousOn ha.2.2.1
      fun s hs => killStage_W ha hs)
  show StageLaw.creg (LP.drivingTrace (T, (killStage w R a).W)).2 t = a.η t
  rw [hdt, StageLaw.creg_eq (Exist.continuous_trace_min hη.2.1)]
  show a.η (min (t : ℝ≥0∞) T).toNNReal = a.η t
  rw [min_eq_left ht, ENNReal.toNNReal_coe]

end Agree

/-! ### Landing on the killed history -/

section Landing

variable {w : Word} {R : HistorySpace w.left.length w.right.length → ℝ≥0∞} {a : Stage}

/-- If the tip at the first contact is `x`, the same is true in every history that
retains that contact. -/
theorem histKillAt_mem_landSet (ha : N2_3.Regular w a) (h0 : 0 < w.right.length) {x : ℝ}
    (hland : ∀ t, a.toDrive.contact .right 0 t → a.η t = (x : ℂ)) :
    histKillAt R (N2_3.stageHist w a) ∈ LandSet w x := by
  show _ → _ → _
  intro hlt hz
  set τ := landTime w (histKillAt R (N2_3.stageHist w a)) with hτ
  have hT : (τ : ℝ≥0∞) < min (R (N2_3.stageHist w a)) a.life := hlt
  have hgz : a.V .right 0 τ = a.W τ := by
    have h : (killStage w R a).V .right 0 τ - (killStage w R a).W τ = 0 := hz
    rw [killStage_V ha h0 hT, killStage_W ha hT] at h
    linarith
  have hne : ∀ v < τ, a.V .right 0 v ≠ a.W v := by
    intro v hv h
    have hvT : (v : ℝ≥0∞) < min (R (N2_3.stageHist w a)) a.life :=
      lt_trans (ENNReal.coe_lt_coe.2 hv) hT
    apply ne_zero_of_lt_firstZero hv
    show (killStage w R a).V .right 0 v - (killStage w R a).W v = 0
    rw [killStage_V ha h0 hvT, killStage_W ha hvT, h, sub_self]
  have hc : a.toDrive.contact .right 0 τ := ⟨(hT.trans_le (min_le_right _ _)).le, hgz, hne⟩
  show (killStage w R a).η τ = x
  rw [killStage_eta ha hT.le]
  exact hland τ hc

end Landing

/-- The one-mark landing input used by the radial windows, expressed at the first contact. -/
def RightLanding (q ρ : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ᵐ a ∂stageLaw q (Word.one .right x ρ),
    ∀ t, a.toDrive.contact .right 0 t → a.η t = (x : ℂ)

/-- Reading a chordal first contact on a measurably killed history. -/
theorem ae_histKillAt_mem_landSet {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hland : RightLanding q ρ)
    {R : HistorySpace (Word.one .right x ρ).left.length (Word.one .right x ρ).right.length → ℝ≥0∞}
    (hRm : Measurable R) :
    ∀ᵐ a ∂stageLaw q (Word.one .right x ρ),
      histKillAt R (N2_3.stageHist (Word.one .right x ρ) a) ∈ LandSet (Word.one .right x ρ) x := by
  have hwo := N1_3.ordered_right hx.le ρ
  have h0 : 0 < (Word.one .right x ρ).right.length := by
    show 0 < 1
    exact Nat.one_pos
  have hcontact := hland x hx
  have hμ : IsStageLaw q (Word.one .right x ρ) (stageLaw q (Word.one .right x ρ)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hq hwo)
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hP, hE⟩, hae⟩, -, hmap⟩ := hμ
  have hSt : Measurable (N2_3.stageHist (Word.one .right x ρ)) :=
    measurable_killedHistory (N2_3.isMeasurableKilledDriving_of N2_3.measurable_toDrive)
  have hQ : MeasurableSet {a : Stage | histKillAt R (N2_3.stageHist (Word.one .right x ρ) a) ∈
      LandSet (Word.one .right x ρ) x} :=
    (measurable_histKillAt hRm).comp hSt (measurableSet_landSet _)
  rw [← hmap] at hcontact ⊢
  rw [ae_map_iff hXm.aemeasurable hQ]
  have hcontact' := ae_of_ae_map hXm.aemeasurable hcontact
  filter_upwards [hae, hE.2.2.2.2, hcontact'] with ω hω hp htip
  have hreg : N2_3.Regular (Word.one .right x ρ) (X ω) := ⟨hω.1, hω.2, hp.1, hp.2.1, hp.2.2.1⟩
  exact histKillAt_mem_landSet hreg h0 htip

/-! ### Landing in a stopped evolution -/

/-- **Lemma overshoot in a stopped evolution.** For `ρ ≤ q/2 - 4`, the history of a stopped
evolution of `.one .right x ρ` whose stop is a measurable Galmarino rule of its history lies in
`LandSet` almost surely. -/
theorem ae_landSet_of_stop {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (hland : RightLanding q ρ)
    {R : HistorySpace (Word.one .right x ρ).left.length (Word.one .right x ρ).right.length → ℝ≥0∞}
    (hRm : Measurable R) (hRg : Restart.StoppedExtendWF.IsHistGalmarino R)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (Word.one .right x ρ).left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin (Word.one .right x ρ).right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {V : Ω → ℝ≥0∞}
    (hE : Sec2.IsSLEEvolutionUpTo q (Word.one .right x ρ).xL (Word.one .right x ρ).xR
      (Word.one .right x ρ).ρL (Word.one .right x ρ).ρR P 𝓕 W VL VR B V)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : ℝ≥0∞) = V ω →
      ContinuousOn (fun t => (W t ω, fun i => VL i t ω, fun j => VR j t ω)) (Iic T))
    (hV : ∀ᵐ ω ∂P, V ω = R (killedHistory W VL VR V ω)) :
    ∀ᵐ ω ∂P, killedHistory W VL VR V ω ∈ LandSet (Word.one .right x ρ) x := by
  have hwo := N1_3.ordered_right hx.le ρ
  exact ae_killedHistory_mem_of_stop hq hwo hRm hRg (measurableSet_landSet _)
    (fun hE₀ => ae_stopRuleHist_of_stageLaw hq hwo hRm (measurableSet_landSet _)
      (ae_histKillAt_mem_landSet hq hx hland hRm) hE₀) hE hc hV

/-- **Reading the landing event on a path.** If the killed history of a path lies in `LandSet`,
the paths extend continuously, and the force process first meets the driver at `τ` before the
stop, then every generating trace of the driver is at `x` at time `τ`. -/
theorem trace_eq_of_mem_landSet {w : Word} (h0 : 0 < w.right.length) {x : ℝ} {Ω : Type*}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {V : Ω → ℝ≥0∞} {ω : Ω}
    (hmem : killedHistory W VL VR V ω ∈ LandSet w x)
    {gW gV : ℝ≥0 → ℝ} (hgW : Continuous gW) (hgV : Continuous gV) (hgW0 : gW 0 = 0)
    (hgV0 : gV 0 = w.xR ⟨0, h0⟩) (hWg : ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω → W t ω = gW t)
    (hVg : ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω → VR ⟨0, h0⟩ t ω = gV t)
    {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace gW (V ω) η) {τ : ℝ≥0} (hτ : (τ : ℝ≥0∞) < V ω)
    (hz : gV τ = gW τ) (hne : ∀ v < τ, gV v ≠ gW v) : η τ = x := by
  set γ := killedHistory W VL VR V ω with hγ
  set b := N2_3.stageOfHist w γ with hb
  have hcoord : ∀ {sel : DrivingValue w.left.length w.right.length → ℝ} {g : ℝ≥0 → ℝ},
      Continuous g → (∀ p : ℕ × ℕ, (dyadicTime p : ℝ≥0∞) < V ω →
        sel (W (dyadicTime p) ω, (fun i => VL i (dyadicTime p) ω), fun j => VR j (dyadicTime p) ω) =
          g (dyadicTime p)) →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω → N2_3.histCoord sel γ t = g t := by
    intro sel g hg hval t ht
    refine N2_3.histCoord_eq hg.continuousAt fun n => ?_
    have hd : ((dyadicTime (lowerDyadic t n) : ℝ≥0) : ℝ≥0∞) < V ω :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (dyadicTime_lowerDyadic_le t n)) ht
    simp only [hγ, killedHistory]
    rw [if_pos hd]
    exact hval _ hd
  have hbW : ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω → b.W t = gW t := fun t ht =>
    frzPath_eq_of_lt hgW hgW0 (hcoord hgW fun p hp => hWg _ hp) ht
  have hbV : ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω → b.V .right 0 t = gV t := by
    intro t ht
    show StageLaw.mkV w (V ω) (fun i => N2_3.histCoord (fun v => v.2.1 i) γ)
      (fun j => N2_3.histCoord (fun v => v.2.2 j) γ) .right 0 t = gV t
    simp only [StageLaw.mkV, dif_pos h0]
    exact frzPath_eq_of_lt hgV hgV0 (hcoord hgV fun p hp => hVg _ hp) ht
  have hgap0 : histGap w γ τ = 0 := by
    show b.V .right 0 τ - b.W τ = 0
    rw [hbV τ hτ, hbW τ hτ, hz, sub_self]
  have hlt : landTime w γ = τ := by
    refine le_antisymm (csInf_le (OrderBot.bddBelow _) hgap0) (le_csInf ⟨τ, hgap0⟩ ?_)
    intro s hs
    by_contra hsτ'
    have hsτ : s < τ := not_le.1 hsτ'
    have hsV : (s : ℝ≥0∞) < V ω := lt_trans (ENNReal.coe_lt_coe.2 hsτ) hτ
    have h : b.V .right 0 s - b.W s = 0 := hs
    rw [hbV s hsV, hbW s hsV] at h
    exact hne s hsτ (by linarith)
  have hland := hmem (by rw [hlt]; exact hτ) (by rw [hlt]; exact hgap0)
  rw [hlt] at hland
  have hdt : (LP.drivingTrace (V ω, b.W)).2 = fun s : ℝ≥0 => η (min (s : ℝ≥0∞) (V ω)).toNNReal :=
    congrArg Prod.snd (LP.drivingTrace_eq hη hgW.continuousOn hgW0 fun s hs => hbW s hs)
  have hbη : b.η τ = η τ := by
    show StageLaw.creg (LP.drivingTrace (V ω, b.W)).2 τ = η τ
    rw [hdt, StageLaw.creg_eq (Exist.continuous_trace_min hη.2.1)]
    show η (min (τ : ℝ≥0∞) (V ω)).toNNReal = η τ
    rw [min_eq_left hτ.le, ENNReal.toNNReal_coe]
  rw [← hbη]
  exact hland

end IGBlueprint.Lib.N20_2

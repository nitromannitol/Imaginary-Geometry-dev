import IGBlueprint.Lib.N78_KmvStp
import IGBlueprint.Lib.N78_KmvStg
import IGBlueprint.Lib.N59_1FinTrkSpl
import IGBlueprint.Lib.N6_5InitialCouple

/-!
# Node 78.1, `StopStep`: the stops of a prefix stop

`headOf S c`: the cut of `c` when `S` stops, else `c`. `stops_head`: in a coupling whose stages live for ever, the hitting time of a valid prefix stop
gives stops of the driving filtration, as `N78_Kmv.stops_with` does for a closed set. The start may lie in `S.hits`; then the stop is the time zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxu

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 CurveBorel PathMeasurable N4_1 N4_1Hit N4_1Cut N78_Kmn
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.StrongMarkov (GoodSt hitE hitEv)

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The cut of the curve where the rule stops, else the whole curve. -/
def headOf (S : PrefixStop) (c : Curve) : Curve := if c ∈ S.hits then S.cut c else c

theorem head_meas {S : PrefixStop} (hS : S.Valid) : Measurable (headOf S) := Measurable.ite hS.1 hS.2.1 measurable_id

/-- The head is a prefix. -/
theorem head_prefix {S : PrefixStop} (hS : S.Valid) (c : Curve) : (headOf S c).Prefix c := by
  unfold headOf
  split_ifs with h
  · exact (hS.2.2 c h).1
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, StrongMarkov.part_zero_one' c⟩

section Stage

variable {w : Word} {a : Stage} {T : ℝ≥0}

/-- The path of the stopped stage is the segment. -/
theorem stop_seg (hF : Facts w a) (hT : (T : ℝ≥0∞) < a.life) : (RootData.stopped a T).path = a.segment T := by
  have hl : (RootData.stopped a T).life = T := rfl
  rcases eq_or_ne T 0 with rfl | h0
  · unfold Stage.path Stage.segment
    refine N6_3.ofFun_congr fun u _ => ?_
    have e : ∀ s : ℝ≥0, (RootData.stopped a 0).η s = a.η 0 := fun s => by
      show a.η (min 0 s) = a.η 0
      rw [min_eq_left (zero_le (a := s))]
    unfold Stage.fromTime Stage.endPoint
    split_ifs with h1 h2
    · rw [e]; simp
    · rw [hl] at h2; exact absurd h2 ENNReal.coe_ne_top
    · rw [e]; simp
  · have h := N59_1Fin.path_seg (N78_Kmv.stop_reg' hF hT) (by rw [hl]; exact ENNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)) (by rw [hl]; exact ENNReal.coe_lt_top)
    rw [h, hl, ENNReal.toNNReal_coe, N42_1Fin.segment_stopped]

variable {S : PrefixStop} (hS : S.Valid) (ha : a ∈ GoodSt)
include hS ha

/-- Where the rule stops at a finite time, the segment up to this time is the head. -/
theorem seg_head (hT : hitE S a = T) : a.segment T = headOf S a.path := by
  have hg := ha.1
  have hl := ha.2.1
  have hhit : a.segment T ∈ S.hits := (StrongMarkov.hitE_le_iff hS ha T).1 hT.le
  obtain ⟨hp, hcut⟩ := StrongMarkov.cut_segment hS hg hl hhit
  unfold headOf
  rw [ite_eq_left hp]
  by_cases hlive : a.path ∈ S.live
  · have h := StrongMarkov.segment_hitE hS ha hlive
    rwa [hT, ENNReal.toNNReal_coe] at h
  · have e : S.cut a.path = a.path := by
      by_contra h
      exact hlive ⟨hp, h⟩
    rw [e]
    have h1 := (hS.2.2 _ hhit).1
    rw [← hcut, e, StrongMarkov.segment_eq_part hg hl] at h1
    have h2 := StrongMarkov.le_of_prefix_part (StrongMarkov.Lc_path_pos hg hl) ⟨zero_le_one, le_rfl⟩ (StrongMarkov.cl_mem a T)
      (by rw [StrongMarkov.part_zero_one']; exact h1)
    rw [StrongMarkov.segment_eq_part hg hl, le_antisymm (StrongMarkov.cl_mem a T).2 h2, StrongMarkov.part_zero_one']

/-- Where the rule never stops at a finite time, the head is the whole path. -/
theorem head_whole (hT : hitE S a = ⊤) : headOf S a.path = a.path := by
  unfold headOf
  split_ifs with hp
  · by_contra h
    exact (StrongMarkov.hitE_lt_top hS ha ⟨hp, h⟩).ne hT
  · rfl

end Stage

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- An event of the past of the stage is an event of the driving filtration. -/
theorem past_pull (r : RecordedDrive w X) {t : ℝ≥0} {D : Set Stage} (hD : StageMarkov.PastMeasurable w t D) :
    MeasurableSet[InteractingSLE.killedDrivingFiltration r t] (X ⁻¹' D) := by
  have h : MeasurableSpace.comap X (InteractingSLE.killedDrivingSigma (fun s (a : Stage) => a.W s) (fun i s (a : Stage) => a.toDrive.left w i s)
      (fun j s (a : Stage) => a.toDrive.right w j s) (fun a : Stage => a.life) t) ≤ InteractingSLE.killedDrivingFiltration r t := by
    unfold InteractingSLE.killedDrivingSigma
    rw [MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨E, ⟨s, hs, A, hA, rfl⟩, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨s, hs, A, hA, rfl⟩
  exact h _ ⟨D, hD, rfl⟩

/-- **The hitting time of a prefix stop is a stop.** -/
theorem hit_stop (r : RecordedDrive w X) (hXm : Measurable X) (hgood : ∀ᵐ ω ∂P, X ω ∈ GoodSt) {S : PrefixStop} (hS : S.Valid) :
    IsStoppingTime (driveInfo P w X r) fun ω => hitE S (X ω) := fun t =>
  measurableSet_aug_of_ae (((StrongMarkov.measurable_hitE hS).comp hXm) measurableSet_Iic)
    (past_pull r (StrongMarkov.past_hitEv hS w (le_refl t))) (by
      filter_upwards [hgood] with ω hω
      exact (StrongMarkov.hitE_le_iff hS hω t).trans (StrongMarkov.mem_hitEv hω t).symm)

/-- **Stops at a prefix stop**, with the announcing times of the lifetime. -/
theorem stops_head (hq : 0 < q) (hw : w.ready) (hC : SignedCoupling q w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (hfa : ∀ᵐ ω ∂P, Facts w (X ω)) (hgood : ∀ᵐ ω ∂P, X ω ∈ GoodSt) (r : RecordedDrive w X)
    {S : PrefixStop} (hS : S.Valid) :
    ∃ (R τ : ℕ → Ω → ℝ≥0∞) (_ : ∀ n, IsStoppingTime (driveInfo P w X r) (R n))
      (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n)),
      Monotone R ∧ Monotone τ ∧ τ ≤ R ∧ (∀ n, ∀ᵐ ω ∂P, R n ω < (X ω).life) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => R n ω) atTop (𝓝 (X ω).life)) ∧
      ∃ Z : Ω → Curve, Measurable[⨆ n, (hτ n).measurableSpace] Z ∧ (∀ᵐ ω ∂P, Z ω = headOf S (X ω).path) ∧
        ∀ᵐ ω ∂P, (∃ T : ℝ≥0, (T : ℝ≥0∞) < (X ω).life ∧ Z ω = (RootData.stopped (X ω) T).path ∧ ∀ᶠ n in atTop, τ n ω = T) ∨
          (Z ω = (X ω).path ∧ ∀ n, τ n ω = R n ω) := by
  have hreg : N4_1Hit.Regular X P := regular_of_coupling (q := q) (h := h) ⟨hXm, ⟨F, B, hC⟩, hfg⟩
  obtain ⟨R, hRst, hRae⟩ := N2_2.announced_of_coupling hq hw hC r
  let Rm := N4_1.runMax R
  let τ (n : ℕ) (ω : Ω) : ℝ≥0∞ := min (min (hitE S (X ω)) ((n : ℝ≥0) : ℝ≥0∞)) (Rm n ω)
  have hτ (n : ℕ) : IsStoppingTime (driveInfo P w X r) (τ n) :=
    ((hit_stop r hXm hgood hS).min_const (n : ℝ≥0)).min (isStoppingTime_runMax hRst n)
  let ℓ (n : ℕ) (ω : Ω) : ℝ≥0 := (τ n ω).toNNReal
  have hfin (n : ℕ) (ω : Ω) : τ n ω = (ℓ n ω : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top ((min_le_left _ _).trans (min_le_right _ _)))).symm
  have hmono : Monotone τ := fun m n hmn ω =>
    min_le_min (min_le_min le_rfl (ENNReal.coe_le_coe.2 (by exact_mod_cast hmn))) (runMax_mono R ω hmn)
  have hRm (n : ℕ) : ∀ᵐ ω ∂P, Rm n ω < (X ω).life := by
    filter_upwards [hRae] with ω ⟨hm, hl, _⟩
    rw [show Rm n ω = R n ω from runMax_eq hm n]; exact (hl n).1
  have hRt : ∀ᵐ ω ∂P, Tendsto (fun n => Rm n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω ⟨hm, _, ht⟩
    simpa only [Rm, runMax_eq hm] using ht
  let T' (n : ℕ) (ω : Ω) := (stopSt (stopF (fun s => etaC X s ω) (ℓ n ω)) (ℓ n ω)).path
  have hT'm (n : ℕ) : Measurable[(hτ n).measurableSpace] (T' n) := by
    have hlevm : Measurable[(hτ n).measurableSpace] fun ω => ℓ n ω := by
      have h := (hτ n).measurable.untopA
      convert h using 1
      funext ω
      rw [hfin n ω]
      rfl
    have hstage : Measurable[(hτ n).measurableSpace] fun ω => stopSt (stopF (fun t => etaC X t ω) (ℓ n ω)) (ℓ n ω) := by
      refine measurable_stopSt (mΩ := (hτ n).measurableSpace) hlevm (fun s => ?_) (fun ω => continuous_etaC X ω)
      have h := measurable_stopped_etaC r hXm hreg (hτ n) s
      convert h using 1
      funext ω
      have key : ∀ x : WithTop ℝ≥0, x = ((ℓ n ω : ℝ≥0) : WithTop ℝ≥0) → min (ℓ n ω) s = (min x (s : WithTop ℝ≥0)).untopA := by
        rintro x rfl
        rw [← WithTop.coe_min]
        rfl
      exact congrArg (fun t => etaC X t ω) (key _ (hfin n ω))
    have he : T' n = (fun a => Curve.ofRaw (raw a)) ∘ fun ω => stopSt (stopF (fun t => etaC X t ω) (ℓ n ω)) (ℓ n ω) := by
      funext ω
      exact path_stopSt (continuous_etaC X ω) _
    rw [he]
    exact measurable_path'.comp hstage
  let T₀ (ω : Ω) := limUnder atTop fun n => T' n ω
  have hTm : Measurable[⨆ n, (hτ n).measurableSpace] T₀ :=
    measurable_limUnder_curve (mΩ := ⨆ n, (hτ n).measurableSpace) fun n =>
      (hT'm n).mono (le_iSup (fun n => (hτ n).measurableSpace) n) le_rfl
  have key : ∀ᵐ ω ∂P, T₀ ω = headOf S (X ω).path ∧
      ((∃ T : ℝ≥0, (T : ℝ≥0∞) < (X ω).life ∧ T₀ ω = (RootData.stopped (X ω) T).path ∧ ∀ᶠ n in atTop, τ n ω = T) ∨
        (T₀ ω = (X ω).path ∧ ∀ n, τ n ω = Rm n ω)) := by
    filter_upwards [hfa, hgood, hRae, hRt] with ω hF hgd ⟨hm, hl, _⟩ hlim
    have hη := N4_3Start.eta_continuous hF.gen
    have hE : ∀ n, T' n ω = (RootData.stopped (X ω) (ℓ n ω)).path := fun n => by
      rw [← path_stopped]
      show (stopSt (stopF (fun s => etaC X s ω) (ℓ n ω)) (ℓ n ω)).path = _
      congr 2
      funext t
      exact etaC_eq hη _
    have hRn : ∀ n, Rm n ω ≤ ((n : ℝ≥0) : ℝ≥0∞) := fun n => by
      rw [show Rm n ω = R n ω from runMax_eq hm n]
      exact (hl n).2
    rcases eq_or_ne (hitE S (X ω)) ⊤ with htop | htop
    · have h1 : ∀ n, τ n ω = Rm n ω := fun n => by
        show min (min (hitE S (X ω)) ((n : ℝ≥0) : ℝ≥0∞)) (Rm n ω) = _
        rw [htop, min_eq_right le_top]
        exact min_eq_right (hRn n)
      have hg := good_of_generated hF.gen
      have h2 := PathLimitMeas.tendsto_raw_stopped hg (fun t ht => hF.gen.2.2.1 t ht) (s := fun n => ℓ n ω)
        (by simp only [← hfin, h1]; exact hlim)
      have h3 : Tendsto (fun n => T' n ω) atTop (𝓝 (X ω).path) := by
        have h4 := (continuous_ofRaw.tendsto (raw (X ω))).comp h2
        rw [path_eq_raw hg]
        refine h4.congr fun n => ?_
        rw [hE, path_eq_raw (PathLimitMeas.stopped_good hg.1 _)]
        rfl
      have h5 : T₀ ω = (X ω).path := h3.limUnder_eq
      exact ⟨h5.trans (head_whole hS hgd htop).symm, .inr ⟨h5, h1⟩⟩
    · obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = hitE S (X ω) := ⟨_, ENNReal.coe_toNNReal htop⟩
      have hTl : (T : ℝ≥0∞) < (X ω).life := by rw [hgd.2.1]; exact ENNReal.coe_lt_top
      have h1 : ∀ᶠ n in atTop, τ n ω = T := by
        filter_upwards [hlim.eventually (Ioi_mem_nhds hTl), eventually_ge_atTop ⌈T⌉₊] with n h1 h2
        have hTn : T ≤ (n : ℝ≥0) := (Nat.le_ceil T).trans (by exact_mod_cast h2)
        show min (min (hitE S (X ω)) ((n : ℝ≥0) : ℝ≥0∞)) (Rm n ω) = _
        rw [← hT, min_eq_left (ENNReal.coe_le_coe.2 hTn)]
        exact min_eq_left (le_of_lt h1)
      have h3 : Tendsto (fun n => T' n ω) atTop (𝓝 (RootData.stopped (X ω) T).path) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1] with n hn
        rw [hE, show ℓ n ω = T by show (τ n ω).toNNReal = T; rw [hn]; exact ENNReal.toNNReal_coe T]
      have h5 : T₀ ω = (RootData.stopped (X ω) T).path := h3.limUnder_eq
      exact ⟨h5.trans ((stop_seg hF hTl).trans (seg_head hS hgd hT.symm)), .inl ⟨T, hTl, h5, h1⟩⟩
  exact ⟨Rm, τ, isStoppingTime_runMax hRst, hτ, fun m n hmn ω => runMax_mono R ω hmn, hmono, fun n ω => min_le_right _ _,
    hRm, hRt, T₀, hTm, key.mono fun _ h => h.1, key.mono fun _ h => h.2⟩

end IGBlueprint.Lib.N78_Mxu

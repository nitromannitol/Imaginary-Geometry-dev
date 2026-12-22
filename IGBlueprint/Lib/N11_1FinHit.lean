import IGBlueprint.Lib.N11_1FinWord
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_1PartsCurve
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N6_2Runs

/-! # Node 11.1: the first time at which the past lies in an increasing set of curves -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinHit

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N11_1FinWord IGBlueprint.Lib.N11_1FinCur
open IGBlueprint.Lib.N2_2Integrand (filt drvW drvζ)
open IGBlueprint.Lib.N4_1Diff (Ev)
open InteractingSLE

theorem path_cut {a : Stage} (ha : a.generated) (S : ℝ≥0) : (cutSt a S).path = a.segment S := by
  have h := N4_3Start.eta_continuous ha
  rw [PathMeasurable.path_eq_raw (a := cutSt a S) (N4_1Cut.good_stopSt h S)]
  exact ofRaw_raw_cutSt h S

/-- A measurable set of curves which is closed under extension. -/
structure Upward (G : Set Curve) : Prop where
  meas : MeasurableSet G
  up : ∀ c ∈ G, ∀ d : Curve, c.Prefix d → d ∈ G

/-- The first time at which the past lies in `G`. -/
def hit (G : Set Curve) (a : Stage) : ℝ≥0∞ :=
  ⨅ q : ℚ, if a ∈ N4_6Gen.Gen ∧ ((q : ℝ).toNNReal : ℝ≥0∞) < a.life ∧
      a.segment (q : ℝ).toNNReal ∈ G then
    ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤

theorem hit_lt {G : Set Curve} {a : Stage} {x : ℝ≥0∞} : hit G a < x ↔
    ∃ q : ℚ, ((q : ℝ).toNNReal : ℝ≥0∞) < x ∧ a ∈ N4_6Gen.Gen ∧
      ((q : ℝ).toNNReal : ℝ≥0∞) < a.life ∧
      a.segment (q : ℝ).toNNReal ∈ G := by
  unfold hit
  rw [iInf_lt_iff]
  refine exists_congr fun q => ?_
  split_ifs with h
  · exact ⟨fun h1 => ⟨h1, h⟩, fun h1 => h1.1⟩
  · exact ⟨fun h1 => absurd h1 (not_lt.2 le_top), fun h1 => absurd h1.2 h⟩

/-- A stage whose segments increase. -/
structure Reg (a : Stage) : Prop where
  mem : a ∈ N4_6Gen.Gen
  pos : 0 < a.life

theorem Reg.gen {a : Stage} (h : Reg a) : a.generated := N4_6Gen.generated_of_mem h.mem

theorem Reg.cont {a : Stage} (h : Reg a) : Continuous a.W := h.mem.1.1.1

theorem Reg.zero {a : Stage} (h : Reg a) : a.W 0 = 0 := h.mem.1.2.1

theorem Reg.clock {a : Stage} (h : Reg a) : 0 < Curve.clock (PathMeasurable.raw a) 1 :=
  N4_6PrefixGeom.clock_raw_pos_alive h.gen h.cont h.zero h.pos

theorem notMem_of_lt_hit {G : Set Curve} (hG : Upward G) {a : Stage} (ha : Reg a) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < hit G a) (hl : (t : ℝ≥0∞) < a.life) : a.segment t ∉ G := by
  intro h
  obtain ⟨r, hr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min ht hl)
  have htr : (t : ℝ) < r := by exact_mod_cast hr
  obtain ⟨q, hq, hq1⟩ := exists_rat_btwn htr
  have hq0 : t ≤ (q : ℝ).toNNReal := NNReal.le_toNNReal_of_coe_le hq.le
  have hqr : ((q : ℝ).toNNReal : ℝ≥0∞) < min (hit G a) a.life := by
    refine lt_of_le_of_lt ?_ hr1
    exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hq1.le)
  refine absurd (hit_lt.2 ⟨q, hqr.trans_le (min_le_left _ _), ha.mem, hqr.trans_le (min_le_right _ _), ?_⟩)
    (lt_irrefl _)
  exact hG.up _ h _ (N4_6PrefixGeom.segment_prefix_mono ha.gen ha.clock hq0)

theorem mem_of_hit_lt {G : Set Curve} (hG : Upward G) {a : Stage} (ha : Reg a) {t : ℝ≥0}
    (ht : hit G a < t) : a.segment t ∈ G := by
  obtain ⟨q, h1, -, -, h2⟩ := hit_lt.1 ht
  exact hG.up _ h2 _ (N4_6PrefixGeom.segment_prefix_mono ha.gen ha.clock
    (ENNReal.coe_le_coe.1 h1.le))

/-- The time at which the record ends. -/
def stop (G : Set Curve) (a : Stage) : ℝ≥0∞ := min (hit G a) a.life

/-- The finite stops which increase to the end of the record. -/
def stopN (G : Set Curve) (n : ℕ) (a : Stage) : ℝ≥0 := (min (stop G a) (n : ℝ≥0∞)).toNNReal

theorem coe_stopN (G : Set Curve) (n : ℕ) (a : Stage) :
    (stopN G n a : ℝ≥0∞) = min (stop G a) (n : ℝ≥0∞) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))

theorem stopN_le (G : Set Curve) (n : ℕ) (a : Stage) : (stopN G n a : ℝ≥0∞) ≤ stop G a := by
  rw [coe_stopN]; exact min_le_left _ _

theorem stopN_mono (G : Set Curve) (a : Stage) : Monotone fun n => stopN G n a := by
  intro n m h
  refine ENNReal.coe_le_coe.1 ?_
  simp only [coe_stopN]
  exact min_le_min_left _ (by exact_mod_cast h)

theorem stop_le_life (G : Set Curve) (a : Stage) : stop G a ≤ a.life := min_le_right _ _

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

theorem life_stop (hE : Ev k w P F X β) : IsStoppingTime (filt F P) fun ω => (X ω).life := by
  intro t
  have h2 := N4_1Diff.adaptedBefore_drv hE t univ MeasurableSet.univ
  have e : {ω | (X ω).life ≤ (t : ℝ≥0∞)} = {ω | (t : ℝ≥0∞) < drvζ X ω ∧ drvW X t ω ∈ univ}ᶜ := by
    ext ω
    simp [drvζ]
  exact e ▸ h2.compl

theorem ae_gen (hk : 0 < k) (hw : w.ordered) (hG : Good k w P F X β) :
    ∀ᵐ ω ∂P, X ω ∈ N4_6Gen.Gen := by
  obtain ⟨ρ, -, h1, h2, -⟩ := N11_1FinKer.exists_kernel hk hw hG
  have h3 : ∀ᵐ p ∂ρ.map (fun p => (X p.1, p.2)), p.1 ∈ N4_6Gen.Gen := by
    rw [h2]
    exact N4_6Gen.ae_gen_of_coupled (Classical.epsilon_spec (n2_3.1 k hk w hw).1.exists)
  have h4 : ∀ᵐ p ∂ρ, X p.1 ∈ N4_6Gen.Gen :=
    ae_of_ae_map ((hG.meas.comp measurable_fst).prodMk measurable_snd).aemeasurable h3
  rw [← h1]
  exact (ae_map_iff measurable_fst.aemeasurable
    (hG.meas N4_6Gen.measurableSet_gen)).2 h4

theorem ae_reg (hk : 0 < k) (hw : w.ready) (hG : Good k w P F X β) : ∀ᵐ ω ∂P, Reg (X ω) := by
  filter_upwards [ae_gen hk hw.1 hG, hG.evol.2.2.2.2.2] with ω h1 h2
  exact ⟨h1, N6_2Runs.life_pos h2 hw.2⟩

theorem hit_stop (hE : Ev k w P F X β) (hXm : Measurable X)
    (hreg : ∀ᵐ ω ∂P, X ω ∈ N4_6Gen.Gen) {G : Set Curve} (hG : MeasurableSet G) :
    IsStoppingTime (filt F P) fun ω => hit G (X ω) := by
  have hr : (filt F P).IsRightContinuous := by
    show (usualAugmentation F P).IsRightContinuous
    rw [Ito.usualAugmentation_eq_rightCont]
    infer_instance
  have hgen : ∀ t, MeasurableSet[filt F P t] {ω | X ω ∈ N4_6Gen.Gen} := fun t => by
    have h1 : MeasurableSet {ω | X ω ∈ N4_6Gen.Gen} := hXm N4_6Gen.measurableSet_gen
    have h2 : MeasurableSet[filt F P t] {ω | X ω ∈ N4_6Gen.Gen}ᶜ :=
      Ito.measurableSet_usualAugmentation_of_null h1.compl hreg t
    simpa using h2.compl
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous (ι := ℝ≥0) fun t => ?_
  have e : {ω | hit G (X ω) < (t : ℝ≥0∞)} = ⋃ q : ℚ, {ω | ((q : ℝ).toNNReal : ℝ≥0∞) < t ∧
      X ω ∈ N4_6Gen.Gen ∧
      ((q : ℝ).toNNReal : ℝ≥0∞) < (X ω).life ∧ (X ω).segment (q : ℝ).toNNReal ∈ G} := by
    ext ω
    rw [mem_iUnion]
    exact hit_lt
  show MeasurableSet[filt F P t] {ω | hit G (X ω) < (t : ℝ≥0∞)}
  rw [e]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases hq : ((q : ℝ).toNNReal : ℝ≥0∞) < t
  swap
  · convert MeasurableSet.empty
    ext ω
    simp [hq]
  have hle := (filt F P).mono (ENNReal.coe_lt_coe.1 hq).le
  have hs := isStoppingTime_const (filt F P) (q : ℝ).toNNReal
  obtain ⟨c, hcm, hc⟩ := measurable_cut (σ := fun _ => (q : ℝ).toNNReal) hE hXm
    (hreg.mono fun _ h => N4_6Gen.generated_of_mem h) hs
  have hms : hs.measurableSpace = filt F P (q : ℝ).toNNReal :=
    IsStoppingTime.measurableSpace_const (ι := ℝ≥0) (filt F P) (q : ℝ).toNNReal
  have h1 : MeasurableSet[filt F P t] {ω | ((q : ℝ).toNNReal : ℝ≥0∞) < (X ω).life} := by
    have := ((life_stop hE) (q : ℝ).toNNReal).compl
    refine hle _ ?_
    convert this using 1
    ext ω
    exact (not_le (α := ℝ≥0∞)).symm
  have h2 : MeasurableSet[filt F P t] {ω | c ω ∈ G} := by
    refine hle _ ?_
    rw [← hms]
    exact hcm hG
  convert (hgen t).inter (h1.inter h2) using 1
  ext ω
  constructor
  · rintro ⟨-, h3, h4, h5⟩
    refine ⟨h3, h4, ?_⟩
    have h6 := N4_6Gen.generated_of_mem h3
    show c ω ∈ G
    rw [hc ω h6, path_cut h6]
    exact h5
  · rintro ⟨h3, h4, h5⟩
    refine ⟨hq, h3, h4, ?_⟩
    have h6 := N4_6Gen.generated_of_mem h3
    have h7 : c ω ∈ G := h5
    rw [hc ω h6, path_cut h6] at h7
    exact h7

theorem stopN_stop (hE : Ev k w P F X β) (hXm : Measurable X)
    (hreg : ∀ᵐ ω ∂P, X ω ∈ N4_6Gen.Gen) {G : Set Curve} (hG : MeasurableSet G) (n : ℕ) :
    IsStoppingTime (filt F P) fun ω => ((stopN G n (X ω) : ℝ≥0) : ℝ≥0∞) := by
  have h2 := ((hit_stop hE hXm hreg hG).min (life_stop hE)).min_const (n : ℝ≥0)
  have e : (fun ω => ((stopN G n (X ω) : ℝ≥0) : ℝ≥0∞)) =
      fun ω => min (min (hit G (X ω)) (X ω).life) ((n : ℝ≥0) : ℝ≥0∞) := by
    funext ω
    rw [coe_stopN, ENNReal.coe_natCast]
    rfl
  rw [e]
  exact h2

end IGBlueprint.Lib.N11_1FinHit

import IGBlueprint.Lib.N4_6PrefixGeom

/-! A prefix cut on a finite- or infinite-lifetime stage is attained by a countable
infimum of rational alive hitting stops. This uses right continuity of the driving
filtration and never reads the stage beyond its lifetime. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_6PrefixStop

open IGBlueprint InteractingSLE IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.StageMarkov
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6PrefixRead IGBlueprint.Lib.N4_6PrefixGeom
open IGBlueprint.Lib.N2_3KK

/-- The alive hit at a deterministic time, read from the killed driver. -/
def aliveHit (S : PrefixStop) (t : ℝ≥0) : Set Stage :=
  {a | (t : ℝ≥0∞) < a.life ∧ a ∈ hitEv S t}

theorem past_aliveHit {S : PrefixStop} (hS : S.Valid) (w : Word) (t : ℝ≥0) :
    PastMeasurable w t (aliveHit S t) := by
  have h : MeasurableSet[N6_3.pastσ w t] {a : Stage | (t : ℝ≥0∞) < a.life} := by
    have hh : MeasurableSet[N6_3.pastσ w t] {a : Stage | (t : ℝ≥0∞) < a.life ∧
        (a.W t,fun i => a.toDrive.left w i t,fun j => a.toDrive.right w j t) ∈
          (univ : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)))} := by
      unfold N6_3.pastσ InteractingSLE.killedDrivingSigma
      exact MeasurableSpace.measurableSet_generateFrom ⟨t,le_rfl,univ,MeasurableSet.univ,rfl⟩
    simpa using hh
  exact h.inter (past_hitEv hS w le_rfl)

theorem mem_aliveHit {S : PrefixStop} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) (t : ℝ≥0) :
    a ∈ aliveHit S t ↔ (t : ℝ≥0∞) < a.life ∧ a.segment t ∈ S.hits := by
  change ((t : ℝ≥0∞) < a.life ∧ a ∈ hitEv S t) ↔ _
  refine and_congr_right fun ht => ?_
  unfold hitEv
  split_ifs with h
  · subst t
    rw [segment_zero hg]
    rfl
  · show dseg t (N6_3.kpath a) ∈ S.hits ↔ _
    rw [dseg_eq_before hg hW hw0 (pos_iff_ne_zero.2 h) ht]

/-- The first alive prefix hit, capped at a finite deterministic time. -/
def aliveHitE (S : PrefixStop) (a : Stage) : ℝ≥0∞ :=
  ⨅ q : {q : ℚ // 0 < q}, if a ∈ aliveHit S (q : ℝ).toNNReal then
    ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤

def aliveHitN (S : PrefixStop) (N : ℝ≥0) (a : Stage) : ℝ≥0 :=
  (min (aliveHitE S a) N).toNNReal

theorem coe_aliveHitN (S : PrefixStop) (N : ℝ≥0) (a : Stage) :
    (aliveHitN S N a : ℝ≥0∞) = min (aliveHitE S a) N :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

theorem measurable_aliveHitE {S : PrefixStop} (hS : S.Valid) : Measurable (aliveHitE S) :=
  Measurable.iInf fun q => Measurable.ite (N6_3.past_le Word.bare _ _ (past_aliveHit hS Word.bare _))
    measurable_const measurable_const

theorem measurable_aliveHitN {S : PrefixStop} (hS : S.Valid) (N : ℝ≥0) : Measurable (aliveHitN S N) :=
  ((measurable_aliveHitE hS).min measurable_const).ennreal_toNNReal

/-- If a prescribed cut occurs at an alive time, the first alive hit infimum is that
capacity time. No right-closed hit event at the killing time is needed. -/
theorem aliveHitE_eq_of_cut {S : PrefixStop} (hS : S.Valid) {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (hw0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hp : a.path ∈ S.hits) (hcut : a.segment t = S.cut a.path) : aliveHitE S a = t := by
  have hL := clock_raw_pos_alive hg hW hw0 (zero_le.trans_lt ht)
  have hpre : (S.cut a.path).Prefix (a.segment t) := by
    rw [← hcut]
    exact ⟨1,unitInterval.one_mem,part_zero_one' _⟩
  have hhit : a.segment t ∈ S.hits := ((hS.2.2 _ hp).2 _ hpre).1
  apply le_antisymm
  · by_contra hn
    have h := lt_of_not_ge hn
    have hm : (t : ℝ≥0∞) < min a.life (aliveHitE S a) := lt_min ht h
    obtain ⟨q,hq0,hqt,hqM⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hm
    have hqpos : (0 : ℚ) < q := by
      have hqt' := ENNReal.coe_lt_coe.1 hqt
      have hq' : (0 : ℝ) < (q : ℝ) := by
        exact Real.toNNReal_pos.1 (zero_le.trans_lt hqt')
      exact_mod_cast hq'
    have hqt' := ENNReal.coe_lt_coe.1 hqt
    have hqL : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := hqM.trans_le (min_le_left _ _)
    have hD : a ∈ aliveHit S (q : ℝ).toNNReal := (mem_aliveHit hg hW hw0 _).2
      ⟨hqL,hit_up_alive hS hg hL hqt'.le hhit⟩
    have hle := iInf_le (fun q : {q : ℚ // 0 < q} => if a ∈ aliveHit S (q : ℝ).toNNReal then
      ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) ⟨q,hqpos⟩
    rw [if_pos hD] at hle
    exact (hqM.trans_le (min_le_right _ _)).not_ge hle
  · refine le_iInf fun q => ?_
    split_ifs with hq
    · apply ENNReal.coe_le_coe.2
      by_contra hn
      have hlt := lt_of_not_ge hn
      exact no_earlier_hit hS hg hW hw0 ht hlt hcut ((mem_aliveHit hg hW hw0 _).1 hq).2
    · exact le_top

/-- The finite cap still attains the actual cut when it is chosen after that cut. -/
theorem aliveHitN_eq_of_cut {S : PrefixStop} (hS : S.Valid) {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (hw0 : a.W 0 = 0) {t N : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (hp : a.path ∈ S.hits) (hcut : a.segment t = S.cut a.path) (htN : t ≤ N) :
    aliveHitN S N a = t := by
  rw [← ENNReal.coe_inj,coe_aliveHitN,aliveHitE_eq_of_cut hS hg hW hw0 ht hp hcut,min_eq_left (ENNReal.coe_le_coe.2 htN)]

section Stop
variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- The capped alive prefix hit is a stopping time under the actual coupling. -/
theorem isStoppingTime_aliveHitN (hκ : 0 < κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {S : PrefixStop} (hS : S.Valid) (N : ℝ≥0) :
    IsStoppingTime (drivingFiltration P hX) fun ω => (aliveHitN S N (stageOfC w W VL VR ζ ω) : WithTop ℝ≥0) := by
  let A := stageOfC w W VL VR ζ
  obtain ⟨hWa,hLa,hRa⟩ := adapted_stage hκ hC hX
  have hright : (drivingFiltration P hX).IsRightContinuous := by
    unfold drivingFiltration
    infer_instance
  let T (q : {q : ℚ // 0 < q}) (ω : Ω) : WithTop ℝ≥0 :=
    if A ω ∈ aliveHit S (q : ℝ).toNNReal then ((q : ℝ).toNNReal : WithTop ℝ≥0) else ⊤
  have hT (q : {q : ℚ // 0 < q}) : IsStoppingTime (drivingFiltration P hX) (T q) := by
    intro s
    by_cases hs : (q : ℝ).toNNReal ≤ s
    · have hm : MeasurableSet[drivingFiltration P hX ((q : ℝ).toNNReal)]
          (A ⁻¹' aliveHit S (q : ℝ).toNNReal) :=
        measurableSet_of_past hWa hLa hRa (past_aliveHit hS w _)
      convert (drivingFiltration P hX).mono hs _ hm using 1
      ext ω
      change (T q ω ≤ (s : WithTop ℝ≥0)) ↔ A ω ∈ aliveHit S (q : ℝ).toNNReal
      by_cases hω : A ω ∈ aliveHit S (q : ℝ).toNNReal
      · rw [show T q ω = ((q : ℝ).toNNReal : WithTop ℝ≥0) from if_pos hω]
        exact iff_of_true (WithTop.coe_le_coe.2 hs) hω
      · rw [show T q ω = ⊤ from if_neg hω]
        exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top s)) hω
    · have he : {ω | T q ω ≤ (s : WithTop ℝ≥0)} = ∅ := by
        ext ω
        change (T q ω ≤ (s : WithTop ℝ≥0)) ↔ False
        by_cases hω : A ω ∈ aliveHit S (q : ℝ).toNNReal
        · rw [show T q ω = ((q : ℝ).toNNReal : WithTop ℝ≥0) from if_pos hω]
          exact iff_false_intro (fun h => hs (WithTop.coe_le_coe.1 h))
        · rw [show T q ω = ⊤ from if_neg hω]
          exact iff_false_intro (not_le_of_gt (WithTop.coe_lt_top s))
      rw [he]
      exact @MeasurableSet.empty Ω (drivingFiltration P hX s)
  have hi := IsStoppingTime.iInf hT
  have hcap := hi.min_const N
  convert hcap using 1
  funext ω
  exact coe_aliveHitN S N (A ω)

end Stop
end IGBlueprint.Lib.N4_6PrefixStop

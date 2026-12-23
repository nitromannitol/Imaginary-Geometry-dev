import IGBlueprint.Lib.N4_6RestartFamily

/-!
# Node 37.4: the restart of a chord at the first time its segment lies in a set

`hset A`: the first time, before the lifetime, at which the segment of a stage lies in the measurable set `A` of curves (an infimum over
rational times). It is a stopping time (`isStoppingTime_hset`), so the chord without forces starts afresh there: `ae_restart_hit`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.StageMarkov
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N2_3KK

/-- The set `A` as a stop. Only the set of its hits is used. -/
def ofSet (A : Set Curve) : PrefixStop := ⟨A, id⟩

/-- The first time at which the segment lies in `A`. -/
def hset (A : Set Curve) (a : Stage) : ℝ≥0∞ := aliveHitE (ofSet A) a

theorem past_hset {A : Set Curve} (hA : MeasurableSet A) (w : Word) (t : ℝ≥0) : PastMeasurable w t (aliveHit (ofSet A) t) := by
  have h : MeasurableSet[N6_3.pastσ w t] {a : Stage | (t : ℝ≥0∞) < a.life} := by
    have hh : MeasurableSet[N6_3.pastσ w t] {a : Stage | (t : ℝ≥0∞) < a.life ∧
        (a.W t, fun i => a.toDrive.left w i t, fun j => a.toDrive.right w j t) ∈
          (univ : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)))} := by
      unfold N6_3.pastσ InteractingSLE.killedDrivingSigma
      exact MeasurableSpace.measurableSet_generateFrom ⟨t, le_rfl, univ, MeasurableSet.univ, rfl⟩
    simpa using hh
  refine h.inter ?_
  show PastMeasurable w t (hitEv (ofSet A) t)
  unfold hitEv
  split_ifs
  · exact MeasurableSet.const _
  · exact measurable_dseg_past w le_rfl hA

theorem mem_hset {A : Set Curve} {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hw0 : a.W 0 = 0) (t : ℝ≥0) :
    a ∈ aliveHit (ofSet A) t ↔ (t : ℝ≥0∞) < a.life ∧ a.segment t ∈ A := mem_aliveHit hg hW hw0 t

/-- The first time is found on the rational times. -/
theorem hset_eq {A : Set Curve} {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hw0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (h1 : ∀ s : ℝ≥0, s < t → a.segment s ∉ A) (h2 : ∀ s : ℝ≥0, t < s → (s : ℝ≥0∞) < a.life → a.segment s ∈ A) : hset A a = t := by
  apply le_antisymm
  · by_contra hn
    have h := lt_of_not_ge hn
    obtain ⟨q, hq0, hqt, hqM⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_min ht h)
    have hqt' := ENNReal.coe_lt_coe.1 hqt
    have hqpos : (0 : ℚ) < q := by
      have hq' : (0 : ℝ) < (q : ℝ) := Real.toNNReal_pos.1 (zero_le.trans_lt hqt')
      exact_mod_cast hq'
    have hqL : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := hqM.trans_le (min_le_left _ _)
    have hD : a ∈ aliveHit (ofSet A) (q : ℝ).toNNReal := (mem_hset hg hW hw0 _).2 ⟨hqL, h2 _ hqt' hqL⟩
    have hle := iInf_le (fun q : {q : ℚ // 0 < q} => if a ∈ aliveHit (ofSet A) (q : ℝ).toNNReal then
      ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) ⟨q, hqpos⟩
    rw [if_pos hD] at hle
    exact (hqM.trans_le (min_le_right _ _)).not_ge hle
  · refine le_iInf fun q => ?_
    split_ifs with hq
    · apply ENNReal.coe_le_coe.2
      by_contra hn
      exact h1 _ (lt_of_not_ge hn) ((mem_hset hg hW hw0 _).1 hq).2
    · exact le_top

section Stop
variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- **The first time, capped, is a stopping time.** -/
theorem isStoppingTime_hset (hκ : 0 < κ) (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {A : Set Curve} (hA : MeasurableSet A) (N : ℝ≥0) :
    IsStoppingTime (drivingFiltration P hX) fun ω => (aliveHitN (ofSet A) N (stageOfC w W VL VR ζ ω) : WithTop ℝ≥0) := by
  let a := stageOfC w W VL VR ζ
  obtain ⟨hWa, hLa, hRa⟩ := adapted_stage hκ hC hX
  have hright : (drivingFiltration P hX).IsRightContinuous := by
    unfold drivingFiltration
    infer_instance
  let T (q : {q : ℚ // 0 < q}) (ω : Ω) : WithTop ℝ≥0 :=
    if a ω ∈ aliveHit (ofSet A) (q : ℝ).toNNReal then ((q : ℝ).toNNReal : WithTop ℝ≥0) else ⊤
  have hT (q : {q : ℚ // 0 < q}) : IsStoppingTime (drivingFiltration P hX) (T q) := by
    intro s
    by_cases hs : (q : ℝ).toNNReal ≤ s
    · have hm : MeasurableSet[drivingFiltration P hX ((q : ℝ).toNNReal)] (a ⁻¹' aliveHit (ofSet A) (q : ℝ).toNNReal) :=
        measurableSet_of_past hWa hLa hRa (past_hset hA w _)
      convert (drivingFiltration P hX).mono hs _ hm using 1
      ext ω
      change (T q ω ≤ (s : WithTop ℝ≥0)) ↔ a ω ∈ aliveHit (ofSet A) (q : ℝ).toNNReal
      by_cases hω : a ω ∈ aliveHit (ofSet A) (q : ℝ).toNNReal
      · rw [show T q ω = ((q : ℝ).toNNReal : WithTop ℝ≥0) from if_pos hω]
        exact iff_of_true (WithTop.coe_le_coe.2 hs) hω
      · rw [show T q ω = ⊤ from if_neg hω]
        exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top s)) hω
    · have he : {ω | T q ω ≤ (s : WithTop ℝ≥0)} = ∅ := by
        ext ω
        change (T q ω ≤ (s : WithTop ℝ≥0)) ↔ False
        by_cases hω : a ω ∈ aliveHit (ofSet A) (q : ℝ).toNNReal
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
  exact coe_aliveHitN (ofSet A) N (a ω)

end Stop

theorem reword_bare (a : Stage) (t : ℝ≥0) : a.reword Word.bare t = Word.bare := rfl

/-- **The chord starts afresh at the first time its segment lies in `A`.** -/
theorem ae_restart_hit {k : ℝ} (hk : 0 < k) {A : Set Curve} (hA : MeasurableSet A) {E : Set (Curve × HField)} (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂paired k Word.bare, x ∈ E) : ∀ᵐ p ∂coupled k Word.bare, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < p.1.life → hset A p.1 = t →
      (p.1.liftedFuture t, p.1.active k p.2 t) ∈ E := by
  have hR : RestartHyp k Word.bare (fun a t => 0 < t ∧ (t : ℝ≥0∞) < a.life ∧ hset A a = t) (fun u => u = Word.bare) := by
    refine N4_6RestartFamily.restartHyp_of_family hk N1_3.ordered_bare (fun (N : ℕ) a => aliveHitN (ofSet A) N a) ?_ ?_
    · intro Ω _ P _ 𝓕 W VL VR B ζ h hC hX N
      exact isStoppingTime_hset hk hC hX hA N
    · rintro a B - - - t ⟨h0, h1, h2⟩
      obtain ⟨N, hN⟩ := exists_nat_ge t
      refine ⟨h0, h1, N, ?_, reword_bare a t⟩
      rw [← ENNReal.coe_inj, coe_aliveHitN]
      show min (hset A a) _ = _
      rw [h2, min_eq_left (ENNReal.coe_le_coe.2 hN)]
  filter_upwards [ae_restart_of_hyp hk N1_3.ordered_bare hR hE (fun u hu => ⟨hu ▸ N1_3.ordered_bare, hu ▸ h⟩)] with p hp t h0 h1 h2
  exact (hp t ⟨h0, h1, h2⟩).2

end IGBlueprint.Lib.N37_4Fin

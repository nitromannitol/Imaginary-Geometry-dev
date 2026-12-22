import IGBlueprint.Lib.N21_2FinTime

/-! # Node 21.2: the frozen mean near a point outside the trace

Along one ray the plane field with the continuous disk mean is, on every ball which misses the trace
at the time `t`, the limit of the exterior means at the times when the ball is still in the
exterior. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3

variable {e : PlaneRay}

/-- The field `F` tested with `ψ` is close to the exterior means at the last times when `B` lies in
the exterior. -/
def Near (p : Seed) (e : PlaneRay) (t : ℝ) (m : ℤ) (B : Set ℂ) (ψ : ℂ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, ∃ u₀ < t, B ⊆ e.exterior u₀ ∧ ∀ u, u₀ ≤ u → u < t → B ⊆ e.exterior u →
    |x - ((∫ z, e.extMean p u z * ψ z) - m * p.r * ∫ z, ψ z)| ≤ ε

/-- **The last time of a ball in the exterior.** -/
theorem exists_last (he : e.generated) {s t : ℝ} (hst : s < t) {c : ℂ} {ρ : ℝ}
    (hB : closedBall c ρ ⊆ e.exterior s) (hd : Disjoint (closedBall c ρ) (e.trace t)) :
    ∃ l, s < l ∧ l ≤ t ∧ (∀ u < l, closedBall c ρ ⊆ e.exterior u) ∧
      (∀ u < t, closedBall c ρ ⊆ e.exterior u → u ≤ l) ∧ (l < t → Disjoint (closedBall c ρ) (e.exterior l)) := by
  let I : Set ℝ := {u | closedBall c ρ ⊆ e.exterior u ∧ u < t}
  have hsI : s ∈ I := ⟨hB, hst⟩
  have hbd : BddAbove I := ⟨t, fun u hu => hu.2.le⟩
  have hright : ∀ u ∈ I, ∃ u' ∈ I, u < u' := fun u hu => by
    obtain ⟨u', hu', h⟩ := exterior_open_right he (isCompact_closedBall c ρ) hu.1
    have h1 : u < (u + t) / 2 := by linarith [hu.2]
    refine ⟨min u' ((u + t) / 2), ⟨h.trans (exterior_anti e (min_le_left _ _)), (min_le_right _ _).trans_lt (by linarith [hu.2])⟩,
      lt_min hu' h1⟩
  have hlt : ∀ u ∈ I, u < sSup I := fun u hu => by
    obtain ⟨u', hu', h⟩ := hright u hu
    exact h.trans_le (le_csSup hbd hu')
  refine ⟨sSup I, hlt s hsI, csSup_le ⟨s, hsI⟩ fun u hu => hu.2.le, fun u hu => ?_,
    fun u hu h => le_csSup hbd ⟨h, hu⟩, fun hl => ?_⟩
  · obtain ⟨u', hu', h⟩ := exists_lt_of_lt_csSup ⟨s, hsI⟩ hu
    exact hu'.1.trans (exterior_anti e h.le)
  · refine disjoint_left.2 fun z hz hzl => ?_
    have hd' : Disjoint (closedBall c ρ) (e.trace (sSup I)) := hd.mono_right (trace_mono e hl.le)
    have := exterior_connect (convex_closedBall c ρ).isPreconnected hd' hz hzl
    exact lt_irrefl _ (hlt _ ⟨this, hl⟩)

/-- **The field along one ray.** -/
theorem fibre_near (he : e.generated) {p : Seed} (hq : 0 < p.q) {s t : ℝ} (hst : s < t) {W : Window}
    (hW : points W ⊆ e.exterior s) {N : ℝ≥0 → DiskField} (hN : ∀ φ : DiskTest, Continuous fun v => N v φ)
    (hs : (e.inward s).sealedMeans (e.initial p.ρ s) p.q p.b p.C N) {m : ℤ}
    (hm : e.U s - fracTurn (e.U s) = 2 * π * m) {c : ℂ} {ρ : ℝ} (hB : closedBall c ρ ⊆ points W)
    (hd : Disjoint (closedBall c ρ) (e.trace t)) (ψ : Test W) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ closedBall c ρ) :
    Near p e t m (closedBall c ρ) ψ (planeField W e p s (N (t - s).toNNReal) ψ) := by
  intro ε hε
  obtain ⟨l, hsl, hlt, h1, h2, h3⟩ := exists_last he hst (hB.trans hW) hd
  obtain ⟨χ, hχ, hχs⟩ := exists_push (jd he hW) (ji he hW) (jm he hW) ψ
  have hlife : ∀ v : ℝ≥0, (v : ℝ≥0∞) < (e.inward s).life := fun v => ENNReal.coe_lt_top
  have hF : planeField W e p s (N (t - s).toNNReal) ψ = N (t - s).toNNReal χ + ∫ z, e.chartTerm p s z * ψ z :=
    hχ.apply (jd he hW) (ji he hW) (jm he hW) (contOn_chartTerm he p hW) _
  -- the frozen clause
  have hfroz : N (l - s).toNNReal χ = N (t - s).toNNReal χ := by
    rcases hlt.lt_or_eq with h | h
    · refine (hs _ (hlife _)).2.2 _ ?_ χ ?_
      · exact (Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (by linarith)
      · refine hχs.trans ?_
        rintro _ ⟨z, hz, rfl⟩
        have hzs := hW (hB (hψ hz))
        have hl : s + ((l - s).toNNReal : ℝ) = l := by rw [Real.coe_toNNReal _ (by linarith)]; ring
        refine ⟨mem_residual he s _ hzs ?_, fun h' => ?_⟩
        · rw [hl]; exact fun h' => disjoint_left.1 hd (hψ hz) (trace_mono e hlt h')
        · rw [mem_dom_iff he s _ hzs, hl] at h'
          exact disjoint_left.1 (h3 h) (hψ hz) h'
    · rw [h]
  have hcont : Continuous fun u : ℝ => N (u - s).toNNReal χ :=
    (hN χ).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  obtain ⟨δ, hδ, h4⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := l)) ε hε
  refine ⟨max s (l - δ / 2), max_lt hst (by linarith), h1 _ (max_lt hsl (by linarith)), fun u hu hut huB => ?_⟩
  have hsu : s ≤ u := (le_max_left _ _).trans hu
  have hul : u ≤ l := h2 u hut huB
  have hu' : s + ((u - s).toNNReal : ℝ) = u := by rw [Real.coe_toNNReal _ (by linarith)]; ring
  -- the mean at the time `u`
  have h5 : N (u - s).toNNReal χ = ∫ y, (e.inward s).survivorMean (e.initial p.ρ s) p.q p.b p.C (u - s).toNNReal y * χ y := by
    refine (hs _ (hlife _)).1 χ ?_
    refine hχs.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_dom_iff he s _ (hW (hB (hψ hz))), hu']
    exact huB (hψ hz)
  let W' : Window := ⟨points W ∩ e.exterior u, W.isOpen.inter (isOpen_exterior he u)⟩
  obtain ⟨ψ', hψ'⟩ := exists_test_window (W := W') ψ fun z hz => ⟨hB (hψ hz), huB (hψ hz)⟩
  have hχ' : IsPush (e.jCoord s) W' ψ' χ := by
    rw [hψ']
    refine hχ.shrink (jd he hW) (ji he hW) (fun z hz => hz.1) fun z hz => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hz ⟨hB (hψ h), huB (hψ h)⟩
  have h6 := mean_tested he hq s (u - s).toNNReal hm (W := W') (by rw [hu']; exact fun z hz => hz.2) hχ'
  rw [show mass ψ' = ∫ z, ψ' z from rfl, hu', hψ', ← h5] at h6
  have h7 := h4 (x := u) (by
    have : l - δ / 2 ≤ u := (le_max_right _ _).trans hu
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, hfroz, abs_sub_comm] at h7
  rw [hF, h6, add_sub_add_right_eq_sub]
  exact h7.le

end IGBlueprint.Lib.N21_2Fin

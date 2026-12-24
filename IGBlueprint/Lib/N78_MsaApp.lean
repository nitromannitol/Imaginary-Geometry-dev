import IGBlueprint.Lib.N78_MsaTim
import IGBlueprint.Lib.N78_MsaLvy

/-!
# Node 78.1, the Markov step: `ApproachStep`

`approachStep`: a Brownian path which leaves `U₁ ∩ U₂` outside `U₁` is at last not much nearer to the complement of `U₂` than to that of `U₁`. The bad places
are covered by countably many traps (`trap_cover`). `bad_share`: from the exit from the level `n` on, the path visits a trap at a rational time before the exit;
on this event the exit is outside `U₁` with share at most `1/4`, given the past. By `levy_zero` it does not happen at all levels and with such an exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_mem_closure mem_of_lt_exitTime exitPoint_not_mem isStoppingTime_exitTime
  untopA_eq_toNNReal)

/-- **The bad places are covered by countably many traps.** -/
theorem trap_cover {U₁ U₂ : Set ℂ} (o₁ : IsOpen U₁) (s₁ : U₁ ⊆ H) (s₂ : U₂ ⊆ H) :
    ∃ (ι : Type) (_ : Countable ι) (p : ι → ℂ) (ρ : ι → ℝ), (∀ i, p i ∉ U₂) ∧ (∀ i, 0 < ρ i) ∧ (∀ i, closedBall (p i) (ρ i) ⊆ U₁) ∧
      ∀ z ∈ U₁, room U₂ z < kap / 4 * room U₁ z → z ∈ ⋃ i, ball (p i) (kap * ρ i) := by
  have hne : Nonempty (U₂ᶜ : Set ℂ) := (compl_ne s₂).to_subtype
  let d : ℕ → (U₂ᶜ : Set ℂ) := TopologicalSpace.denseSeq _
  refine ⟨{i : ℕ × ℚ // 0 < (i.2 : ℝ) ∧ closedBall (d i.1 : ℂ) (i.2 : ℝ) ⊆ U₁}, inferInstance, fun i => d i.1.1, fun i => (i.1.2 : ℝ),
    fun i => (d i.1.1).2, fun i => i.2.1, fun i => i.2.2, fun z hz h => ?_⟩
  have hR := (room_pos o₁ s₁).2 hz
  set R := room U₁ z with hRd
  have hk := kap_pos
  have hk1 := kap_lt
  obtain ⟨y, hy, hzy⟩ := (infDist_lt_iff (compl_ne s₂)).1 h
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (U₂ᶜ : Set ℂ)).exists_mem_open
    (isOpen_ball.preimage continuous_subtype_val : IsOpen ((↑) ⁻¹' ball z (kap / 4 * R) : Set (U₂ᶜ : Set ℂ))) ⟨⟨y, hy⟩, by
      show y ∈ ball z _; rw [mem_ball, dist_comm]; exact hzy⟩
  have hdn : dist (d n : ℂ) z < kap / 4 * R := hn
  obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show R / 4 < R / 2 by linarith)
  refine mem_iUnion.2 ⟨⟨(n, ρ), by show (0 : ℝ) < ρ; linarith, fun w hw => ?_⟩, ?_⟩
  · refine ball_room (U := U₁) (z := z) (r := (ρ : ℝ) + kap / 4 * R) (by rw [← hRd]; nlinarith) ?_
    have hw' : dist w (d n : ℂ) ≤ ρ := hw
    rw [mem_closedBall]
    linarith [dist_triangle w (d n : ℂ) z]
  · show dist z (d n : ℂ) < kap * ρ
    rw [dist_comm]
    nlinarith

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ}

/-- The exit time from a level. -/
def lvt (Z : ℝ≥0 → Ω → ℂ) (A : Set ℂ) (n : ℕ) (ω : Ω) : ℝ≥0∞ := exitTime (lev A n) (Z · ω)

theorem lvt_stop (hZ : IsPlanarBrownian 𝓕 Z W) (A : Set ℂ) (n : ℕ) : IsStoppingTime 𝓕 (lvt Z A n) :=
  isStoppingTime_exitTime hZ.measurable hZ.continuous (lev_open A n)

/-- The past of the exits from the levels. -/
def lvf (hZ : IsPlanarBrownian 𝓕 Z W) (A : Set ℂ) : Filtration ℕ mΩ where
  seq n := (lvt_stop hZ A n).measurableSpace
  mono' m n h := (lvt_stop hZ A m).measurableSpace_mono (lvt_stop hZ A n) fun ω =>
    (exitTime_mono (lev_mono A h) : exitTime (lev A m) (Z · ω) ≤ exitTime (lev A n) (Z · ω))
  le' n := (lvt_stop hZ A n).measurableSpace_le

/-- The time `r` is before the exit from some level, and the path is then in `O`. -/
def vis (Z : ℝ≥0 → Ω → ℂ) (A O : Set ℂ) (r : ℝ≥0) : Set Ω := ⋃ m, {ω | (r : ℝ≥0∞) < lvt Z A m ω} ∩ {ω | Z r ω ∈ O}

theorem lt_meas (hZ : IsPlanarBrownian 𝓕 Z W) (A : Set ℂ) (m : ℕ) (r : ℝ≥0) : MeasurableSet[𝓕 r] {ω | (r : ℝ≥0∞) < lvt Z A m ω} := by
  have h : MeasurableSet[𝓕 r] {ω | lvt Z A m ω ≤ (r : ℝ≥0∞)} := lvt_stop hZ A m r
  have e : {ω | (r : ℝ≥0∞) < lvt Z A m ω} = {ω | lvt Z A m ω ≤ (r : ℝ≥0∞)}ᶜ := by ext ω; exact (not_le (α := ℝ≥0∞) (a := lvt Z A m ω) (b := r)).symm
  rw [e]; exact h.compl

theorem vis_meas (hZ : IsPlanarBrownian 𝓕 Z W) (A : Set ℂ) {O : Set ℂ} (hO : IsOpen O) (r : ℝ≥0) : MeasurableSet[𝓕 r] (vis Z A O r) :=
  MeasurableSet.iUnion fun m => (lt_meas hZ A m r).inter ((hZ.measurable r) hO.measurableSet)

/-- The same event is known at the exits. -/
theorem vis_lim (hZ : IsPlanarBrownian 𝓕 Z W) (A : Set ℂ) {O : Set ℂ} (hO : IsOpen O) (r : ℝ≥0) : MeasurableSet[⨆ n, lvf hZ A n] (vis Z A O r) := by
  refine MeasurableSet.iUnion fun m => ?_
  refine (le_iSup (fun n => (lvf hZ A n : MeasurableSpace Ω)) m) _ ?_
  have h1 : MeasurableSet[𝓕 r] ({ω | (r : ℝ≥0∞) < lvt Z A m ω} ∩ {ω | Z r ω ∈ O}) := (lt_meas hZ A m r).inter ((hZ.measurable r) hO.measurableSet)
  refine ⟨(le_iSup (fun t => (𝓕 t : MeasurableSpace Ω)) r) _ h1, fun i => ?_⟩
  by_cases hi : r ≤ i
  · exact (𝓕.mono hi _ h1).inter (lvt_stop hZ A m i)
  · have e : {ω | (r : ℝ≥0∞) < lvt Z A m ω} ∩ {ω | Z r ω ∈ O} ∩ {ω | lvt Z A m ω ≤ (i : ℝ≥0∞)} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω h => hi ?_
      exact ENNReal.coe_le_coe.1 ((show (r : ℝ≥0∞) < lvt Z A m ω from h.1.1).le.trans h.2)
    show MeasurableSet[𝓕 i] ({ω | (r : ℝ≥0∞) < lvt Z A m ω} ∩ {ω | Z r ω ∈ O} ∩ {ω | lvt Z A m ω ≤ (i : ℝ≥0∞)})
    rw [e]; exact @MeasurableSet.empty _ (𝓕 i)

/-- From the exit from the level `n` on, the path visits `O` at one of the times `t k`. -/
def bad (Z : ℝ≥0 → Ω → ℂ) (A O : Set ℂ) (t : ℕ → ℝ≥0) (n : ℕ) : Set Ω := ⋃ k, {ω | lvt Z A n ω ≤ (t k : ℝ≥0∞)} ∩ vis Z A O (t k)

theorem bad_meas (hZ : IsPlanarBrownian 𝓕 Z W) (A : Set ℂ) {O : Set ℂ} (hO : IsOpen O) (t : ℕ → ℝ≥0) (n : ℕ) :
    MeasurableSet[⨆ n, lvf hZ A n] (bad Z A O t n) :=
  MeasurableSet.iUnion fun k => MeasurableSet.inter
    ((le_iSup (fun n => (lvf hZ A n : MeasurableSpace Ω)) n) _ ((lvt_stop hZ A n).measurableSet_le' (t k))) (vis_lim hZ A hO (t k))

/-- **The share of a set of exits on the bad events.** -/
theorem bad_share [IsProbabilityMeasure W] (hZ : IsPlanarBrownian 𝓕 Z W) {A O : Set ℂ} (hO : IsOpen O) (t : ℕ → ℝ≥0) {E : Set Ω}
    (h : ∀ r (G : Set Ω), MeasurableSet[𝓕 r] G → G ⊆ vis Z A O r → W (E ∩ G) ≤ ENNReal.ofReal (1 / 4) * W G) (n : ℕ) (G : Set Ω)
    (hG : MeasurableSet[lvf hZ A n] G) (hE : MeasurableSet E) : W (E ∩ (G ∩ ⋂ n, bad Z A O t n)) ≤ ENNReal.ofReal (1 / 4) * W (G ∩ ⋂ n, bad Z A O t n) := by
  have hle : (⨆ n, lvf hZ A n) ≤ mΩ := iSup_le fun n => (lvf hZ A).le n
  have mb : ∀ n, MeasurableSet (bad Z A O t n) := fun n => hle _ (bad_meas hZ A hO t n)
  have mG : MeasurableSet G := (lvf hZ A).le n _ hG
  have step : ∀ m, n ≤ m → W (E ∩ (G ∩ bad Z A O t m)) ≤ ENNReal.ofReal (1 / 4) * W (G ∩ bad Z A O t m) := fun m hm => by
    have hG' : MeasurableSet[lvf hZ A m] G := (lvf hZ A).mono hm _ hG
    have e : G ∩ bad Z A O t m = ⋃ k, (G ∩ {ω | lvt Z A m ω ≤ (t k : ℝ≥0∞)}) ∩ vis Z A O (t k) := by
      unfold bad
      rw [inter_iUnion]
      exact iUnion_congr fun k => (inter_assoc _ _ _).symm
    rw [e]
    refine first_time (𝓕 := 𝓕) (P := fun r => (G ∩ {ω | lvt Z A m ω ≤ (r : ℝ≥0∞)}) ∩ vis Z A O r) (fun r => ?_) (fun r G' h1 h2 => ?_) t
    · exact (hG'.2 r).inter (vis_meas hZ A hO r)
    · exact h r G' h1 (h2.trans inter_subset_right)
  have anti : Antitone (bad Z A O t) := fun a b hab => iUnion_mono fun k => inter_subset_inter_left _ fun ω h =>
    (show lvt Z A a ω ≤ lvt Z A b ω from exitTime_mono (lev_mono A hab)).trans h
  have l1 := tendsto_measure_iInter_atTop (μ := W) (s := fun m => E ∩ (G ∩ bad Z A O t m)) (fun m => (hE.inter (mG.inter (mb m))).nullMeasurableSet)
    (fun a b hab => inter_subset_inter_right _ (inter_subset_inter_right _ (anti hab))) ⟨0, measure_ne_top _ _⟩
  have l2 := tendsto_measure_iInter_atTop (μ := W) (s := fun m => G ∩ bad Z A O t m) (fun m => (mG.inter (mb m)).nullMeasurableSet)
    (fun a b hab => inter_subset_inter_right _ (anti hab)) ⟨0, measure_ne_top _ _⟩
  have e1 : ⋂ m, E ∩ (G ∩ bad Z A O t m) = E ∩ (G ∩ ⋂ m, bad Z A O t m) := by rw [← inter_iInter, ← inter_iInter]
  have e2 : ⋂ m, G ∩ bad Z A O t m = G ∩ ⋂ m, bad Z A O t m := (inter_iInter _ _).symm
  rw [e1] at l1
  rw [e2] at l2
  exact le_of_tendsto_of_tendsto l1 (ENNReal.Tendsto.const_mul l2 (Or.inr ENNReal.ofReal_ne_top)) ((eventually_ge_atTop n).mono step)

end IGBlueprint.Lib.N78_Mse

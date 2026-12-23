import IGBlueprint.Lib.N78_MsaApp
import IGBlueprint.Lib.N78_MsePth

/-!
# Node 78.1, the Markov step: `ApproachStep`, the end

`approachStep : ApproachStep`; with it `joinRead_two : GreenStep → FluctStep → JoinReadStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_mem_closure mem_of_lt_exitTime exitPoint_not_mem isStoppingTime_exitTime
  untopA_eq_toNNReal exitTime_le_of_not_mem)

/-- The exit from a level is before the exit from the set. -/
theorem lev_lt {A : Set ℂ} (oA : IsOpen A) (sA : A ⊆ H) {γ : ℝ≥0 → ℂ} (hγ : Continuous γ) (h0 : γ 0 ∈ A) (hf : exitTime A γ ≠ ⊤) (n : ℕ) :
    exitTime (lev A n) γ < exitTime A γ := by
  have hle : exitTime (lev A n) γ ≤ exitTime A γ := exitTime_mono (lev_sub oA sA n)
  refine lt_of_le_of_ne hle fun e => exitPoint_not_mem oA hγ hf ?_
  have e' : exitPoint A γ = exitPoint (lev A n) γ := by unfold exitPoint; rw [e]
  rw [e']
  by_cases h : γ 0 ∈ lev A n
  · exact closure_lev oA sA n (exitPoint_mem_closure (lev_open A n) hγ h (ne_top_of_le_ne_top hf hle))
  · have h1 : exitTime (lev A n) γ ≤ ((0 : ℝ≥0) : ℝ≥0∞) := exitTime_le_of_not_mem h
    have h2 : exitTime (lev A n) γ = 0 := le_antisymm h1 bot_le
    unfold exitPoint
    rw [h2]
    exact h0

/-- **Off the bad event of some level the path does not visit `O` at last.** -/
theorem off_bad {Ω : Type} {Z : ℝ≥0 → Ω → ℂ} {A O : Set ℂ} (oA : IsOpen A) (sA : A ⊆ H) (hO : IsOpen O) {t : ℕ → ℝ≥0} (ht : DenseRange t) {ω : Ω}
    (hγ : Continuous (Z · ω)) (h0 : Z 0 ω ∈ A) (hf : exitTime A (Z · ω) ≠ ⊤) {n : ℕ} (hn : ω ∉ bad Z A O t n) :
    ∃ r : ℝ≥0, (r : ℝ≥0∞) < exitTime A (Z · ω) ∧ ∀ s : ℝ≥0, r ≤ s → (s : ℝ≥0∞) < exitTime A (Z · ω) → Z s ω ∉ O := by
  have hlt := lev_lt oA sA hγ h0 hf n
  have hnt : exitTime (lev A n) (Z · ω) ≠ ⊤ := hlt.ne_top
  refine ⟨(exitTime (lev A n) (Z · ω)).toNNReal, by rw [ENNReal.coe_toNNReal hnt]; exact hlt, fun s hs1 hs2 hsO => hn ?_⟩
  obtain ⟨b, hb1, hb2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs2
  have hsb : s < b := ENNReal.coe_lt_coe.1 hb1
  have hev : ∀ᶠ u in 𝓝[>] s, Z u ω ∈ O ∧ u < b :=
    (((hγ.tendsto s).eventually (hO.mem_nhds hsO)).and (eventually_lt_nhds hsb)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hc, hcs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hsb).1 hev
  obtain ⟨k, hk⟩ := ht.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (show s < c from hc))
  have hkO := hcs hk
  obtain ⟨m, hm⟩ := ((exit_tendsto (U := A) (A := lev A) (lev_sub oA sA) (fun K => lev_compact oA sA) hγ hf).1 (t k)
    ((ENNReal.coe_lt_coe.2 hkO.2).trans hb2)).exists
  refine mem_iUnion.2 ⟨k, ?_, mem_iUnion.2 ⟨m, hm, hkO.1⟩⟩
  show exitTime (lev A n) (Z · ω) ≤ (t k : ℝ≥0∞)
  rw [← ENNReal.coe_toNNReal hnt]
  exact ENNReal.coe_le_coe.2 (hs1.trans hk.1.le)

/-- The points of exit from the levels are known at the exits. -/
theorem val_meas {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian 𝓕 Z W)
    (A : Set ℂ) (n : ℕ) : Measurable[lvf hZ A n] (stoppedValue Z (lvt Z A n)) := by
  have h1 : StronglyAdapted 𝓕 Z := fun r => (hZ.measurable r).stronglyMeasurable
  exact measurable_stoppedValue (h1.isStronglyProgressive_of_continuous hZ.continuous) (lvt_stop hZ A n)

theorem zero_meas {Ω : Type} {m : MeasurableSpace Ω} {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {ω | Tendsto (fun n => f n ω) atTop (𝓝 0)} := measurableSet_tendsto _ hf

/-- **A Brownian path which leaves `U₁ ∩ U₂` outside `U₁` is at last not much nearer to the complement of `U₂` than to that of `U₁`.** -/
theorem approachStep : ApproachStep := by
  refine ⟨kap / 4, by linarith [kap_pos], ?_⟩
  intro U₁ U₂ o₁ o₂ s₁ s₂ _ a₂ Ω mΩ W 𝓕 Z hZ x hx hZ0
  have hP := hZ.isProbabilityMeasure
  obtain ⟨ι, _, p, ρ, hp, hρ, hb, hcov⟩ := trap_cover (U₂ := U₂) o₁ s₁ s₂
  set O : Set ℂ := ⋃ i, ball (p i) (kap * ρ i) with hOd
  have hO : IsOpen O := isOpen_iUnion fun i => isOpen_ball
  set A : Set ℂ := U₁ ∩ U₂ with hAd
  have oA : IsOpen A := o₁.inter o₂
  have sA : A ⊆ H := inter_subset_left.trans s₁
  have hfin : ∀ᵐ ω ∂W, exitTime A (Z · ω) ≠ ⊤ :=
    (hZ.ae_exitTime_H_lt_top hZ0 (s₁ hx.1)).mono fun ω h => ne_top_of_le_ne_top h.ne (exitTime_mono sA)
  let t : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have ht : DenseRange t := TopologicalSpace.denseRange_denseSeq _
  let E : Set Ω := {ω | exitTime A (Z · ω) ≠ ⊤ ∧ exitPoint A (Z · ω) ∉ U₁}
  let E' : Set Ω := {ω | Tendsto (fun n => room U₁ (stoppedValue Z (lvt Z A n) ω)) atTop (𝓝 0)}
  have hle : (⨆ n, lvf hZ A n) ≤ mΩ := iSup_le fun n => (lvf hZ A).le n
  have mE' : MeasurableSet[⨆ n, lvf hZ A n] E' :=
    zero_meas fun n =>
      ((room_cont U₁).measurable.comp (val_meas hZ A n)).mono (le_iSup (fun n => (lvf hZ A n : MeasurableSpace Ω)) n) le_rfl
  have hEE : E' =ᵐ[W] E := by
    filter_upwards [hfin] with ω hf
    have hl := (exit_tendsto (U := A) (A := lev A) (lev_sub oA sA) (fun K => lev_compact oA sA) (hZ.continuous ω) hf).2
    have hv : ∀ n, stoppedValue Z (lvt Z A n) ω = exitPoint (lev A n) (Z · ω) := fun n => by
      have hnt : lvt Z A n ω ≠ ⊤ := ne_top_of_le_ne_top hf (exitTime_mono (lev_sub oA sA n))
      have h : WithTop.untopA (lvt Z A n ω) = (lvt Z A n ω).toNNReal := untopA_eq_toNNReal hnt
      exact congrArg (fun r => Z r ω) h
    have hl' : Tendsto (fun n => room U₁ (stoppedValue Z (lvt Z A n) ω)) atTop (𝓝 (room U₁ (exitPoint A (Z · ω)))) := by
      simp only [hv]
      exact ((room_cont U₁).tendsto _).comp hl
    refine propext ⟨fun h => ⟨hf, fun h' => ?_⟩, fun h => ?_⟩
    · exact ((room_pos o₁ s₁).2 h').ne' (tendsto_nhds_unique hl' h)
    · have h0 : room U₁ (exitPoint A (Z · ω)) = 0 :=
        le_antisymm (not_lt.1 fun h' => h.2 ((room_pos o₁ s₁).1 h')) (room_nonneg _ _)
      show Tendsto _ _ _
      rw [← h0]; exact hl'
  have share : ∀ r (G : Set Ω), MeasurableSet[𝓕 r] G → G ⊆ vis Z A O r → W (E' ∩ G) ≤ ENNReal.ofReal (1 / 4) * W G := fun r G hG hGv => by
    rw [measure_congr (hEE.inter (ae_eq_refl G))]
    refine fixed_times o₁ o₂ s₂ a₂ hZ hp hρ hb (fun ω h => h) r G hG fun ω h => ?_
    obtain ⟨m, hm1, hm2⟩ := mem_iUnion.1 (hGv h)
    exact ⟨(show (r : ℝ≥0∞) < lvt Z A m ω from hm1).trans_le (exitTime_mono (lev_sub oA sA m)), hm2⟩
  have hz : W (E' ∩ ⋂ n, bad Z A O t n) = 0 :=
    levy_zero (𝓖 := lvf hZ A) mE' (MeasurableSet.iInter fun n => bad_meas hZ A hO t n) (a := 1 / 4) (by norm_num) (by norm_num) fun n G hG =>
      bad_share hZ hO t share n G hG (hle _ mE')
  filter_upwards [hfin, hEE, measure_eq_zero_iff_ae_notMem.1 hz] with ω hf he hω hex
  have hω' : ω ∉ ⋂ n, bad Z A O t n := fun h => hω ⟨he.mpr ⟨hf, hex⟩, h⟩
  obtain ⟨n, hn⟩ := not_forall.1 fun h => hω' (mem_iInter.2 h)
  obtain ⟨r, hr, hs⟩ := off_bad oA sA hO ht (hZ.continuous ω) (by rw [hZ0 ω]; exact hx) hf hn
  exact ⟨r, hr, fun s h1 h2 => not_lt.1 fun h => hs s h1 h2 (hcov _ (mem_of_lt_exitTime h2).1 h)⟩

/-- `JoinReadStep` from the two parts which are left. -/
theorem joinRead_two (hG : GreenStep) (hF : FluctStep) : N78_Mco.JoinReadStep := joinRead_of hG hF approachStep

end IGBlueprint.Lib.N78_Mse

import IGBlueprint.Lib.N20_2Land
import IGBlueprint.Lib.N20_2Cont
import InteractingSLE.Spec.Sec7.ContinuityProbCollision

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-! # Node 20.2: landing in a local evolution through the first collision (IG.tex 8693-8697)

For `ρ ≤ q/2 − 4`, let `(W, V)` be a local evolution of the one-point word `.one .right x ρ`
before a horizon `τ`, with a good stop. Then almost surely every generating trace of the driver
before `τ` is at `x` at the first contact time, when that time is before `τ`
(`ae_landing_of_stop`).

Proof:
* the full continuation (`exists_continuation_of_stop`) agrees with the local evolution before
  `τ`;
* node 2.4 puts the history of the continuation killed at every rational time in `LandSet`
  (`ae_stopRuleHist_of_stageLaw` with a constant rule, `ae_histKillAt_mem_landSet`);
* at a rational time `c` strictly between the first contact and `τ`, that killed history is the
  local history killed at `c`, and `trace_eq_of_mem_landSet` reads the landing on the path.

No Galmarino rule is needed: the local horizon (in the application, the window clock at the
pole exit) need not be readable from the history. -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint InteractingSLE InteractingSLE.LawUnique

/-- The killed histories of two evolutions agreeing before a time `c` agree at lifetime `c`. -/
theorem killedHistory_eq_of_agree {nL nR : ℕ} {Ω : Type*} {W W₀ : ℝ≥0 → Ω → ℝ}
    {VL VL₀ : Fin nL → ℝ≥0 → Ω → ℝ} {VR VR₀ : Fin nR → ℝ≥0 → Ω → ℝ} {ζ ζ₀ : Ω → ℝ≥0∞}
    {ω : Ω} (hζ : ζ ω = ζ₀ ω)
    (hag : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      W t ω = W₀ t ω ∧ (∀ i, VL i t ω = VL₀ i t ω) ∧ ∀ j, VR j t ω = VR₀ j t ω) :
    killedHistory W VL VR ζ ω = killedHistory W₀ VL₀ VR₀ ζ₀ ω := by
  refine Prod.ext hζ (funext fun p => ?_)
  simp only [killedHistory]
  by_cases hp : (dyadicTime p : ℝ≥0∞) < ζ ω
  · rw [if_pos hp, if_pos (hζ ▸ hp)]
    obtain ⟨h1, h2, h3⟩ := hag _ hp
    rw [h1, funext h2, funext h3]
  · rw [if_neg hp, if_neg (hζ ▸ hp)]

/-- A rational time strictly between a real time and a larger extended time. -/
theorem exists_rat_between_coe {a : ℝ≥0} {b : ℝ≥0∞} (h : (a : ℝ≥0∞) < b) :
    ∃ r : ℚ, a < (r : ℝ).toNNReal ∧ (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < b := by
  obtain ⟨c, hac, hcb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨r, har, hrc⟩ := exists_rat_btwn (show (a : ℝ) < c from NNReal.coe_lt_coe.2
    (ENNReal.coe_lt_coe.1 hac))
  refine ⟨r, ?_, lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hcb⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (a.coe_nonneg.trans har.le)]; exact har
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (a.coe_nonneg.trans har.le)]; exact hrc.le

/-- **Landing in a local evolution with a good stop.** -/
theorem ae_landing_of_stop {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (hland : RightLanding q ρ)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {𝓘 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (Word.one .right x ρ).left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin (Word.one .right x ρ).right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {τ : Ω → ℝ≥0∞}
    (hE : Sec2.IsSLEEvolutionUpTo q (Word.one .right x ρ).xL (Word.one .right x ρ).xR
      (Word.one .right x ρ).ρL (Word.one .right x ρ).ρR Q 𝓘 W VL VR B τ)
    {T : Ω → ℝ≥0}
    (hT : IsStoppingTime (usualAugmentation 𝓘 Q) fun ω => (T ω : WithTop ℝ≥0))
    (hT0 : ∀ ω, 0 < T ω) (hTτ : ∀ᵐ ω ∂Q, (T ω : ℝ≥0∞) < τ ω)
    (hgood : ∀ᵐ ω ∂Q, Sec2.Assembly2.GoodWord (Word.one .right x ρ).ρL (Word.one .right x ρ).ρR
      (Sec2.Assembly2.contWord W VL VR T ω))
    (h0 : 0 < (Word.one .right x ρ).right.length) :
    ∀ᵐ ω ∂Q, ∀ τc : ℝ≥0, (τc : ℝ≥0∞) < τ ω → VR ⟨0, h0⟩ τc ω = W τc ω →
      (∀ v < τc, VR ⟨0, h0⟩ v ω ≠ W v ω) →
      ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (τ ω) η → η τc = x := by
  have hwo := N1_3.ordered_right hx.le ρ
  obtain ⟨𝓖, W₀, VL₀, VR₀, B₀, ζ₀, hG, hag, -⟩ :=
    exists_continuation_of_stop hq hE hT hT0 hTτ hgood
  have href : ∀ r : ℚ, ∀ᵐ ω ∂Q, killedHistory W₀ VL₀ VR₀
      (fun ω => min (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) (ζ₀ ω)) ω ∈
        LandSet (Word.one .right x ρ) x := fun r =>
    ae_stopRuleHist_of_stageLaw hq hwo (R := fun _ => (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞))
      measurable_const (measurableSet_landSet _)
      (ae_histKillAt_mem_landSet hq hx hland measurable_const) hG
  filter_upwards [hag, ae_all_iff.2 href, hE.ae_path] with ω ⟨hτζ, hagω⟩ hL hp τc hτc hz hne η hη
  obtain ⟨r, hτr, hrτ⟩ := exists_rat_between_coe hτc
  set c : ℝ≥0 := (r : ℝ).toNNReal with hc
  have hmin : min (c : ℝ≥0∞) (ζ₀ ω) = c := min_eq_left (hrτ.le.trans hτζ)
  have hmem : killedHistory W VL VR (fun _ => (c : ℝ≥0∞)) ω ∈ LandSet (Word.one .right x ρ) x := by
    rw [killedHistory_eq_of_agree (W₀ := W₀) (VL₀ := VL₀) (VR₀ := VR₀)
      (ζ₀ := fun ω => min (c : ℝ≥0∞) (ζ₀ ω)) hmin.symm fun t ht => hagω t (ht.trans hrτ)]
    exact hL r
  have hIic : ∀ {f : ℝ≥0 → ℝ}, ContinuousOn f {t | (t : ℝ≥0∞) < τ ω} →
      Continuous fun t => f (min t c) := fun {f} hf =>
    (hf.mono fun s (hs : s ≤ c) => lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hrτ).comp_continuous
      (continuous_id.min continuous_const) fun t => min_le_right t c
  have hmc : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (c : ℝ≥0∞) → min t c = t := fun t ht =>
    min_eq_left (ENNReal.coe_lt_coe.1 ht).le
  have hτc' : (τc : ℝ≥0∞) < (c : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hτr
  refine trace_eq_of_mem_landSet h0 (V := fun _ => (c : ℝ≥0∞)) hmem
    (gW := fun t => W (min t c) ω) (gV := fun t => VR ⟨0, h0⟩ (min t c) ω)
    (hIic hp.continuousOn_w) (hIic (hp.continuousOn_vR _))
    (by simp only [min_eq_left (zero_le : (0 : ℝ≥0) ≤ c)]; exact hp.w_zero)
    (by simp only [min_eq_left (zero_le : (0 : ℝ≥0) ≤ c)]; exact hp.vR_zero _)
    (fun t ht => by simp only [hmc t ht]) (fun t ht => by simp only [hmc t ht]) ?_ hτc'
    (by simp only [hmc τc hτc']; exact hz)
    (fun v hv => by simp only [hmc v ((ENNReal.coe_lt_coe.2 hv).trans hτc')]; exact hne v hv)
  exact Sec7.IsGeneratingTrace.congr_lt (hη.mono_horizon hrτ.le) fun t ht => by
    simp only [hmc t ht]

end IGBlueprint.Lib.N20_2

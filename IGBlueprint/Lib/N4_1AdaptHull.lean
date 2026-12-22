import InteractingSLE.Spec.ZhanGT4.A1MargImg
import InteractingSLE.Spec.Exist.StagedLaw2Flow
import IGBlueprint.Lib.N4_1AdaptLim

/-! # Node 4.1, the adapted image: random hulls

A family of hulls `K ω`, `ω ∈ G`, whose hits by compact subsets of `ℍ` are events, has a measurable
mapping-out function at fixed points (`measurable_mapOut`) and a measurable half-plane capacity
(`measurable_hcapSet`). The hits of the hull of a random continuous driver at a random time are
events (`measurableSet_hit_time`). -/

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Adapt

open InteractingSLE
open QuantumZipper (H fwdHull fwdMap IsForwardSol)

section Hull

variable {Ω : Type*} [MeasurableSpace Ω] {G : Set Ω} {K : Ω → Set ℂ}

open scoped Classical in
/-- The hull on the event `G`, empty off it. -/
def onEv (G : Set Ω) (K : Ω → Set ℂ) (ω : Ω) : Set ℂ := if ω ∈ G then K ω else ∅

omit [MeasurableSpace Ω] in
theorem onEv_of_mem {ω : Ω} (h : ω ∈ G) : onEv G K ω = K ω := by simp [onEv, h]

omit [MeasurableSpace Ω] in
theorem onEv_of_notMem {ω : Ω} (h : ω ∉ G) : onEv G K ω = ∅ := by simp [onEv, h]

variable (hG : MeasurableSet G) (hK : ∀ ω ∈ G, IsHPHull (K ω))
  (hit : ∀ L : Set ℂ, IsCompact L → L ⊆ H → MeasurableSet {ω | ω ∈ G ∧ (L ∩ K ω).Nonempty})
include hK hit

theorem isDyadicHit_onEv : Restart.IsDyadicHitMeasurable fun ω => closure (onEv G K ω) := by
  refine ZhanGT4.A1Marg.isDyadicHitMeasurable_closure_of_hits (fun L hL hLH => ?_) fun ω => ?_
  · refine (hit L hL hLH).congr ?_
    ext ω
    by_cases hω : ω ∈ G
    · simp [onEv_of_mem hω, hω]
    · simp [onEv_of_notMem hω, hω]
  · by_cases hω : ω ∈ G
    · rw [onEv_of_mem hω]; exact (hK ω hω).1
    · rw [onEv_of_notMem hω]; exact empty_subset _

omit [MeasurableSpace Ω] hit in
theorem isCompact_onEv (ω : Ω) : IsCompact (closure (onEv G K ω)) := by
  by_cases hω : ω ∈ G
  · rw [onEv_of_mem hω]; exact (hK ω hω).2.1.isCompact_closure
  · rw [onEv_of_notMem hω, closure_empty]; exact isCompact_empty

omit [MeasurableSpace Ω] hit in
theorem isPreconnected_onEv (ω : Ω) :
    IsPreconnected (closure (onEv G K ω) ∪ Restart.lowerHalf) := by
  by_cases hω : ω ∈ G
  · rw [onEv_of_mem hω]
    have h := (hK ω hω).isPreconnected_union_lowerHalf.closure
    rw [closure_union, (InteractingSLE.isClosed_lowerHalf).closure_eq] at h
    exact h
  · rw [onEv_of_notMem hω, closure_empty, empty_union]
    exact InteractingSLE.isPreconnected_lowerHalf

omit [MeasurableSpace Ω] hit in
theorem fillH_onEv {ω : Ω} (hω : ω ∈ G) : fillH (closure (onEv G K ω)) = K ω := by
  rw [onEv_of_mem hω]
  have h1 : fillH (closure (K ω)) = fillH (K ω) := fillH_congr (by rw [closure_closure])
  rw [h1]
  exact (hK ω hω).fillH_eq

include hG

theorem measurableSet_dom (z : ℂ) : MeasurableSet {ω | ω ∈ G ∧ z ∈ H \ K ω} := by
  have heq : {ω | ω ∈ G ∧ z ∈ H \ K ω} = G ∩ {ω | z ∈ H \ fillH (closure (onEv G K ω))} := by
    ext ω
    constructor
    · rintro ⟨hω, hz⟩
      exact ⟨hω, by rwa [mem_ofPred_eq, fillH_onEv hK hω]⟩
    · rintro ⟨hω, hz⟩
      rw [mem_ofPred_eq, fillH_onEv hK hω] at hz
      exact ⟨hω, hz⟩
  rw [heq]
  exact hG.inter (Restart.measurableSet_mem_H_diff_fillH (isDyadicHit_onEv hK hit)
    (isCompact_onEv hK) z)

/-- **The mapping-out function of a random hull is measurable** at fixed points of its domain. -/
theorem measurable_mapOut (z : ℂ) : Measurable ({ω | ω ∈ G ∧ z ∈ H \ K ω}.indicator fun ω =>
    ConformalImage.mapOut (K ω) z) := by
  have heq : ({ω | ω ∈ G ∧ z ∈ H \ K ω}.indicator fun ω => ConformalImage.mapOut (K ω) z) =
      G.indicator ({ω | z ∈ H \ fillH (closure (onEv G K ω))}.indicator
        fun ω => ConformalImage.mapOut (fillH (closure (onEv G K ω))) z) := by
    funext ω
    by_cases hω : ω ∈ G
    · have hf := fillH_onEv hK hω
      by_cases hz : z ∈ H \ K ω
      · have h1 : ω ∈ {ω | z ∈ H \ fillH (closure (onEv G K ω))} := by
          rw [mem_ofPred_eq, hf]; exact hz
        rw [indicator_of_mem (show ω ∈ {ω | ω ∈ G ∧ z ∈ H \ K ω} from ⟨hω, hz⟩),
          indicator_of_mem hω, indicator_of_mem h1, hf]
      · have h1 : ω ∉ {ω | z ∈ H \ fillH (closure (onEv G K ω))} := by
          rw [mem_ofPred_eq, hf]; exact hz
        rw [indicator_of_notMem (fun h => hz h.2), indicator_of_mem hω, indicator_of_notMem h1]
    · rw [indicator_of_notMem (fun h => hω h.1), indicator_of_notMem hω]
  rw [heq]
  exact (Restart.measurable_indicator_mapOut (isDyadicHit_onEv hK hit) (isCompact_onEv hK)
    (isPreconnected_onEv hK) z).indicator hG

/-- **The capacity of a random hull is measurable.** -/
theorem measurable_hcapSet :
    Measurable (G.indicator fun ω => ConformalImage.hcapSet (K ω)) := by
  refine measurable_indicator_of_tendsto hG (u := fun (n : ℕ) ω => (n : ℝ) * ((n : ℝ) -
    ({ω | ω ∈ G ∧ ((n : ℝ) * I : ℂ) ∈ H \ K ω}.indicator (fun ω =>
      ConformalImage.mapOut (K ω) ((n : ℝ) * I)) ω).im)) (fun n => ?_) fun ω hω => ?_
  · exact measurable_const.mul (measurable_const.sub
      (Complex.measurable_im.comp (measurable_mapOut hG hK hit _)))
  · refine (ZhanGT4.A1Marg.tendsto_hcapSet (hK ω hω)).congr' ?_
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 (hK ω hω).2.1
    filter_upwards [eventually_gt_atTop ⌈max R 0⌉₊] with n hn
    have hn' : max R 0 < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    have hmem : ((n : ℝ) * I : ℂ) ∈ H \ K ω := by
      refine ⟨?_, fun h => ?_⟩
      · show 0 < ((n : ℝ) * I : ℂ).im
        simpa using (le_max_right R 0).trans_lt hn'
      · have h2 := mem_closedBall_zero_iff.1 (hR h)
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg n)] at h2
        exact absurd (h2.trans (le_max_left R 0)) (not_le.2 hn')
    rw [indicator_of_mem (show ω ∈ {ω | ω ∈ G ∧ ((n : ℝ) * I : ℂ) ∈ H \ K ω} from ⟨hω, hmem⟩)]

end Hull

/-! ### The hull of a random driver at a random time -/

section Flow

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}

theorem measurableSet_hit_time (hWc : ∀ ω, Continuous (W · ω)) (hWm : ∀ u, Measurable (W u))
    (hτ : Measurable τ) {L : Set ℂ} (hL : IsCompact L) (hLH : L ⊆ H) :
    MeasurableSet {ω | (L ∩ fwdHull (fun s : ℝ => W s.toNNReal ω) (τ ω)).Nonempty} := by
  have h := ZhanGT4.A1Marg.measurableSet_hit_stop (ζ := fun _ : Ω => (⊤ : ℝ≥0∞))
    (fun ω => (hWc ω).continuousOn) hWm measurable_const hL hLH
  refine ((hτ.prodMk measurable_id) h).congr ?_
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, id, ENNReal.coe_lt_top, true_and]
  rfl

/-- The flow of a random driver at a random time is measurable at a fixed point, and so is the event
that the point is off the hull. -/
theorem measurable_flow_time (hWc : ∀ ω, Continuous (W · ω)) (hW0 : ∀ ω, W 0 ω = 0)
    (hWm : ∀ u, Measurable (W u)) (hτ : Measurable τ) (z : ℂ) (hz : z ∈ H) :
    Measurable (fun ω => fwdMap (fun s : ℝ => W s.toNNReal ω) (τ ω) z) ∧
      MeasurableSet {ω | z ∉ fwdHull (fun s : ℝ => W s.toNNReal ω) (τ ω)} := by
  have h := InteractingSLE.Exist.StagedLaw.measurable_fwdMap_param
    (W := fun ω (s : ℝ) => W s.toNNReal ω) (fun ω => (hWc ω).comp continuous_real_toNNReal)
    (fun t => hWm _) (fun ω => by simp only [Real.toNNReal_zero, hW0 ω])
    (τ := fun ω => (τ ω : ℝ)) (measurable_coe_nnreal_real.comp hτ) (fun ω => (τ ω).2)
    (y := fun _ => z) measurable_const
  refine ⟨h.1, h.2.congr ?_⟩
  ext ω
  exact ZhanGT4.A1Marg.alive_iff_notMem_family (D := fun ω (s : ℝ) => W s.toNNReal ω)
    (fun ω => (hWc ω).comp continuous_real_toNNReal) (τ ω).2 hz

theorem measurable_at_time (hWc : ∀ ω, Continuous (W · ω)) (hWm : ∀ u, Measurable (W u))
    (hτ : Measurable τ) : Measurable fun ω => W (τ ω) ω := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := W) hWc hWm
  exact h.comp (hτ.prodMk measurable_id)

end Flow

end IGBlueprint.Lib.N4_1Adapt

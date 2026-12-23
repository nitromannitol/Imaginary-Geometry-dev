import IGBlueprint.Lib.N38_6FinDefs
import IGBlueprint.Lib.N23_1DiskAccess
import IGBlueprint.Lib.N23_1FinFold
import IGBlueprint.Lib.N28_1FinRadGood
import IGBlueprint.Lib.N28_1FinClose

/-!
# Node 38.6: the disk statement passes from early later parts to the whole path

Let `z` be a visited point other than the start. It is off the path up to some time `ε > 0`. For `τ < ε` its visits are visits
after `τ`; in the chart at `τ` they are visits of one point, since an interior point has one preimage and a point of the circle
off the past path has one access (`radial_access_subsingleton`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

variable {W : Angle}

theorem cis_ne_D (w : ℝ) : cis w ∉ D := fun h => by
  have := mem_ball_zero_iff.1 h
  rw [norm_cis] at this
  exact lt_irrefl _ this

/-- The path starts at the driver. -/
theorem tip_zero (hA : AllGen W) : radialTip W 0 = cis (W 0) := by
  rw [← radialCoverTip_exp hA.cont (hA.gen0 0), radialCoverTip_zero hA.cont (hA.gen0 0), N23_1Fin.cis_eq_exp, mul_comm]

/-- The path read in the chart at `τ`. -/
theorem tip_split (hA : AllGen W) {τ t : ℝ≥0} (h : τ ≤ t) :
    radialTip W t = radialInv W τ (radialTip (shiftW W τ) (t - τ)) := by
  have := RadSew.radialTip_add hA.cont (s := τ) (r := t - τ) (hA.gen0 τ).1 (hA.gen τ (t - τ)).1
  rwa [add_tsub_cancel_of_le h] at this

theorem tip_closure' (hA : AllGen W) (t : ℝ≥0) : radialTip W t ∈ D ∨ radialTip W t ∈ circle :=
  N28_1Fin.closure_D_cases (N23_1Fin.tip_mem_closure hA.cont (hA.gen0 t))

/-- **One point in the chart.** -/
theorem pull (hA : AllGen W) {τ : ℝ≥0} {z : ℂ} (hz : ∀ s ≤ τ, radialTip W s ≠ z) {t t' : ℝ≥0}
    (ht : radialTip W t = z) (ht' : radialTip W t' = z) :
    radialTip (shiftW W τ) (t - τ) = radialTip (shiftW W τ) (t' - τ) ∧
      (z ∈ D → radialTip (shiftW W τ) (t - τ) ∈ D) ∧ (z ∈ circle → radialTip (shiftW W τ) (t - τ) ∈ circle) := by
  have hg := hA.gen0 τ
  have hA' := N28_1Fin.allGen_shift hA τ
  have hlt : ∀ {u : ℝ≥0}, radialTip W u = z → τ ≤ u := fun {u} hu => by
    by_contra h
    exact hz u (not_le.1 h).le hu
  have hinv : ∀ {u : ℝ≥0}, radialTip W u = z → radialInv W τ (radialTip (shiftW W τ) (u - τ)) = z := fun {u} hu => by
    rw [← tip_split hA (hlt hu), hu]
  have hK : z ∉ radialTip W '' Icc 0 τ := by
    rintro ⟨s, hs, he⟩
    exact hz s hs.2 he
  have hD : z ∈ D → ∀ {u : ℝ≥0}, radialTip W u = z → radialTip (shiftW W τ) (u - τ) ∈ D := fun h u hu => by
    refine (tip_closure' hA' _).resolve_right fun hc => ?_
    have h1 := N23_1Fin.frontier_subset_traceSet hg hA.tip0.continuousOn (radialInv_circle_mem_frontier hA.cont hg hc)
    rw [hinv hu] at h1
    rcases h1 with h1 | h1
    · have h2 := mem_ball_zero_iff.1 h
      rw [mem_sphere_zero_iff_norm.1 h1] at h2
      exact lt_irrefl _ h2
    · exact hK h1
  have hC : z ∈ circle → ∀ {u : ℝ≥0}, radialTip W u = z → radialTip (shiftW W τ) (u - τ) ∈ circle := fun h u hu => by
    refine (tip_closure' hA' _).resolve_left fun hc => ?_
    have h1 := hg.2.2.1.mapsTo hc
    rw [hinv hu] at h1
    have h2 := mem_ball_zero_iff.1 (RadSew.radialDomain_subset_D h1)
    rw [mem_sphere_zero_iff_norm.1 h] at h2
    exact lt_irrefl _ h2
  refine ⟨?_, fun h => hD h ht, fun h => hC h ht⟩
  rcases (by rw [← ht]; exact tip_closure' hA t : z ∈ D ∨ z ∈ circle) with h | h
  · exact hg.2.2.1.injOn (hD h ht) (hD h ht') ((hinv ht).trans (hinv ht').symm)
  · refine radial_access_subsingleton hA.cont hg (isCompact_Icc.image hA.tip0) ?_ ?_ hg.2.2.2.2.2 h hK
      ⟨hC h ht, hinv ht⟩ ⟨hC h ht', hinv ht'⟩
    · exact (isConnected_Icc bot_le).image _ hA.tip0.continuousOn
    · refine ⟨radialTip W 0, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩, ?_⟩
      rw [tip_zero hA]
      exact mem_sphere_zero_iff_norm.2 (norm_cis _)

/-- The visits after `τ`. -/
theorem vis_pull (hA : AllGen W) {τ : ℝ≥0} {z : ℂ} (hz : ∀ s ≤ τ, radialTip W s ≠ z) {k : ℕ} (h : Vis W (k + 1) z) :
    ∃ z', radialInv W τ z' = z ∧ (z ∈ D → z' ∈ D) ∧ (z ∈ circle → z' ∈ circle) ∧ Vis (shiftW W τ) (k + 1) z' := by
  obtain ⟨t, htm, ht⟩ := h
  have hle : ∀ i, τ ≤ t i := fun i => by
    by_contra h
    exact hz _ (not_le.1 h).le (ht i)
  refine ⟨radialTip (shiftW W τ) (t 0 - τ), ?_, (pull hA hz (ht 0) (ht 0)).2.1, (pull hA hz (ht 0) (ht 0)).2.2,
    fun i => t i - τ, fun i j hij => tsub_lt_tsub_right_of_le (hle i) (htm hij), fun i => (pull hA hz (ht i) (ht 0)).1⟩
  rw [← tip_split hA (hle 0), ht 0]

/-- A point other than the start is missed for a while. -/
theorem exists_miss (hA : AllGen W) {z : ℂ} (hz : z ≠ cis (W 0)) : ∃ ε > 0, ∀ s < ε, radialTip W s ≠ z := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ≥0), radialTip W s ≠ z :=
    hA.tip0.continuousAt.eventually_ne (by rw [tip_zero hA]; exact hz.symm)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε.toNNReal, Real.toNNReal_pos.2 hε, fun s hs => h ?_⟩
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
  exact Real.lt_toNNReal_iff_coe_lt.1 hs

/-- **`BackStep` holds.** -/
theorem backStep : BackStep := by
  intro W hA m h
  refine ⟨fun z hz hz0 hv => ?_, ?_, fun z hz hz0 hv => ?_⟩
  · obtain ⟨ε, hε, hm⟩ := exists_miss hA (fun h => cis_ne_D (W 0) (by rw [← h]; exact hz))
    obtain ⟨τ, hτ, hM⟩ := h ε hε
    obtain ⟨z', h1, h2, -, h3⟩ := vis_pull hA (fun s hs => hm s (hs.trans_lt hτ)) hv
    refine hM.upper z' (h2 hz) (fun h0 => hz0 ?_) h3
    rw [← h1, h0, IGBlueprint.Lib.radialInv_zero (RadSew.contW hA.cont τ)]
  · obtain ⟨τ, -, hM⟩ := h 1 one_pos
    obtain ⟨z', hz', h0, t, htm, ht⟩ := hM.reach
    have hW := RadSew.contW hA.cont τ
    refine ⟨radialInv W τ z', RadSew.radialInv_mem_D hA.cont hz', fun he => h0 ?_, fun i => τ + t i,
      fun i j hij => by simpa using htm hij, fun i => ?_⟩
    · exact RadGen.injOn_radialInv hW hz' (mem_ball_self one_pos) (he.trans (IGBlueprint.Lib.radialInv_zero hW).symm)
    · rw [tip_split hA le_self_add, add_tsub_cancel_left, ht i]
  · obtain ⟨ε, hε, hm⟩ := exists_miss hA hz0
    obtain ⟨τ, hτ, hM⟩ := h ε hε
    obtain ⟨z', h1, -, h2, h3⟩ := vis_pull hA (fun s hs => hm s (hs.trans_lt hτ)) hv
    refine hM.rim z' (h2 hz) (fun h0 => hm τ hτ ?_) h3
    rw [← h1, h0]
    simp [radialTip, RadSew.shiftW]

end IGBlueprint.Lib.N38_6Fin

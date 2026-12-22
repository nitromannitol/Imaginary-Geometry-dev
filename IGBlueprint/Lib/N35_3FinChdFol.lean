import IGBlueprint.Lib.N35_3FinChdDefs

/-!
# Node 35.3: a branch passes through the cuts of a second branch at which the targets are together
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- A cut at a radial time is an initial part of the branch. -/
theorem cut_part35 {r : Radial} (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    {v : ℂ} (hv : v ∈ H) (q : ℝ≥0) :
    ∃ a ∈ unitInterval, (r.path.map (diskToHalf v)).part 0 a = radialCut35 r v q := by
  obtain ⟨hm, hc⟩ := map_path35 r hr v hv
  obtain ⟨φ, hmo, hsur, hφ⟩ := N5_2Fin.exists_clock hc
  have h0 : 0 ≤ (q:ℝ) := q.coe_nonneg
  have hx : (q:ℝ)/(1+q) ∈ unitInterval :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  refine ⟨φ ⟨_, hx⟩, (φ _).2, ?_⟩
  rw [hm, part_zero_ofFun35 hc hmo hsur hφ ⟨_, hx⟩, (radialCut_eq35 r hr v hv q).2]
  rfl

/-- Two targets in the domain of the centre at the time of a cut are together. -/
theorem available_of_dom35 {r : Radial} (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    {v u : ℂ} (hv : v ∈ H) (hu : u ∈ H) {q : ℝ≥0} (hz : (u-v)/(u-star v) ∈ r.dom q) {a : ℝ}
    (ha : (r.path.map (diskToHalf v)).part 0 a = radialCut35 r v q) :
    availableTogether half (pt v) (pt u) (r.path.map (diskToHalf v)) a := by
  have hgen : diskGenerated r.W q := hr.2.1.2 q (by rw [hr.1]; exact ENNReal.coe_lt_top)
  have hdom : r.dom q = connectedComponentIn (D \ radialTip r.W '' Icc 0 q) 0 := hgen.2.2.2.2.2
  have hinj : Function.Injective fun z => diskToHalf v (pt z) :=
    (N59_2.diskToHalf_injective hv).comp OnePoint.coe_injective
  have hcont : Continuous fun z => diskToHalf v (pt z) :=
    (N59_2.diskToHalf_continuous hv).comp OnePoint.continuous_coe
  have hchart : ∀ z ∈ D, diskToHalf v (pt z) = pt (diskChart v z) := fun z hz =>
    diskToHalf_coe35 v z fun h => one_sub_ne hz (by rw [h, sub_self])
  have h0 : (0:ℂ) ∈ r.dom q := by
    rw [hdom]
    refine mem_connectedComponentIn ?_
    by_contra hn
    rw [hdom, connectedComponentIn_eq_empty hn] at hz
    exact hz
  set B := ((r.path.map (diskToHalf v)).part 0 a).trace with hB
  have hBe : B = (fun z => diskToHalf v (pt z)) '' (r.tip '' Icc 0 q) := by
    rw [hB, ha, trace_radialCut35 hr hv]
  have hsub : (fun z => diskToHalf v (pt z)) '' r.dom q ⊆ half \ B := by
    rintro _ ⟨z, hz', rfl⟩
    have h1 : z ∈ D \ radialTip r.W '' Icc 0 q := connectedComponentIn_subset _ _ (hdom ▸ hz')
    refine ⟨⟨_, diskChart_mem hv h1.1, (hchart z h1.1).symm⟩, ?_⟩
    rw [hBe]
    rintro ⟨y, hy, he⟩
    exact h1.2 (hinj he ▸ hy)
  have hvm : pt v ∈ (fun z => diskToHalf v (pt z)) '' r.dom q := ⟨0, h0, diskToHalf_zero35 v⟩
  have hum : pt u ∈ (fun z => diskToHalf v (pt z)) '' r.dom q := by
    refine ⟨_, hz, ?_⟩
    show diskToHalf v (pt (halfChart v u)) = pt u
    rw [hchart _ (halfChart_mem hv hu), disk_half hv hu]
  have hpre : IsPreconnected ((fun z => diskToHalf v (pt z)) '' r.dom q) := by
    rw [hdom]
    exact isPreconnected_connectedComponentIn.image _ hcont.continuousOn
  have hA := hpre.subset_connectedComponentIn hvm hsub
  exact ⟨(hsub hvm).2, (hsub hum).2, _, ⟨pt v, hsub hvm, rfl⟩, subset_closure (hA hvm), subset_closure (hA hum)⟩

/-- **A branch passes through the cuts of a second branch at which the targets are together.** -/
theorem diskFollow35_of (hdd : DiskDisk35) : DiskFollow35 := by
  intro K w hK hw v u hv hu hne hiv hiu
  filter_upwards [hdd K w hK hw v u hv hu hne hiv hiu, hiv.2.2.2.2.2] with h hadv hr
  intro r q hz
  obtain ⟨t, ht, s, hs, he, hn⟩ := max35 half (pt v) (pt u) _ _ hadv
  obtain ⟨a, ha, hcut⟩ := cut_part35 hr hv q
  have hav := available_of_dom35 hr hv hu hz hcut
  have hat : a ≤ t := by
    by_contra hc
    exact hn (available_mono half _ _ _ ht.1 (not_le.1 hc).le ha.2 hav)
  have hx : a/t ∈ unitInterval := ⟨div_nonneg ha.1 ht.1, div_le_one_of_le₀ hat ht.1⟩
  have hta : t*(a/t) = a := by
    rcases eq_or_ne t 0 with h0 | h0
    · rw [h0] at hat ⊢
      rw [zero_mul]; exact le_antisymm ha.1 hat
    · exact mul_div_cancel₀ a h0
  refine ⟨s*(a/t), ⟨mul_nonneg hs.1 hx.1, (mul_le_of_le_one_right hs.1 hx.2).trans hs.2⟩, ?_⟩
  rw [← N35_3Zer.part_part _ hs hx, ← he, N35_3Zer.part_part _ ht hx, hta]
  exact hcut

end IGBlueprint.Lib.N35_3

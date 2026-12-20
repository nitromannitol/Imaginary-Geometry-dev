import IGBlueprint.Lib.N23_1DiskAccess
import IGBlueprint.Lib.N23_1AccessRead
import IGBlueprint.Lib.RadSewC

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- Disk ODE solutions up to a fixed capacity use only the driver on
that capacity interval. -/
theorem diskSol_eq_of_prefix {W W' : Angle} {s : ℝ≥0} (h : EqOn W W' (Iic s)) (z : ℂ) :
    DiskSol W s z = DiskSol W' s z := by
  funext f
  apply propext
  have he {u : ℝ} (hu : u ∈ Icc 0 (s : ℝ)) : W u.toNNReal = W' u.toNNReal :=
    h (Real.toNNReal_le_iff_le_coe.2 hu.2)
  constructor
  · rintro ⟨h0,hD,hd⟩
    exact ⟨h0,hD,fun u hu => by rw [← he hu]; exact hd u hu⟩
  · rintro ⟨h0,hD,hd⟩
    exact ⟨h0,hD,fun u hu => by rw [he hu]; exact hd u hu⟩

theorem radialDomain_eq_of_prefix {W W' : Angle} {s : ℝ≥0} (h : EqOn W W' (Iic s)) :
    radialDomain W s = radialDomain W' s := by
  ext z
  change (∃ f, DiskSol W s z f) ↔ ∃ f, DiskSol W' s z f
  rw [diskSol_eq_of_prefix h z]

theorem radialMap_eq_of_prefix {W W' : Angle} {s : ℝ≥0} (h : EqOn W W' (Iic s)) :
    radialMap W s = radialMap W' s := by
  funext z
  unfold radialMap
  rw [diskSol_eq_of_prefix h z]

theorem radialInv_eq_of_prefix {W W' : Angle} {s : ℝ≥0} (h : EqOn W W' (Iic s)) :
    radialInv W s = radialInv W' s := by
  unfold radialInv
  rw [radialDomain_eq_of_prefix h,radialMap_eq_of_prefix h]

theorem diskGenerated_of_prefix {W W' : Angle} {s : ℝ≥0} (h : EqOn W W' (Iic s))
    (hg : diskGenerated W s) : diskGenerated W' s := by
  have htip : radialTip W '' Icc 0 s = radialTip W' '' Icc 0 s := by
    apply image_congr
    intro u hu
    unfold radialTip
    rw [radialInv_eq_of_prefix (h.mono (Iic_subset_Iic.2 hu.2)),h hu.2]
  unfold diskGenerated at hg ⊢
  rw [← radialDomain_eq_of_prefix h,← radialMap_eq_of_prefix h,← radialInv_eq_of_prefix h,← htip]
  exact hg

/-- At capacity zero the actual closed-disk inverse is the identity
on the original boundary. -/
theorem radialTip_at_zero {W : Angle} (hg : diskGenerated W 0) :
    radialTip W 0 = cis (W 0) := by
  have hEq {z : ℂ} (hz : z ∈ D) : radialInv W 0 z = z := by
    have hD := hg.2.2.1.mapsTo hz
    obtain ⟨f,hf⟩ := hD
    have he : radialMap W 0 (radialInv W 0 z) = radialInv W 0 z := by
      exact (Classical.epsilon_spec (show ∃ f, DiskSol W 0 (radialInv W 0 z) f from ⟨f,hf⟩)).1
    exact he.symm.trans (hg.2.2.2.1.1 hz)
  have hn := mem_sphere_zero_iff_norm.1 (SectorSeparation.cis_mem_circle (W 0))
  have hlim := N20_2.tendsto_radialInv hg hn
  have hlim' : Tendsto (fun n : ℕ => radialInv W 0 (N20_2.rseq (cis (W 0)) n)) atTop (𝓝 (cis (W 0))) :=
    (N20_2.tendsto_rseq _).congr fun n => (hEq (N20_2.rseq_mem hn n)).symm
  exact tendsto_nhds_unique hlim hlim'

/-- If a fixed circle point is hit later but has not yet been visited
by the cut, it has exactly one access from the surviving disk. -/
theorem exists_unique_access_before_hit {W : Angle} (hc : Continuous W)
    (htip : Continuous (radialTip W)) (hg : ∀ t, diskGenerated W t)
    {s t : ℝ≥0} (hst : s ≤ t) {y : ℂ} (hy : y ∈ circle)
    (hnot : ∀ u ≤ s, radialTip W u ≠ y) (hhit : radialTip W t = y) :
    ∃! z : ℂ, z ∈ circle ∧ radialInv W s z = y := by
  let K := radialTip W '' Icc 0 s
  have hKc : IsCompact K := isCompact_Icc.image htip
  have hKconn : IsConnected K := (isConnected_Icc zero_le).image _ htip.continuousOn
  have hanchor : ∃ z ∈ K, z ∈ circle := by
    refine ⟨radialTip W 0,⟨0,⟨le_rfl,bot_le⟩,rfl⟩,?_⟩
    rw [radialTip_at_zero (hg 0)]
    exact SectorSeparation.cis_mem_circle _
  have hyK : y ∉ K := by
    rintro ⟨u,hu,he⟩
    exact hnot u hu.2 he
  have hU : radialDomain W s = connectedComponentIn (D \ K) 0 := (hg s).2.2.2.2.2
  have hreach : y ∈ closure (radialDomain W s) := by
    rw [← hhit]
    exact closure_mono (N20_2.radialDomain_anti hst) (N20_2.radialTip_mem_closure (hg t))
  have hyU : pt y ∉ pt '' radialDomain W s := by
    rintro ⟨z,hz,he⟩
    have hn := mem_ball_zero_iff.1 (N20_2.mem_D_of_mem hz)
    rw [OnePoint.coe_injective he,mem_sphere_zero_iff_norm.1 hy] at hn
    linarith
  obtain ⟨z,hz,hread⟩ := N24_5Ray.exists_access (extended_radialInv hc (hg s))
    (image_closure_subset_closure_image OnePoint.continuous_coe ⟨y,hreach,rfl⟩) hyU
  have hzc : z ∈ circle := by rwa [D,frontier_ball _ one_ne_zero] at hz
  have hzy : radialInv W s z = y := OnePoint.coe_injective hread
  have hsub := radial_access_subsingleton hc (hg s) hKc hKconn hanchor hU hy hyK
  exact ⟨z,⟨hzc,hzy⟩,fun a ha => hsub ha ⟨hzc,hzy⟩⟩

/-- The access readout at a cut is a function of the stopped driver
trajectory and recovers the unique original-circle access. -/
theorem accessRead_stopped_eq {W : Angle} (hc : Continuous W) {s : ℝ≥0} (hg : diskGenerated W s)
    {y z : ℂ} (hz : z ∈ circle) (he : radialInv W s z = y)
    (hu : {a ∈ circle | radialInv W s a = y}.Subsingleton) :
    accessRead s y (fun t => W (min t s)) = z := by
  let W' : Angle := fun t => W (min t s)
  have hW : Continuous W' := hc.comp (continuous_id.min continuous_const)
  have hprefix : EqOn W W' (Iic s) := by
    intro t ht
    change W t = W (min t s)
    rw [min_eq_left (show t ≤ s from ht)]
  have hg' := diskGenerated_of_prefix hprefix hg
  have hinv := radialInv_eq_of_prefix hprefix
  apply accessRead_eq hW hg' hz
  · rwa [← hinv]
  · rwa [← hinv]

end IGBlueprint.Lib.N23_1

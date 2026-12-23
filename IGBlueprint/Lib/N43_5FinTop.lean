import IGBlueprint.Lib.N43_5FinAsm
import IGBlueprint.Lib.N43_5FinBnk
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N15_3Access

/-!
# Node 43.5: `TopStep`, the chart of a component

The complement `F` of the open part on the sphere is a locally connected continuum, and `F` without the seed is connected. So the seed
has at most one access from a component (`accesses_le`), and this access is put at the pole of the half-plane. At a finite real point
the boundary value then misses one of the two arms, and the chart is a bank chart of the complement of the other arm.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (rmob rmob_pt rmob_pole rmob_half)
open IGBlueprint.Lib.N34_5FinDsk (mob hasDeriv_mob)

/-! ### Components in the plane and on the sphere -/

theorem isComp_pt {A V : Set ℂ} (h : IsComp A V) : IsComp (pt '' A) (pt '' V) := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨pt z, mem_image_of_mem _ hz, Subset.antisymm ?_ ?_⟩
  · exact (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) (image_mono (connectedComponentIn_subset _ _))
  · set C := connectedComponentIn (pt '' A) (pt z) with hC
    have h1 : C ⊆ pt '' A := connectedComponentIn_subset _ _
    have h2 : pt '' (pt ⁻¹' C) = C := image_preimage_eq_of_subset (h1.trans (image_subset_range _ _))
    have h3 : IsPreconnected (pt ⁻¹' C) := by
      rw [← OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image]
      show IsPreconnected (pt '' (pt ⁻¹' C))
      rw [h2]
      exact isPreconnected_connectedComponentIn
    rw [← h2]
    refine image_mono (h3.subset_connectedComponentIn (mem_connectedComponentIn (mem_image_of_mem _ hz)) ?_)
    intro w hw
    obtain ⟨v, hv, he⟩ := h1 hw
    rwa [← OnePoint.coe_injective he]

/-! ### The continuum -/

/-- The complement on the sphere of what is left open. -/
def cont (L R : Curve) : Region := halfᶜ ∪ (L.trace ∪ R.trace)

theorem compl_cont (L R : Curve) : (cont L R)ᶜ = pt '' off2 L R := by
  ext p
  constructor
  · intro hp
    have h1 : p ∈ half := by
      by_contra h
      exact hp (.inl h)
    obtain ⟨z, hz, rfl⟩ := h1
    exact ⟨z, ⟨hz, fun h => hp (.inr h)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩ (h1 | h1)
    · exact h1 ⟨z, hz, rfl⟩
    · exact h h1

theorem isClosed_trace' (c : Curve) : IsClosed c.trace := (N74_1Full.isCompact_trace (A := c)).isClosed

theorem isClosed_cont (L R : Curve) : IsClosed (cont L R) :=
  N15_3Acc.isClosed_compl_half.union ((isClosed_trace' L).union (isClosed_trace' R))

theorem locConn_cont (L R : Curve) : SphereRiemann.LocConn (cont L R) :=
  HydroTrack.locConn_union N15_3Acc.isClosed_compl_half ((isClosed_trace' L).union (isClosed_trace' R)) N15_3Acc.locConn_compl_half
    (HydroTrack.locConn_union (isClosed_trace' L) (isClosed_trace' R) (N77_3Fin.locConn_trace L) (N77_3Fin.locConn_trace R))

theorem run_mem (c : Curve) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c.run t ∈ c.trace := mem_image_of_mem _ ht

theorem finish_mem (c : Curve) : c.finish ∈ c.trace := run_mem c ⟨zero_le_one, le_rfl⟩

theorem ray_not_half {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : p ∉ half := by
  obtain ⟨x, -, rfl⟩ := h
  rintro ⟨z, hz, he⟩
  have h1 : z = (x : ℂ) := OnePoint.coe_injective he
  have h2 : 0 < z.im := hz
  rw [h1, Complex.ofReal_im] at h2
  exact lt_irrefl _ h2

/-- A simple curve without its start is connected. -/
theorem connected_tail {c : Curve} (hs : c.Simple) {p : Sph} (hp : c.start = p) : IsConnected (c.trace \ {p}) := by
  have e : c.trace \ {p} = c.run '' Ioc 0 1 := by
    ext q
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hq⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hq ?_, ht.2⟩, rfl⟩
      rw [← h]
      exact hp
    · rintro ⟨t, ht, rfl⟩
      refine ⟨run_mem c ⟨ht.1.le, ht.2⟩, fun h => ht.1.ne' ?_⟩
      exact hs ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans hp.symm)
  rw [e]
  exact (isConnected_Ioc one_pos).image _ ((N1_2.continuousOn_run c).mono Ioc_subset_Icc_self)

variable {z : ℂ} {L R : Curve}

theorem connected_union {A B C : Region} (hA : IsConnected A) (hB : IsConnected B) (hC : IsConnected C) (h1 : (A ∩ B).Nonempty)
    (h2 : (A ∩ C).Nonempty) : IsConnected (A ∪ (B ∪ C)) := by
  rw [← union_assoc]
  exact (hA.union h1 hB).union (h2.mono (inter_subset_inter_left _ subset_union_left)) hC

theorem connected_cont (a : Arcs z L R) : IsConnected (cont L R) :=
  connected_union N15_3Acc.isConnected_compl_half (N74_1Full.isConnected_trace (A := L)) (N74_1Full.isConnected_trace (A := R))
    ⟨_, ray_not_half a.endL, finish_mem L⟩ ⟨_, ray_not_half a.endR, finish_mem R⟩

theorem connected_cont_diff (a : Arcs z L R) : IsConnected (cont L R \ {pt z}) := by
  have hz : pt z ∈ half := ⟨z, a.seed, rfl⟩
  have e : cont L R \ {pt z} = halfᶜ ∪ ((L.trace \ {pt z}) ∪ (R.trace \ {pt z})) := by
    rw [cont, union_sdiff_distrib, union_sdiff_distrib, sdiff_singleton_eq_self (show pt z ∉ halfᶜ from fun h => h hz)]
  have hne : ∀ {s : Side} {p : Sph}, p ∈ s.physicalRay → p ≠ pt z := fun h he => ray_not_half h (he ▸ hz)
  rw [e]
  exact connected_union N15_3Acc.isConnected_compl_half (connected_tail a.simL a.startL) (connected_tail a.simR a.startR)
    ⟨_, ray_not_half a.endL, finish_mem L, hne a.endL⟩ ⟨_, ray_not_half a.endR, finish_mem R, hne a.endR⟩

/-! ### The chart with the seed at the pole -/

theorem norm_mob_real {a : ℂ} (ha : a ∈ H) (x : ℝ) : ‖mob a x‖ = 1 := by
  have h1 : (starRingEnd ℂ) ((x : ℂ) - a) = x - (starRingEnd ℂ) a := by rw [map_sub, Complex.conj_ofReal]
  have h2 : (x : ℂ) - (starRingEnd ℂ) a ≠ 0 := N34_5FinDsk.den_ne ha (z := (x : ℂ)) (by simp)
  unfold mob
  rw [norm_div, ← h1, Complex.norm_conj, div_self]
  rw [← Complex.norm_conj, h1]
  exact norm_ne_zero_iff.2 h2

theorem exists_chart (a : Arcs z L R) {V : Set ℂ} (hV : IsComp (off2 L R) V) :
    ∃ f : SphereMap, Extended f half (pt '' V) ∧ ∀ x : ℝ, f (realPt x) ≠ pt z := by
  have hU : IsComp (cont L R)ᶜ (pt '' V) := by rw [compl_cont]; exact isComp_pt hV
  have hn : (cont L R).Nontrivial := by
    refine (N74_1Full.trace_nontrivial ?_).mono (subset_union_left.trans subset_union_right)
    exact a.simL
  obtain ⟨g, hg⟩ := SphereRiemann.exists_extended (isClosed_cont L R).isCompact (connected_cont a) hn
    (SphereRiemann.locallyConnectedSpace_of_locConn (locConn_cont L R)) hU
  have hle : (accesses g (pt z)).encard ≤ 1 := by
    have h := SectorSeparation.accesses_le (isClosed_cont L R) hU hg (pt z)
      (by rw [N15_3Acc.componentsOf_eq (connected_cont_diff a)]; exact finite_singleton _)
    rwa [N15_3Acc.componentsOf_eq (connected_cont_diff a), encard_singleton] at h
  obtain ⟨l, hl, hs⟩ : ∃ l : ℂ, ‖l‖ = 1 ∧ ∀ u ∈ accesses g (pt z), u = pt l := by
    by_cases h : (accesses g (pt z)).Nonempty
    · obtain ⟨u, hu⟩ := h
      obtain ⟨l, hl, rfl⟩ := hu.1
      exact ⟨l, by simpa [circle] using hl, fun v hv => encard_le_one_iff.1 hle v _ hv hu⟩
    · exact ⟨1, norm_one, fun u hu => absurd ⟨u, hu⟩ h⟩
  have hl0 : l ≠ 0 := by
    rintro rfl
    simp at hl
  set T := rmob Complex.I l I_mem_H hl0 with hT
  refine ⟨g ∘ T, HydroBdry.extended_comp hg (rmob_half I_mem_H hl hl0) HydroBdry.isRegion_half' ?_, fun x hx => ?_⟩
  · intro w hw
    have hw' : w ∈ H := N6_6.mem_of_pt_mem_half hw
    refine ⟨_, rmob_pt I_mem_H hl0 (le_of_lt hw'), ?_⟩
    refine ((hasDeriv_mob I_mem_H (le_of_lt hw')).differentiableAt.const_mul l).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw'] with v hv
    show value (rmob Complex.I l I_mem_H hl0 (pt v)) = _
    rw [rmob_pt I_mem_H hl0 (le_of_lt hv)]
    rfl
  · have h1 : T (realPt x) = pt (l * mob Complex.I x) := rmob_pt I_mem_H hl0 (by simp)
    have h2 : T (realPt x) ∈ accesses g (pt z) := by
      refine ⟨?_, hx⟩
      rw [h1]
      refine mem_image_of_mem pt ?_
      simp only [circle, mem_sphere_iff_norm, sub_zero, norm_mul, hl, norm_mob_real I_mem_H, mul_one]
    have h3 : T (realPt x) = T pole := (hs _ h2).trans (rmob_pole I_mem_H hl0).symm
    exact OnePoint.coe_ne_infty _ (T.injective h3)

/-! ### The bank charts -/

/-- A chart whose boundary value at `x` misses the arm `A` is there a bank chart of the complement of the other arm `B`. -/
theorem bank_of_miss {A B : Curve} {V : Set ℂ} (hV : IsComp (H \ (A.finiteTrace ∪ B.finiteTrace)) V) {f : SphereMap}
    (hf : Extended f half (pt '' V)) {x : ℝ} (hx : f (realPt x) ∉ A.trace) :
    ∃ r : ℝ, 0 < r ∧ bankChart (off B) r (fun w => localCoord f (w + x)) := by
  have hVs : V ⊆ H \ (A.finiteTrace ∪ B.finiteTrace) := SphereTopology.isComp_subset hV
  have hpole : pole ∉ pt '' V := by
    rintro ⟨v, -, h⟩
    exact OnePoint.coe_ne_infty _ h
  have hUc : IsComp (pt '' (H \ (A.finiteTrace ∪ B.finiteTrace))) (pt '' V) := isComp_pt hV
  have hval : ∀ v ∈ H, ∃ y ∈ V, f (pt v) = pt y := fun v hv => by
    obtain ⟨y, hy, he⟩ := hf.1.2.2.1.mapsTo ⟨v, hv, rfl⟩
    exact ⟨y, hy, he.symm⟩
  have hcl : ∀ y : ℝ, realPt y ∈ closure half := fun y => N13_1Fin.realPt_mem y
  -- the boundary values near `x`
  have hreal : ContinuousAt (fun y : ℝ => f (realPt y)) x := by
    have h1 : ContinuousOn (fun y : ℝ => f (realPt y)) univ :=
      hf.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun y _ => hcl y
    exact (h1 x (mem_univ _)).continuousAt univ_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hreal.preimage_mem_nhds ((isClosed_trace' A).isOpen_compl.mem_nhds hx))
  have hsh : ∀ {w : ℂ}, w ∈ halfDisk r → w + x ∈ H := fun {w} hw => by
    show 0 < (w + x).im
    have h : 0 < w.im := hw.1
    simpa using h
  have hlc : ∀ {w : ℂ}, w ∈ halfDisk r → ∃ y ∈ V, f (pt (w + x)) = pt y ∧ localCoord f (w + x) = y := fun {w} hw => by
    obtain ⟨y, hy, he⟩ := hval _ (hsh hw)
    exact ⟨y, hy, he, congrArg value he⟩
  refine ⟨r, hr, hr, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨y, hy, he, -⟩ := hlc hw
    have h1 : DifferentiableAt ℂ (localCoord f) (w + x) :=
      hf.1.2.2.2.2 _ ⟨_, hsh hw, rfl⟩ (by rw [he]; exact OnePoint.coe_ne_infty _)
    exact (h1.comp w (differentiableAt_id.add_const _)).differentiableWithinAt
  · intro w hw v hv h
    obtain ⟨y, -, he, h1⟩ := hlc hw
    obtain ⟨y', -, he', h2⟩ := hlc hv
    have h3 : y = y' := h1.symm.trans (h.trans h2)
    have h4 := hf.1.2.2.1.injOn ⟨_, hsh hw, rfl⟩ ⟨_, hsh hv, rfl⟩ (he.trans (by rw [h3, he']))
    exact add_right_cancel (OnePoint.coe_injective h4)
  · intro w hw
    obtain ⟨y, hy, -, h1⟩ := hlc hw
    show localCoord f (w + x) ∈ off B
    rw [h1]
    exact ⟨(hVs hy).1, fun h => (hVs hy).2 (.inr h)⟩
  · intro y hy C hC hCc
    have hyA : f (realPt (y + x)) ∉ A.trace := hball (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_right, abs_lt]
      exact hy)
    have hnot : f (realPt (y + x)) ∉ pt '' C := by
      intro hmem
      obtain ⟨c, hc, he⟩ := hmem
      have h1 : f (realPt (y + x)) ∉ pt '' V :=
        N14_2Fin.boundary_notMem hpole hf (by rw [← he]; exact OnePoint.coe_ne_infty _)
      have h2 : f (realPt (y + x)) ∈ closure (pt '' V) := by
        rw [N77_3Fin.closure_eq hf]
        exact mem_image_of_mem _ (hcl _)
      have hop : IsOpen (pt '' (H \ (A.finiteTrace ∪ B.finiteTrace))) := by
        have h := (isClosed_cont A B).isOpen_compl
        rwa [compl_cont] at h
      have h3 := SphereTopology.frontier_subset_compl_of_isComp hop hUc
        (show f (realPt (y + x)) ∈ frontier (pt '' V) from ⟨h2, fun h => h1 (interior_subset h)⟩)
      refine h3 ⟨c, ⟨(hC hc).1, ?_⟩, he⟩
      rintro (h | h)
      · exact hyA (he ▸ h)
      · exact (hC hc).2 h
    have hcC : IsClosed (pt '' C) := (hCc.image OnePoint.continuous_coe).isClosed
    have h1 : Tendsto (fun w : ℂ => pt (w + x)) (𝓝[halfDisk r] (y : ℂ)) (𝓝[closure half] (realPt (y + x))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Continuous fun w : ℂ => pt (w + x) := OnePoint.continuous_coe.comp (continuous_id.add continuous_const)
        have h' := h.tendsto (y : ℂ)
        have e : pt ((y : ℂ) + x) = realPt (y + x) := by simp [realPt]
        rw [e] at h'
        exact h'.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact subset_closure ⟨_, hsh hw, rfl⟩
    filter_upwards [((hf.2 _ (hcl _)).tendsto.comp h1).eventually (hcC.isOpen_compl.mem_nhds hnot), self_mem_nhdsWithin]
      with w hw hw' hc
    obtain ⟨v, -, he, h2⟩ := hlc hw'
    refine hw ?_
    show f (pt (w + x)) ∈ pt '' C
    rw [he, ← h2]
    exact mem_image_of_mem _ hc

/-- **`TopStep`.** -/
theorem topStep : TopStep := by
  intro z L R a V hV
  obtain ⟨f, hf, hz⟩ := exists_chart a hV
  refine ⟨f, hf, fun x => ?_⟩
  by_cases hL : f (realPt x) ∈ L.trace
  · have hR : f (realPt x) ∉ R.trace := fun h => hz x (by
      have h1 : f (realPt x) ∈ L.trace ∩ R.trace := ⟨hL, h⟩
      rwa [a.meet] at h1)
    have hV' : IsComp (H \ (R.finiteTrace ∪ L.finiteTrace)) V := by rw [union_comm]; exact hV
    obtain ⟨r, hr, h⟩ := bank_of_miss hV' hf hR
    exact ⟨r, hr, .inl h⟩
  · obtain ⟨r, hr, h⟩ := bank_of_miss hV hf hL
    exact ⟨r, hr, .inr h⟩

end IGBlueprint.Lib.N43_5Fin

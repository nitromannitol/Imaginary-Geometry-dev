import IGBlueprint.S30AccessData
import IGBlueprint.Lib.N30_1Disk
import IGBlueprint.Lib.N30_1Straighten
import IGBlueprint.Lib.N30_1JordanChart
import IGBlueprint.Lib.N30_1Chart
import IGBlueprint.Lib.N4_5B

/-! The one-arc disk case of 30.1 has no exceptional accesses off the original circle when
both endpoints of the arc lie on that circle. Additional boundary contacts are allowed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn JordanSides)

namespace IGBlueprint.Lib.N30_1DiskExceptions

/-- A Jordan face of a single recorded arc gives the frozen access condition at every
interior point of its recorded bank. -/
theorem oneSidedAccess_of_jordan_face {c : Curve} {u v : ℝ → ℂ} {a b : ℂ}
    {O A : Set ℂ} {F : SphereMap} {x : ℂ} {s t : ℝ}
    (hF : Extended F (pt '' O) (pt '' A))
    (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) (huv : arc u ∩ arc v ⊆ {a, b})
    (hA : A = jordanIn (arc u ∪ arc v)) (hx : localCoord F x ∈ arcInt u)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hc : (c.part s t).Simple)
    (htrace : pt ⁻¹' (c.part s t).openTrace = arcInt u) :
    oneSidedAccess c A O (localCoord F) x := by
  obtain ⟨G, hG0, hGtrace, hGface⟩ := N30_1Straighten.exists_straighten_at hu hv huv hx
  have he : G '' (H ∩ D) = A := hGface.trans hA.symm
  refine ⟨G, s, t, hs, hst, ht, hc, hG0, hGtrace.trans htrace.symm, he.subset, ?_⟩
  rw [he]
  filter_upwards [self_mem_nhdsWithin (s := O) (a := x)] with z hz
  obtain ⟨w, hw, heq⟩ := hF.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
  change value (F (pt z)) ∈ A
  rw [← heq]
  exact hw

/-- The one-arc disk case has no exceptions away from the original boundary. The
parameter agreement identifies the given record with the simple parametrized arc. -/
theorem finiteExceptions_single_disk_arc {c : Curve} {w : ℝ → ℂ} {V : Window} {A : Set ℂ}
    (hV : points V = D) (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hwD : arc w ⊆ closedBall (0 : ℂ) 1)
    (h0 : w 0 ∈ sphere (0 : ℂ) 1) (h1 : w 1 ∈ sphere (0 : ℂ) 1)
    (hC : IsComp (D \ arc w) A)
    (hrecord : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      (c.part s t).Simple ∧ pt ⁻¹' (c.part s t).openTrace = arcInt (N30_1Disk.sub w s t)) :
    finiteExceptions (fun _ : Fin 1 => c) V A := by
  obtain ⟨s, t, I, hs, hst, ht, hI, hIs, hId, hA⟩ :=
    N30_1Disk.faces_of_disk_arc hwc hwi hwD h0 h1 hC
  let u := N30_1Disk.sub w s t
  have hu : IsArcFrom u (w s) (w t) := N30_1Disk.isArcFrom_sub hwc hwi hs hst ht
  have hus : arc u ⊆ arc w := by
    change arc (N30_1Disk.sub w s t) ⊆ _
    rw [N30_1Disk.arc_sub hst.le]
    exact image_mono (Icc_subset_Icc hs ht)
  have huI : arc u ∩ arc I ⊆ {w s, w t} := by
    rintro p ⟨hp, hI'⟩
    rcases hI.mem_arc hI' with h | rfl | rfl
    · exact False.elim (disjoint_left.mp hId h (hus hp))
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hA' : A = jordanIn (arc u ∪ arc I) := by rw [union_comm, hA]
  have hJ := isJordanCurve_arc_union hu hI huI
  obtain ⟨hOp, _, hBound, _, _, _, _, hfrA, _⟩ := JordanSides hJ
  have hfrA' : frontier A = arc u ∪ arc I := hA'.symm ▸ hfrA
  have hAo : IsOpen A := hA'.symm ▸ hOp
  have hAk : IsCompact (closure A) := (hA'.symm ▸ hBound).isCompact_closure
  obtain ⟨F, hF⟩ := N30_1JordanChart.exists_extended_jordanIn hJ
  have hFA : Extended F (pt '' D) (pt '' A) := hA'.symm ▸ hF
  have hD : circularDomain D := by
    refine ⟨0, Fin.elim0, Fin.elim0, (fun i => i.elim0), (fun i => i.elim0), ?_⟩
    simp
  have hfrontV : frontier (points V) = sphere (0 : ℂ) 1 := by
    rw [hV]
    exact frontier_ball 0 one_ne_zero
  refine ⟨D, F, hD, hFA, finite_empty.subset ?_⟩
  rintro x ⟨hx, hn, hbad⟩
  have hxA := N30_1Chart.mapsTo_frontier hFA isOpen_ball hAo hAk hx
  rw [hfrA'] at hxA
  have hArc : localCoord F x ∈ arc u := by
    rcases hxA with h | h
    · exact h
    · exact False.elim (hn (hfrontV.symm ▸ hIs h))
  have hOpen : localCoord F x ∈ arcInt u := by
    rcases hu.mem_arc hArc with h | h | h
    · exact h
    · exact False.elim (hn (hfrontV.symm ▸ (h.symm ▸ hIs (hI.left_mem))))
    · exact False.elim (hn (hfrontV.symm ▸ (h.symm ▸ hIs (hI.right_mem))))
  obtain ⟨hc, htrace⟩ := hrecord s t hs hst ht
  exact False.elim (hbad ⟨0, oneSidedAccess_of_jordan_face hFA hu hI huI hA' hOpen
    hs hst ht hc htrace⟩)

/-- The finite-plane coordinate of a finite simple record is an injective arc, and its
recorded parts have the corresponding open subarc traces. -/
theorem planar_record_data {c : Curve} {S : Set ℂ} (hc : c.Simple)
    (hclosed : c.trace ⊆ pt '' S) :
    let w := value ∘ c.run
    (∀ t ∈ Icc (0 : ℝ) 1, pt (w t) = c.run t) ∧
      ContinuousOn w (Icc 0 1) ∧ InjOn w (Icc 0 1) ∧
      arc w ⊆ S ∧ arc w = c.finiteTrace ∧
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
        (c.part s t).Simple ∧ pt ⁻¹' (c.part s t).openTrace = arcInt (N30_1Disk.sub w s t) := by
  let w : ℝ → ℂ := value ∘ c.run
  have hfin : ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∈ pt '' S :=
    fun t ht => hclosed (mem_image_of_mem c.run ht)
  have hwp : ∀ t ∈ Icc (0 : ℝ) 1, pt (w t) = c.run t := by
    intro t ht
    obtain ⟨z, -, hz⟩ := hfin t ht
    change pt (value (c.run t)) = c.run t
    rw [← hz]
    rfl
  have hwc : ContinuousOn w (Icc 0 1) := by
    intro t ht
    have hne : c.run t ≠ pole := by rw [← hwp t ht]; exact OnePoint.coe_ne_infty _
    exact (N30_1Approach.continuousAt_value hne).comp_continuousWithinAt
      (N17_2Window.continuous_run c).continuousWithinAt
  have hwi : InjOn w (Icc 0 1) := by
    intro t ht s hs he
    exact hc ht hs ((hwp t ht).symm.trans ((congrArg pt he).trans (hwp s hs)))
  have hwD : arc w ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, he⟩ := hfin t ht
    exact OnePoint.coe_injective (he.trans (hwp t ht).symm) ▸ hz
  have htrace : arc w = c.finiteTrace := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (hwp t ht).symm⟩
    · rintro ⟨t, ht, he⟩
      exact ⟨t, ht, OnePoint.coe_injective ((hwp t ht).trans he)⟩
  refine ⟨hwp, hwc, hwi, hwD, htrace, ?_⟩
  intro s t hs hst ht
  refine ⟨N4_5B.simple_part hc hs hst ht, ?_⟩
  have hI : ∀ u ∈ Ioo (0 : ℝ) 1, s + (t - s) * u ∈ Icc 0 1 := by
    intro u hu
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  rw [N4_5B.openTrace_part hc hs hst ht]
  ext z
  constructor
  · rintro ⟨u, hu, he⟩
    refine ⟨u, hu, ?_⟩
    change w (s + u * (t - s)) = z
    rw [mul_comm u]
    exact OnePoint.coe_injective ((hwp _ (hI u hu)).trans he)
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    change c.run (s + (t - s) * u) = pt (w (s + u * (t - s)))
    rw [mul_comm u, hwp _ (hI u hu)]

/-- The closed-disk specialization of the planar record data. -/
theorem disk_record_data {c : Curve} (hc : c.Simple)
    (hclosed : c.trace ⊆ pt '' closedBall (0 : ℂ) 1) :
    let w := value ∘ c.run
    (∀ t ∈ Icc (0 : ℝ) 1, pt (w t) = c.run t) ∧
      ContinuousOn w (Icc 0 1) ∧ InjOn w (Icc 0 1) ∧
      arc w ⊆ closedBall (0 : ℂ) 1 ∧ arc w = c.finiteTrace ∧
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
        (c.part s t).Simple ∧ pt ⁻¹' (c.part s t).openTrace = arcInt (N30_1Disk.sub w s t) :=
  planar_record_data hc hclosed

/-- A simple recorded curve in the closed disk with both endpoints on the circle satisfies
the one-record case of the frozen conclusion for every complementary component. -/
theorem finiteExceptions_single_disk_curve {c : Curve} {V : Window} {A : Set ℂ}
    (hV : points V = D) (hc : c.Simple) (hclosed : c.trace ⊆ pt '' closedBall (0 : ℂ) 1)
    (h0 : c.start ∈ pt '' sphere (0 : ℂ) 1) (h1 : c.finish ∈ pt '' sphere (0 : ℂ) 1)
    (hA : IsComp (D \ c.finiteTrace) A) : finiteExceptions (fun _ : Fin 1 => c) V A := by
  let w := value ∘ c.run
  obtain ⟨hwp, hwc, hwi, hwD, htrace, hrecord⟩ := disk_record_data hc hclosed
  have ho : w 0 ∈ sphere (0 : ℂ) 1 := by
    obtain ⟨z, hz, he⟩ := h0
    have h : z = w 0 := OnePoint.coe_injective (he.trans (hwp 0 (left_mem_Icc.mpr zero_le_one)).symm)
    exact h ▸ hz
  have hlast : w 1 ∈ sphere (0 : ℂ) 1 := by
    obtain ⟨z, hz, he⟩ := h1
    have h : z = w 1 := OnePoint.coe_injective (he.trans (hwp 1 (right_mem_Icc.mpr zero_le_one)).symm)
    exact h ▸ hz
  exact finiteExceptions_single_disk_arc hV hwc hwi hwD ho hlast (htrace.symm ▸ hA) hrecord

end IGBlueprint.Lib.N30_1DiskExceptions

import IGBlueprint.Lib.N66_1FinDefs
import IGBlueprint.Lib.N57_2FinCls
import IGBlueprint.Lib.N47_2FinCovPre
import IGBlueprint.Lib.N38_1FinRef

/-!
# Node 66.1: the image of a cell in the outward half-plane

`gc d u` is the chart of a cell followed by the cover, on the half-plane. Its image is a component of what the two banks leave open there, and
different disks have disjoint images.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (cht_of gi coverOut_pt Cht)
open IGBlueprint.Lib.N42_1Fin (Conf)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve} {C B : Chamber} {d : RoundCell}

/-- The chart of a cell over the cover, in the half-plane. -/
def gc (d : RoundCell) (u : ℂ) : ℂ → ℂ := localCoord ((d.projected u).chart u)

theorem disk_occ {C : Chamber} (hC : C ∈ Z.disks) : C.U ⊆ Z.occupied := fun _ hz => mem_iUnion₂.2 ⟨C, hC, hz⟩

theorem occ_disk {C : Chamber} (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) : C.U ⊆ half ∧ InjOn (coverDisk u) C.U :=
  ⟨h.1.2.2.2 C hC, h.2.2.1.mono (disk_occ hC)⟩

theorem out_cont (hu : u ∈ H) : Continuous (toOut u) := N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u hu)

theorem out_inj (hu : u ∈ H) : Function.Injective (toOut u) := fun x y h => by
  have h1 : diskToHalf u x = diskToHalf u y := by
    have := congrArg exchange h
    simpa [toOut, N3_2.exchange_exchange] using this
  exact N36_2Fin.inj_toHalf hu h1

theorem cht (hu : u ∈ H) (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : Cht u d (localCoord d.f) :=
  cht_of hu hf (occ_disk h hC).1 (occ_disk h hC).2

theorem gc_pt (hu : u ∈ H) (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {z : ℂ} (hz : z ∈ H) :
    coverOut u (d.f (pt z)) = pt (gc d u z) ∧ gc d u z = -(gi u (localCoord d.f z))⁻¹ := by
  have h1 := cht hu h hC hf
  have h2 : coverOut u (d.f (pt z)) = pt (-(gi u (localCoord d.f z))⁻¹) := by rw [h1.eq z hz, coverOut_pt hu (h1.maps hz)]
  have h3 : gc d u z = -(gi u (localCoord d.f z))⁻¹ := by
    show value (coverOut u (d.f (pt z))) = _
    rw [h2]; rfl
  exact ⟨by rw [h2, h3], h3⟩

theorem gc_conf (hu : u ∈ H) (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : Conf (gc d u) := by
  have hG := (cht hu h hC hf).conf hu
  have hn := N47_2FinLaw.conf_neginv
  have hc : Conf fun z => -(gi u (localCoord d.f z))⁻¹ := ⟨hn.hol.comp hG.hol hG.maps, fun z hz w hw e => hG.inj hz hw (inv_injective (neg_injective e)),
    fun z hz => N57_2Fin.neg_inv_mem (hG.maps hz)⟩
  have e : EqOn (gc d u) (fun z => -(gi u (localCoord d.f z))⁻¹) H := fun z hz => (gc_pt hu h hC hf hz).2
  exact ⟨hc.hol.congr e, hc.inj.congr e.symm, hc.maps.congr e.symm⟩

/-- The image of a cell. -/
def cel (d : RoundCell) (u : ℂ) : Set ℂ := gc d u '' H

theorem cel_pt (hu : u ∈ H) (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : pt '' cel d u = coverOut u '' C.U := by
  have hUi : C.U = d.f '' half := (N38_1Fin.frontier_strip hf.1).2.2
  rw [hUi]
  ext x; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩, (gc_pt hu h hC hf hz).1⟩
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, ((gc_pt hu h hC hf hz).1).symm⟩

theorem cel_open (hu : u ∈ H) (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : IsOpen (cel d u) := by
  have hc := gc_conf hu h hC hf
  exact QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H hc.hol hc.inj

theorem rim_closed (Z : BankPair) : Z.rim ⊆ Z.closed := subset_union_right

theorem cel_bij (hu : u ∈ H) (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : IsConformalBijection (gc d u) H (cel d u) :=
  have hc := gc_conf hu h hC hf
  ⟨hc.hol, fun _ hz => ⟨_, hz, rfl⟩, hc.inj, fun _ hz => hz⟩

/-- The traces of the banks in the outward half-plane are closed. -/
theorem trc_closed (hu : u ∈ H) (h : Z.occupiedAt u X) : IsClosed (trc u Z) := by
  have h1 : IsCompact Z.rim := (N9_8.isClosed_trace (Z .left)).isCompact.union (N9_8.isClosed_trace (Z .right)).isCompact
  have h2 : IsCompact (coverDisk u '' Z.rim) := h1.image_of_continuousOn (h.2.1.mono (rim_closed Z))
  have h3 : IsCompact (coverOut u '' Z.rim) := by
    have := h2.image (out_cont hu)
    rwa [← image_comp] at this
  exact h3.isClosed.preimage OnePoint.continuous_coe

theorem off_open (hu : u ∈ H) (h : Z.occupiedAt u X) : IsOpen (H \ trc u Z) := QuantumZipper.isOpen_H.sdiff (trc_closed hu h)

/-- An open connected set with its boundary in `R` is a component. -/
theorem comp_of' {A R U : Set ℂ} (hU : IsConnected U) (ho : IsOpen U) (hs : U ⊆ A \ R) (hc : closure U ⊆ U ∪ R) : IsComp (A \ R) U := by
  obtain ⟨z, hz⟩ := hU.1
  refine ⟨z, hs hz, Subset.antisymm (hU.2.subset_connectedComponentIn hz hs) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho ⟨z, mem_connectedComponentIn (hs hz), hz⟩ fun w hw => ?_
  exact (hc hw.1).resolve_right (connectedComponentIn_subset _ _ hw.2).2

/-- **The image of a cell is a component of what the banks leave open.** -/
theorem cel_comp (hu : u ∈ H) (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : IsComp (H \ trc u Z) (cel d u) := by
  have hc := gc_conf hu h hC hf
  have hp := cel_pt hu h hC hf
  refine comp_of' ⟨⟨_, ⟨Complex.I, show (0:ℝ) < Complex.I.im by simp, rfl⟩⟩, ((convex_halfSpace_im_gt 0).isPreconnected).image _ hc.hol.continuousOn⟩ (cel_open hu h hC hf) ?_ ?_
  · rintro z hz
    refine ⟨by obtain ⟨y, hy, rfl⟩ := hz; exact hc.maps hy, fun hzt => ?_⟩
    obtain ⟨x, hx, e1⟩ : pt z ∈ coverOut u '' C.U := hp ▸ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, e2⟩ := hzt
    have e3 : coverDisk u x = coverDisk u y := out_inj hu (e1.trans e2.symm)
    obtain ⟨p, hp1, hp2⟩ := h.2.2.2.1 C hC
    have h4 : coverDisk u x ∈ disc \ coverDisk u '' Z.rim := connectedComponentIn_subset _ _ (hp2 ▸ ⟨x, hx, rfl⟩ : coverDisk u x ∈ connectedComponentIn _ p)
    exact h4.2 ⟨y, hy, e3.symm⟩
  · have h1 : closure C.U ⊆ C.U ∪ Z.rim := by
      intro x hx
      by_cases hxU : x ∈ C.U
      · exact Or.inl hxU
      · refine Or.inr (N47_2Fin.front_rim hC ⟨hx, fun hi => hxU (interior_subset hi)⟩)
    have h2 : C.U ∪ Z.rim ⊆ Z.closed := union_subset_union_left _ (disk_occ hC)
    have h3 : IsCompact (coverOut u '' closure C.U) := by
      have := ((isClosed_closure (s := C.U)).isCompact.image_of_continuousOn (h.2.1.mono (h1.trans h2))).image (out_cont hu)
      rwa [← image_comp] at this
    have h4 : IsClosed ((OnePoint.some : ℂ → Sph) ⁻¹' (coverOut u '' closure C.U)) := h3.isClosed.preimage OnePoint.continuous_coe
    refine (closure_minimal (fun z hz => ?_) h4).trans fun z hz => ?_
    · obtain ⟨x, hx, e1⟩ : pt z ∈ coverOut u '' C.U := hp ▸ ⟨z, hz, rfl⟩
      exact ⟨x, subset_closure hx, e1⟩
    · obtain ⟨x, hx, e1⟩ := hz
      rcases h1 hx with h5 | h5
      · obtain ⟨y, hy, e2⟩ : pt z ∈ pt '' cel d u := hp ▸ ⟨x, h5, e1⟩
        exact Or.inl (OnePoint.coe_injective e2 ▸ hy)
      · exact Or.inr ⟨x, h5, e1⟩

theorem cel_sub (hu : u ∈ H) (h : Z.occupiedAt u X) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : cel d u ⊆ H \ trc u Z := by
  obtain ⟨p, -, hp⟩ := cel_comp hu h hC hf
  rw [hp]; exact connectedComponentIn_subset _ _

/-- Different disks have disjoint images. -/
theorem cel_disj (hu : u ∈ H) (h : Z.occupiedAt u X) {d' : RoundCell} (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hB : B ∈ Z.disks) (hf' : Z.fits B d'.f)
    (hne : C ≠ B) : Disjoint (cel d u) (cel d' u) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨x, hx, e1⟩ : pt z ∈ coverOut u '' C.U := cel_pt hu h hC hf ▸ ⟨z, h1, rfl⟩
  obtain ⟨y, hy, e2⟩ : pt z ∈ coverOut u '' B.U := cel_pt hu h hB hf' ▸ ⟨z, h2, rfl⟩
  have e3 : x = y := h.2.2.1 (disk_occ hC hx) (disk_occ hB hy) (out_inj hu (e1.trans e2.symm))
  exact Set.disjoint_left.1 (h.1.1.2.2.2.2.1 C hC B hB hne) hx (e3 ▸ hy)

end IGBlueprint.Lib.N66_1Fin

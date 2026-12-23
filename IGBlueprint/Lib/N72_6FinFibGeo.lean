import IGBlueprint.Lib.N72_6FinPtA
import IGBlueprint.Lib.N46_3FinGiv

/-!
# Node 72.6, `FibreStep`: the cells in the disc and in the half-plane

`ech d` is the chart of a cell followed by the projection of the cover to the disc. Its image is a component of what the projected banks leave open
(`ech_comp`), and different disks have disjoint images (`ech_disj`). `gch d` is the same chart, seen in the half-plane through the fixed map `cb`; the set
which is left open there is `opn Z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Fib

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_3Fin (cy cb cy_bij cb_bij cy_cb cb_cy dpts)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C B : Chamber} {d d' : RoundCell}

/-- The chart of a cell, projected to the disc. -/
def ech (d : RoundCell) (z : ℂ) : ℂ := Complex.exp (coverTurn (localCoord d.f z))

theorem ech_pt (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {z : ℂ} (hz : z ∈ H) : coneProjection (d.f (pt z)) = pt (ech d z) := by
  have hc := cell_cht h hC hf
  rw [hc.eq z hz, cone_pt (ne0 (hc.maps hz))]; rfl

theorem turn_diff (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : DifferentiableOn ℂ (fun z => coverTurn (localCoord d.f z)) H := by
  have hc := cell_cht h hC hf
  exact (differentiableOn_const _).div hc.diff fun y hy => ne0 (hc.maps hy)

theorem ech_diff (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : DifferentiableOn ℂ (ech d) H := (turn_diff h hC hf).cexp

theorem ech_D (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {z : ℂ} (hz : z ∈ H) : ech d z ∈ D := by
  have hz := (cell_cht h hC hf).maps hz
  show _ ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, ech, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]
  have h2 : (coverTurn (localCoord d.f z)).re = -((localCoord d.f z).im / Complex.normSq (localCoord d.f z)) := by
    simp [coverTurn, Complex.div_re, neg_div]
  rw [h2]
  exact neg_neg_of_pos (div_pos hz (Complex.normSq_pos.2 (ne0 hz)))

theorem cone_inj {a b : Sph} (h : coneProjection a = coneProjection b) : coverDisk Complex.I a = coverDisk Complex.I b := by
  rw [N72_3Fin.cone_ng, N72_3Fin.cone_ng] at h; exact N72_3Fin.ng.injective h

theorem disk_mem (hf : Z.fits C d.f) {z : ℂ} (hz : z ∈ H) : d.f (pt z) ∈ C.U := by
  rw [(N38_1Fin.frontier_strip hf.1).2.2]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

theorem mem_occ (hC : C ∈ Z.disks) {a : Sph} (ha : a ∈ C.U) : a ∈ Z.occupied := mem_iUnion₂.2 ⟨C, hC, ha⟩

theorem ech_inj (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : InjOn (ech d) H := fun y hy z hz e => by
  have a1 : coneProjection (d.f (pt y)) = coneProjection (d.f (pt z)) := by rw [ech_pt h hC hf hy, ech_pt h hC hf hz, e]
  have a2 := h.2.2.2.2.1 (mem_occ hC (disk_mem hf hy)) (mem_occ hC (disk_mem hf hz)) (cone_inj a1)
  exact OnePoint.coe_injective (hf.1.2 (subset_closure ⟨_, hy, rfl⟩) (subset_closure ⟨_, hz, rfl⟩) a2)

theorem ech_img (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : pt '' (ech d '' H) = coneProjection '' C.U := by
  rw [(N38_1Fin.frontier_strip hf.1).2.2]
  ext y; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩, ech_pt h hC hf hz⟩
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (ech_pt h hC hf hz).symm⟩

theorem ech_off (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {z : ℂ} (hz : z ∈ H) : ech d z ∉ ctr Z := by
  rintro ⟨y, hy, e⟩
  rw [← ech_pt h hC hf hz] at e
  obtain ⟨q, -, hq⟩ := h.2.2.2.2.2.1 C hC
  have h4 : coverDisk Complex.I (d.f (pt z)) ∈ disc \ coverDisk Complex.I '' Z.rim :=
    connectedComponentIn_subset _ _ (hq ▸ ⟨_, disk_mem hf hz, rfl⟩ : _ ∈ connectedComponentIn _ q)
  exact h4.2 ⟨y, hy, cone_inj e⟩

/-- **The image of a cell is a component of what the projected banks leave open.** -/
theorem ech_comp (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : IsComp (D \ ctr Z) (ech d '' H) := by
  have hd := ech_diff h hC hf
  have hp := ech_img h hC hf
  refine N66_1Fin.comp_of' ⟨⟨_, ⟨Complex.I, I_H, rfl⟩⟩, ((convex_halfSpace_im_gt 0).isPreconnected).image _ hd.continuousOn⟩
    (QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H hd (ech_inj h hC hf)) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨ech_D h hC hf hz, ech_off h hC hf hz⟩
  · have h1 : closure C.U ⊆ C.U ∪ Z.rim := fun y hy => by
      by_cases hyU : y ∈ C.U
      · exact Or.inl hyU
      · exact Or.inr (N47_2Fin.front_rim hC ⟨hy, fun hi => hyU (interior_subset hi)⟩)
    have h2 : C.U ∪ Z.rim ⊆ Z.closed := union_subset_union_left _ fun y hy => mem_occ hC hy
    have h3 : IsCompact (coneProjection '' closure C.U) := by
      have := ((isClosed_closure (s := C.U)).isCompact.image_of_continuousOn (h.2.2.2.1.mono (h1.trans h2))).image N72_3Fin.ng.continuous
      rw [← image_comp] at this
      rwa [show (coneProjection : SphereMap) = N72_3Fin.ng ∘ coverDisk Complex.I from funext N72_3Fin.cone_ng]
    have h4 : IsClosed ((OnePoint.some : ℂ → Sph) ⁻¹' (coneProjection '' closure C.U)) := h3.isClosed.preimage OnePoint.continuous_coe
    refine (closure_minimal (fun z hz => ?_) h4).trans fun z hz => ?_
    · obtain ⟨y, hy, e1⟩ : pt z ∈ coneProjection '' C.U := hp ▸ ⟨z, hz, rfl⟩
      exact ⟨y, subset_closure hy, e1⟩
    · obtain ⟨y, hy, e1⟩ := hz
      rcases h1 hy with h5 | h5
      · obtain ⟨w, hw, e2⟩ : pt z ∈ pt '' (ech d '' H) := hp ▸ ⟨y, h5, e1⟩
        exact Or.inl (OnePoint.coe_injective e2 ▸ hw)
      · exact Or.inr ⟨y, h5, e1⟩

/-- Different disks have disjoint images. -/
theorem ech_disj (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hB : B ∈ Z.disks) (hf' : Z.fits B d'.f) (hne : C ≠ B) :
    Disjoint (ech d '' H) (ech d' '' H) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
  have a1 : coneProjection (d'.f (pt z)) = coneProjection (d.f (pt y)) := by rw [ech_pt h hB hf' hz, ech_pt h hC hf hy, e]
  have a2 := h.2.2.2.2.1 (mem_occ hB (disk_mem hf' hz)) (mem_occ hC (disk_mem hf hy)) (cone_inj a1)
  exact Set.disjoint_left.1 (h.2.2.1.1.2.2.2.2.1 C hC B hB hne) (disk_mem hf hy) (a2 ▸ disk_mem hf' hz)

/-! ### In the half-plane -/

/-- The set which the projected banks leave open, in the half-plane. -/
def opn (Z : BankPair) : Set ℂ := {ζ | ζ ∈ H ∧ cy ζ ∉ ctr Z}

theorem opn_sub : opn Z ⊆ H := fun _ h => h.1

theorem cy_opn : MapsTo cy (opn Z) (D \ ctr Z) := fun _ h => ⟨(cb_cy h.1).1, h.2⟩

theorem opn_open (h : shape p x Z) : IsOpen (opn Z) := by
  have h1 := cy_bij.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H (ctr_closed h).isOpen_compl
  exact h1

/-- The chart of a cell in the half-plane. -/
def gch (d : RoundCell) (z : ℂ) : ℂ := cb (ech d z)

theorem cy_gch (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {z : ℂ} (hz : z ∈ H) : cy (gch d z) = ech d z := cy_cb (ech_D h hC hf hz)

theorem gch_conf (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : N42_1Fin.Conf (gch d) := by
  have hb := cb_bij; rw [dpts] at hb
  refine ⟨hb.1.comp (ech_diff h hC hf) fun z hz => ech_D h hC hf hz, fun y hy z hz e => ?_, fun z hz => hb.2.mapsTo (ech_D h hC hf hz)⟩
  exact ech_inj h hC hf hy hz (by rw [← cy_gch h hC hf hy, ← cy_gch h hC hf hz, e])

/-- **The image in the half-plane is a component of the open set.** -/
theorem gch_comp (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : IsComp (opn Z) (gch d '' H) := by
  have hc := gch_conf h hC hf
  have e' : opn Z = univ \ (opn Z)ᶜ := by rw [sdiff_compl, univ_inter]
  rw [e']
  refine N66_1Fin.comp_of' ⟨⟨_, ⟨Complex.I, I_H, rfl⟩⟩, ((convex_halfSpace_im_gt 0).isPreconnected).image _ hc.hol.continuousOn⟩
    (QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H hc.hol hc.inj) ?_ fun ζ hζ => ?_
  · rw [← e']
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hc.maps hz, by rw [cy_gch h hC hf hz]; exact ech_off h hC hf hz⟩
  · by_cases hO : ζ ∈ opn Z
    · left
      -- the image under the fixed map is in the closure of the component of the disc
      have h1 : cy ζ ∈ closure (ech d '' H) := by
        have h2 : ContinuousAt cy ζ := cy_bij.1.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hO.1)
        refine closure_mono ?_ (h2.continuousWithinAt.mem_closure_image hζ)
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, (cy_gch h hC hf hz).symm⟩
      have h3 : cy ζ ∈ ech d '' H := by
        by_contra hcon
        exact SphereTopology.frontier_subset_compl_of_isComp (ctr_open h) (ech_comp h hC hf) ⟨h1, fun h' => hcon (interior_subset h')⟩ (cy_opn hO)
      obtain ⟨z, hz, e1⟩ := h3
      exact ⟨z, hz, by rw [gch, e1]; exact (cb_cy hO.1).2⟩
    · exact Or.inr hO

theorem gch_bij (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : IsConformalBijection (gch d) H (gch d '' H) :=
  have hc := gch_conf h hC hf
  ⟨hc.hol, fun _ hz => ⟨_, hz, rfl⟩, hc.inj, fun _ hz => hz⟩

theorem gch_disj (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hB : B ∈ Z.disks) (hf' : Z.fits B d'.f) (hne : C ≠ B) :
    Disjoint (gch d '' H) (gch d' '' H) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
  refine Set.disjoint_left.1 (ech_disj h hC hf hB hf' hne) ⟨y, hy, rfl⟩ ⟨z, hz, ?_⟩
  rw [← cy_gch h hB hf' hz, e, cy_gch h hC hf hy]

end IGBlueprint.Lib.N72_6Fin.Fib

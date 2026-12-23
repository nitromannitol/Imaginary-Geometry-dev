import IGBlueprint.Lib.N53_1FinCBds
import IGBlueprint.Lib.N53_1FinHOrd

/-!
# Node 53.1: `ArmStep` from `SideStep` and `LandStep`

`past_log`: the past of a label in the logarithmic plane is an initial piece of the path, and its image is the past in the plane. **`armStep_of`**: the frontier of the past in
the plane is the image of its frontier in the logarithmic plane, so it lies on the two arms; hence the arms and the past have the same component at zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin (pk pk_mem one_notMem_Diam)

variable {K : ℝ} {G : HGraph} {p : Seed} {g : PlaneField} {S : ℝ → ℂ} {v : ℂ} {n j : ℤ}

/-- **The past of a label in the logarithmic plane and in the plane.** -/
theorem past_log (hL : Lay K G p g S) (hv : v ≠ 0) (ho : Off p v (sectorWalls p (shift g (n * p.r))))
    (hj : deck j v.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r)))) :
    ∃ x, pastSet (lowInterpolation K G p (shift g (n * p.r))) (deck j v.log) = (fun s => deck n (S s)) '' Iic x ∧
      (passed G ⟨K, p, shift g (n * p.r), deck j v.log⟩).trace = Phy S x := by
  obtain ⟨t, ht, e⟩ := hL.on_path hv ho hj
  obtain ⟨g1, g2⟩ := fst_mem hL.cE ⟨t, ht, e⟩
  obtain ⟨g3, -⟩ := estp_inner g1 g2 hv
  refine ⟨N29_5Fin.lt (fst (estp S) (pt v)), ?_, ?_⟩
  · have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : estp S 0 ≠ pt v := by rw [estp_zero]; exact fun h => OnePoint.coe_ne_infty v h.symm
    have h2 := fun h => h1 ((hL.sec hv ho hj i0).1 h)
    have h3 : ((lowInterpolation K G p (shift g (n * p.r))).through {packed (deck j v.log)}).trace =
        (fun u => pt (stp (fun s => deck n (S s)) u)) '' Icc 0 (fst (estp S) (pt v)) := by
      rw [hL.low_eq n, strip, through_eq (hL.cF n) ⟨t, ht, (hL.sec hv ho hj ht).2 e⟩ h2, hL.fst_eq hv ho hj]
      exact scale_trace (hL.cF n) ⟨g3.1, g3.2.le⟩
    ext z
    show packed z ∈ ((lowInterpolation K G p (shift g (n * p.r))).through {packed (deck j v.log)}).trace ↔ _
    rw [h3]
    constructor
    · rintro ⟨u, hu, h4⟩
      rcases hu.1.eq_or_lt with rfl | h5
      · have h6 : (1:ℂ) = pk z := by
          have h6 : pt (stp (fun s => deck n (S s)) 0) = packed z := h4
          rw [stp_zero] at h6; exact OnePoint.coe_injective h6
        exact absurd (h6 ▸ pk_mem z) one_notMem_Diam
      · have h6 : u ∈ Ioo (0:ℝ) 1 := ⟨h5, hu.2.trans_lt g3.2⟩
        have h7 : pt (stp (fun s => deck n (S s)) u) = packed z := h4
        rw [stp_mid _ h6] at h7
        refine ⟨N29_5Fin.lt u, ?_, N29_5Fin.pk_injective (OnePoint.coe_injective h7)⟩
        rw [mem_Iic, ← Real.sigmoid_le_iff, sig_lt h6, sig_lt g3]; exact hu.2
    · rintro ⟨s, hs, rfl⟩
      have h6 : Real.sigmoid s ∈ Ioo (0:ℝ) 1 := ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
      refine ⟨Real.sigmoid s, ⟨h6.1.le, ?_⟩, ?_⟩
      · rw [← sig_lt g3]; exact Real.sigmoid_le_iff.2 hs
      · show pt (stp _ _) = _
        rw [stp_mid _ h6]
        have : N29_5Fin.lt (Real.sigmoid s) = s := Real.sigmoid_injective (sig_lt h6)
        rw [this]; rfl
  · rw [phy_eq, sig_lt g3]
    refine (congrArg Curve.trace (hL.past hv ho hj)).trans ?_
    rw [through_eq hL.cE ⟨t, ht, e⟩ (by rw [estp_zero]; exact fun h => OnePoint.infty_ne_coe _ h)]
    exact scale_trace hL.cE ⟨g3.1, g3.2.le⟩

theorem arm_range {a : OffRay} {u : ℂ} (h : Arm a u) : range a.pos = Complex.exp '' armPts a := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    rcases le_total 0 s with hs | hs
    · exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    · exact ⟨_, ⟨0, mem_Ici.2 le_rfl, rfl⟩, by rw [h.base 0 le_rfl, ← h.base s hs]; rfl⟩
  · rintro ⟨_, ⟨s, -, rfl⟩, rfl⟩; exact ⟨s, rfl⟩

/-- `sub_of_frontier` in any space. -/
theorem sub_frontier {X : Type} [TopologicalSpace X] {C P : Set X} (hC : IsPreconnected C) (h : (C ∩ P).Nonempty) (hF : Disjoint C (frontier P)) : C ⊆ P := by
  have h1 : ∀ w ∈ C, w ∈ closure P → w ∈ interior P := fun w hw hw' => by
    by_contra h2
    exact Set.disjoint_left.1 hF hw ⟨hw', h2⟩
  obtain ⟨w, hw, hwP⟩ := h
  refine (hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun w hw hw' => hw' (subset_closure (interior_subset hw))) (fun w hw => ?_) ⟨w, hw, h1 w hw (subset_closure hwP)⟩).trans interior_subset
  by_cases h2 : w ∈ closure P
  · exact .inl (h1 w hw h2)
  · exact .inr h2

/-- The component at zero of a set between the frontier of `Q` and `Q`. -/
theorem zc_same {B Q : Set Sph} (h1 : frontier Q ⊆ B) (h2 : B ⊆ Q) (h0 : pt 0 ∉ Q) : Zc B = Zc Q := by
  refine Subset.antisymm ?_ (zc_anti h2 h0)
  have hm : pt 0 ∈ Zc B := mem_connectedComponentIn (F := Bᶜ) fun h => h0 (h2 h)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hm ?_
  exact sub_frontier isPreconnected_connectedComponentIn ⟨pt 0, hm, h0⟩
    (by rw [frontier_compl]; exact Set.disjoint_left.2 fun w hw hw' => zc_sub B hw (h1 hw'))

theorem dom_sphere {G : HGraph} {c : ThinCut} (hp : pole ∈ (passed G c).trace) (hc : IsClosed (passed G c).trace) :
    onSphere (dom G c) = zeroComponent (passed G c).trace := by
  have h1 : IsOpen (pt ⁻¹' zeroComponent (passed G c).trace) := (zc_open hc).preimage OnePoint.continuous_coe
  have h2 : points (dom G c) = pt ⁻¹' zeroComponent (passed G c).trace := h1.interior_eq
  show pt '' points (dom G c) = _
  rw [h2]
  refine image_preimage_eq_of_subset fun y hy => ?_
  induction y using OnePoint.rec with
  | infty => exact absurd hp (zc_sub _ hy)
  | coe z => exact ⟨z, rfl⟩

/-- **`ArmStep` from the past in the logarithmic plane.** -/
theorem armStep_of (hS : SideStep) (hL : LandStep) : ArmStep := by
  intro K G p v hI hp hv
  filter_upwards [rdy_ae hL hS hI hp hv, pathStep' K G p hI hp] with x R ⟨S, H⟩ n j
  intro c hu
  have hu : deck j v.log ∈ sectorInterior p (sectorWalls p (shift x.rep (n * p.r))) := hu
  obtain ⟨a1, a2⟩ := R.arm n j
  obtain ⟨⟨_, -, _, T1⟩, _, -, _, T2⟩ := R.land n j hu
  have i1 := tl_inf (R.off n).la T1
  have i2 := tl_inf (R.off n).lc T2
  have B := R.side n j hu
  obtain ⟨τ, e1, e2⟩ := past_log H hv (R.off n) hu
  rw [e1] at B
  have h2 : armSet c = insert pole (pt '' (Complex.exp '' (armPts (regularArms p (shift x.rep (n * p.r)) (deck j v.log)).1 ∪
      armPts (regularArms p (shift x.rep (n * p.r)) (deck j v.log)).2))) := by
    show c.arms.1.physical.trace ∪ c.arms.2.physical.trace = _
    rw [show c.arms.1.physical.trace = _ from a1.trace i1, show c.arms.2.physical.trace = _ from a2.trace i2, arm_range a1, arm_range a2, image_union, image_union,
      ← insert_union_distrib]
  have hexp : ∀ s, phy S s = pt (Complex.exp (deck n (S s))) := fun s => by rw [exp_deck']; rfl
  have h3 : (passed G c).trace = insert pole (pt '' (Complex.exp '' ((fun s => deck n (S s)) '' Iic τ))) := by
    refine e2.trans (congrArg (insert pole) ?_)
    rw [image_image, image_image]
    exact image_congr fun s _ => hexp s
  have hcl : IsClosed (passed G c).trace := N9_8.isClosed_trace _
  have h4 : frontier (passed G c).trace ⊆ armSet c := by
    intro y hy
    have hyQ := hcl.frontier_subset hy
    rw [h3] at hyQ
    rcases hyQ with rfl | ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rw [h2]; exact .inl rfl
    rw [h2]
    refine .inr ⟨_, ⟨z, B.bdry ?_, rfl⟩, rfl⟩
    by_contra hzf
    have h5 : z ∈ interior ((fun s => deck n (S s)) '' Iic τ) := by
      by_contra h6; exact hzf ⟨subset_closure hz, h6⟩
    have h6 : IsOpen (pt '' (Complex.exp '' interior ((fun s => deck n (S s)) '' Iic τ))) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ isOpen_interior)
    refine hy.2 (mem_interior.2 ⟨_, ?_, h6, ⟨_, ⟨z, h5, rfl⟩, rfl⟩⟩)
    rw [h3]
    exact (image_mono (image_mono interior_subset)).trans (subset_insert _ _)
  have h5 : armSet c ⊆ (passed G c).trace := by
    rw [h2, h3]; exact insert_subset_insert (image_mono (image_mono B.arms))
  have h0 : pt 0 ∉ (passed G c).trace := by rw [show (passed G c).trace = _ from e2]; exact zero_off S τ
  refine ⟨⟨h4, h5, ?_⟩, i1, i2⟩
  rw [dom_sphere (by rw [h3]; exact .inl rfl) hcl]
  exact zc_same h4 h5 h0

end IGBlueprint.Lib.N53_1Fin

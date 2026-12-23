import IGBlueprint.Lib.N68_4FinClk

/-!
# Node 68.4: the block of a cut in the coordinate of the disc

`gD u r T`: the inverse map of the branch to `u` at the time `T`, from the disc to the disc of the half-plane. `Lif A c Q`: the block of the curve `A` in the domain of the cut
`c` is `gD ∘ Q`, where the path `Q` in the closed disc goes from the driver to the mark. `lif_of`: this holds if the block is `B.map c.f`, where the curve `B` is at its two ends
only at its start and at its end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)
open IGBlueprint.Lib.N36_2Fin (Shape)
open IGBlueprint.Lib.N49_1Fin (Cu)
open IGBlueprint.Lib.N47_2Fin (mem_cdisc cdisc_eq image_dth injOn_dth roundIn_dth dth_roundIn continuousOn_roundIn injOn_roundIn)

/-- The inverse map of the branch, from the disc to the disc of the half-plane. -/
def gD (u : ℂ) (r : Radial) (T : ℝ≥0) (z : ℂ) : ℂ := toRound (diskToHalf u (pt (r.inv T z)))

section Map

variable {u : ℂ} {r : Radial} {T : ℝ≥0}

theorem inv_ball (hW : Continuous r.W) (hg : diskGenerated r.W T) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : r.inv T z ∈ closedBall (0 : ℂ) 1 := by
  rw [← closD'] at hz ⊢; exact RadSew.radialInv_mem_closure hW hg.1 hz

theorem dth_cl (hu : u ∈ H) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : diskToHalf u (pt z) ∈ closure half := by
  rw [← image_dth hu]; exact mem_image_of_mem _ (mem_cdisc.2 (mem_closedBall_zero_iff.1 hz))

theorem gD_cont (hu : u ∈ H) (hW : Continuous r.W) (hg : diskGenerated r.W T) : ContinuousOn (gD u r T) (closedBall 0 1) := by
  refine N5_3Fin.continuousOn_toRound.comp (((N59_2Fin.continuous_diskToHalf u hu).comp OnePoint.continuous_coe).comp_continuousOn ?_) fun z hz => dth_cl hu (inv_ball hW hg hz)
  rw [← closD']; exact hg.1

theorem gD_norm (hu : u ∈ H) (hW : Continuous r.W) (hg : diskGenerated r.W T) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖gD u r T z‖ ≤ 1 :=
  N5_3Fin.norm_toRound (dth_cl hu (inv_ball hW hg hz))

/-- Two values of `gD` agree only if the values of the inverse map agree. -/
theorem gD_eq (hu : u ∈ H) (hW : Continuous r.W) (hg : diskGenerated r.W T) {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1)
    (e : gD u r T z = gD u r T w) : r.inv T z = r.inv T w := by
  have h1 := N5_3Fin.injOn_toRound (dth_cl hu (inv_ball hW hg hz)) (dth_cl hu (inv_ball hW hg hw)) e
  exact N49_1Fin.pt_inj (injOn_dth hu (mem_cdisc.2 (mem_closedBall_zero_iff.1 (inv_ball hW hg hz))) (mem_cdisc.2 (mem_closedBall_zero_iff.1 (inv_ball hW hg hw))) h1)

theorem gD_inj (hu : u ∈ H) (hW : Continuous r.W) (hg : diskGenerated r.W T) : InjOn (gD u r T) (ball 0 1) := fun _ hz _ hw e =>
  hg.2.2.1.injOn hz hw (gD_eq hu hW hg (ball_subset_closedBall hz) (ball_subset_closedBall hw) e)

theorem gD_diff (hu : u ∈ H) (hg : diskGenerated r.W T) : DifferentiableOn ℂ (gD u r T) (ball 0 1) := by
  have hD : ∀ z ∈ ball (0 : ℂ) 1, r.inv T z ∈ D := fun z hz => N20_1.radialDomain_subset (hg.2.2.1.mapsTo hz)
  have h1 : DifferentiableOn ℂ (fun z => N33_1Fin.dh u (r.inv T z)) (ball 0 1) := (N49_1Fin.dh_diff (y := u)).comp hg.2.1 hD
  have h2 : ∀ z ∈ ball (0 : ℂ) 1, N33_1Fin.dh u (r.inv T z) + Complex.I ≠ 0 := fun z hz e => by
    have h3 : 0 < (N33_1Fin.dh u (r.inv T z)).im := N33_1Fin.dh_mem hu (hD z hz)
    have h4 := congrArg Complex.im e
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h4; linarith
  refine ((h1.sub_const Complex.I).div (h1.add_const Complex.I) h2).congr fun z hz => ?_
  show toRound (diskToHalf u (pt (r.inv T z))) = _
  rw [N33_1Fin.diskToHalf_pt fun h => N33_1Fin.one_sub_ne (hD z hz) (by rw [h, sub_self])]
  rfl

/-- The image of the disc is the domain of the cut. -/
theorem gD_img (hu : u ∈ H) (hW : Continuous r.W) (hg : diskGenerated r.W T) {p : Sph} (hp : p ∈ closure half) :
    toRound p ∈ gD u r T '' ball 0 1 ↔ p ∈ N49_1Fin.Ur u r T := by
  constructor
  · rintro ⟨z, hz, e⟩
    rw [← N5_3Fin.injOn_toRound (dth_cl hu (inv_ball hW hg (ball_subset_closedBall hz))) hp e]
    exact ⟨_, ⟨_, hg.2.2.1.mapsTo hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hg.2.2.1.surjOn hw
    exact ⟨z, hz, rfl⟩

end Map

/-- The coordinate of the disc of a cut. -/
def cor (c : OneCut) (p : Sph) : ℂ := cis c.V * value (roundIn c.v p)

section Cor

variable {c : OneCut} (C : Cu c)
include C

theorem cor_pt {p : Sph} (hp : p ∈ closure half) : pt (value (roundIn c.v p)) = roundIn c.v p ∧ ‖value (roundIn c.v p)‖ ≤ 1 := by
  have h := (dth_roundIn C.v_mem hp).1
  rw [cdisc_eq] at h
  obtain ⟨w, hw, e⟩ := h
  rw [← e]; exact ⟨rfl, mem_closedBall_zero_iff.1 hw⟩

theorem cor_norm {p : Sph} (hp : p ∈ closure half) : ‖cor c p‖ ≤ 1 := by
  unfold cor; rw [norm_mul, norm_cis, one_mul]; exact (cor_pt C hp).2

theorem cor_f {p : Sph} (hp : p ∈ closure half) : toRound (c.f p) = gD c.u c.r c.t (cor c p) := by
  obtain ⟨h1, h2⟩ := cor_pt C hp
  have h3 := N49_2Fin.f_disk C (ζ := value (roundIn c.v p)) (by rw [closD']; exact mem_closedBall_zero_iff.2 h2)
  rw [h1, (dth_roundIn C.v_mem hp).2] at h3
  rw [h3]; rfl

theorem cor_cont : ContinuousOn (cor c) (closure half) := by
  refine continuousOn_const.mul ?_
  rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff]
  exact (continuousOn_roundIn C.v_mem).congr fun p hp => (cor_pt C hp).1

theorem cor_inj : InjOn (cor c) (closure half) := fun p hp q hq e => by
  have h1 := mul_left_cancel₀ (N49_1Fin.cis_ne _) e
  refine injOn_roundIn C.v_mem hp hq ?_
  rw [← (cor_pt C hp).1, ← (cor_pt C hq).1, h1]

theorem cor_zero : cor c (pt 0) = cis c.W := by
  have h0 : pt 0 ∈ closure half := N17_2Chart.pt_zero_mem
  have h1 := C.F_zero
  have h2 : c.F (pt 0) = pt (cor c (pt 0)) := by
    show atInfinity (fun z => cis c.V * z) (roundIn c.v (pt 0)) = _
    rw [← (cor_pt C h0).1]; rfl
  exact N49_1Fin.pt_inj (h2.symm.trans h1)

theorem cor_pole : cor c pole = cis c.V := by
  have h0 : pole ∈ closure half := N1_1.pole_mem_closure_half
  have h1 := C.F_pole
  have h2 : c.F pole = pt (cor c pole) := by
    show atInfinity (fun z => cis c.V * z) (roundIn c.v pole) = _
    rw [← (cor_pt C h0).1]; rfl
  exact N49_1Fin.pt_inj (h2.symm.trans h1)

/-- A point of the closed disc whose image is in the domain is in the open disc. -/
theorem gD_sep {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h : gD c.u c.r c.t z ∈ gD c.u c.r c.t '' ball 0 1) : z ∈ ball (0 : ℂ) 1 := by
  have hw : ‖cis (-c.V) * z‖ ≤ 1 := by rw [norm_mul, norm_cis, one_mul]; exact mem_closedBall_zero_iff.1 hz
  have hwb := mem_closedBall_zero_iff.2 hw
  have hp := dth_cl C.v_mem hwb
  have h1 := N49_2Fin.f_disk C (ζ := cis (-c.V) * z) (by rw [closD']; exact hwb)
  rw [← mul_assoc, N49_1Fin.cis_mul_neg, one_mul] at h1
  have h2 := (gD_img C.u C.cW C.gen (dth_cl C.u (inv_ball C.cW C.gen hz))).1 h
  rw [← h1] at h2
  have h3 : pole ∉ c.U := fun h => by obtain ⟨x, -, e⟩ := C.U_half h; exact OnePoint.coe_ne_infty x e
  have h4 := N36_2Fin.bd_of C.extended h3 _ hp h2
  obtain ⟨w, hw', e⟩ := (N49_1Fin.toHalf_D C.v_mem).symm.subset h4
  have h5 := N49_1Fin.pt_inj (injOn_dth C.v_mem (mem_cdisc.2 (mem_ball_zero_iff.1 hw').le) (mem_cdisc.2 hw) e)
  rw [h5] at hw'
  have := mem_ball_zero_iff.1 hw'
  rw [norm_mul, norm_cis, one_mul] at this
  exact mem_ball_zero_iff.2 this

end Cor

/-- **The block of the curve `A` in the domain of the cut `c`**, in the coordinate of the disc. -/
structure Lif (A : Curve) (c : OneCut) (Q : ℝ → ℂ) : Prop where
  blk : Blk (crv A) (gD c.u c.r c.t) Q (A.firstIn c.U) (A.lastIn c.U)
  lt : A.firstIn c.U < A.lastIn c.U
  qs : Q (A.firstIn c.U) = cis c.W
  ql : Q (A.lastIn c.U) = cis c.V

/-- **The lift of a block.** -/
theorem lif_of {A B : Curve} {c : OneCut} (C : Cu c) (hA : Shape A) (sA : N36_2Fin.Sparse A) (hB : Shape B) (sB : N36_2Fin.Sparse B) (zB : B.times (pt 0) = {0})
    (hb : A.singleBlock c.U) (h : A.inBlock c.U = B.map c.f) : ∃ Q, Lif A c Q := by
  obtain ⟨h0, hsl, h1, Θ, cΘ, mΘ, IΘ, Θs, Θl, hΘ⟩ := clock_of C.extended C.U_half sA.2 hB.2.2.2.1.le sB.2 hb h
  set s := A.firstIn c.U
  set l := A.lastIn c.U
  have hBc : ∀ t, B.run (Θ t) ∈ closure half := fun t => run_cl hB.2.2.2.1.le (IΘ t)
  have ms : s ∈ Icc s l := ⟨le_rfl, hsl.le⟩
  have ml : l ∈ Icc s l := ⟨hsl.le, le_rfl⟩
  have o0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have es : cor c (B.run (Θ s)) = cis c.W := by rw [Θs, show B.run 0 = pt 0 from hB.1]; exact cor_zero C
  have el : cor c (B.run (Θ l)) = cis c.V := by rw [Θl, show B.run 1 = pole from hB.2.1]; exact cor_pole C
  refine ⟨fun t => cor c (B.run (Θ t)), ⟨?_, hsl, es, el⟩⟩
  refine ⟨shape_pth hA, h0, h1, gD_cont C.u C.cW C.gen, gD_inj C.u C.cW C.gen, fun z hz => gD_sep C hz, fun z hz => gD_norm C.u C.cW C.gen hz, ?_,
    fun t _ => cor_norm C (hBc t), fun t ht => ?_, fun t ht hm => ?_, ?_, ?_, fun t ht e => ?_, fun t ht e => ?_⟩
  · exact (cor_cont C).comp ((N59_2Fin.continuous_run B).comp cΘ).continuousOn fun t _ => hBc t
  · show toRound (A.run t) = _
    rw [hΘ t ht]; exact cor_f C (hBc t)
  · have h2 := (gD_img C.u C.cW C.gen (run_cl hA.2.2.2.1.le ht)).1 hm
    exact ⟨csInf_le ⟨0, fun y hy => hy.1.1⟩ ⟨ht, h2⟩, le_csSup ⟨1, fun y hy => hy.1.2⟩ ⟨ht, h2⟩⟩
  · show ‖cor c (B.run (Θ s))‖ = 1
    rw [es, norm_cis]
  · show ‖cor c (B.run (Θ l))‖ = 1
    rw [el, norm_cis]
  · have h2 := cor_inj C (hBc t) (hBc s) e
    rw [Θs, show B.run 0 = pt 0 from hB.1] at h2
    have h3 : Θ t ∈ B.times (pt 0) := ⟨IΘ t, h2⟩
    rw [zB, mem_singleton_iff, ← Θs] at h3
    exact ht.1.ne (mΘ.injOn ⟨ht.1.le, ht.2.le⟩ ms h3).symm
  · have h2 := cor_inj C (hBc t) (hBc l) e
    rw [Θl, show B.run 1 = pole from hB.2.1] at h2
    have h3 : Θ t ∈ B.times pole := ⟨IΘ t, h2⟩
    rw [hB.2.2.1, mem_singleton_iff, ← Θl] at h3
    exact ht.2.ne (mΘ.injOn ⟨ht.1.le, ht.2.le⟩ ml h3)

/-- **Dense times in the domain.** -/
theorem dense_in {A : Curve} {c : OneCut} (C : Cu c) (hA : A.trace ⊆ closure half) (hb : A.singleBlock c.U) {S : Set ℝ}
    (hS : unitInterval ⊆ closure S) (hSI : S ⊆ unitInterval) :
    Ioo (A.firstIn c.U) (A.lastIn c.U) ⊆ closure (S ∩ {t | crv A t ∈ gD c.u c.r c.t '' ball 0 1}) := by
  intro x hx
  rw [_root_.mem_closure_iff]
  intro O hO hxO
  have h1 : x ∈ closure (A.inRegion c.U) := by rw [hb.2.1]; exact ⟨hx.1.le, hx.2.le⟩
  obtain ⟨y, hy1, hy2⟩ := _root_.mem_closure_iff.1 h1 O hO hxO
  have h2 : IsOpen (O ∩ A.run ⁻¹' c.U) := hO.inter (C.extended.1.2.1.1.preimage (N59_2Fin.continuous_run A))
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := _root_.mem_closure_iff.1 (hS hy2.1) _ h2 ⟨hy1, hy2.2⟩
  exact ⟨t, t1, t3, (gD_img C.u C.cW C.gen (run_cl hA (hSI t3))).2 t2⟩

end IGBlueprint.Lib.N68_4Fin

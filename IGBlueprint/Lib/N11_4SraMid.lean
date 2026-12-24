import IGBlueprint.Lib.N11_4SraBox
import IGBlueprint.Lib.N11_4SraFam

/-! # Node 11.4, `HullStepA`: the two containers at an end with a box

`holdN`: the levels from `11L/2` on, the tube of the middle, the front of the walk; `holdC`: the levels beyond `-6L`, the inner part of the box, the arcs after it.
Both closed (`holdN_closed`, `holdC_closed`) and disjoint (`hold_disj`). -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Sra
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdg

variable {J : Junction} {s : Side}

/-- The tube of the middle but its last patch, in the coordinates of the shields. -/
def mtb (J : Junction) : Set Sph := shiftH J ⁻¹' ⋃ k ∈ {k : ℕ | k + 1 < (J.A.mid J.i).broad.n}, closure ((J.A.mid J.i).broad.patch k)

theorem mtb_closed (J : Junction) : IsClosed (mtb J) :=
  (((finite_Iio (J.A.mid J.i).broad.n).subset fun k (hk : k + 1 < _) => (Nat.lt_succ_self k).trans hk).isClosed_biUnion
    fun _ _ => isClosed_closure).preimage (shiftH J).continuous

def holdN (J : Junction) (s : Side) : Set Sph := cup J.e (-(5 * J.L)) ∩ (cup J.e (11 / 2 * J.L) ∪ mtb J ∪ frt (J.edge J.h s))

def holdC (J : Junction) (s : Side) : Set Sph :=
  cap J.e (-(6 * J.L)) ∪ (closure half ∩ (inner (J.edge J.h s) ∪ aft (J.edge J.h s).box (J.edgeK J.h s)))

theorem box_valid (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) : (J.edge J.h s).box.valid := (hJ.models.edgeBox J.h s hs).valid.1

theorem holdN_closed (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) : IsClosed (holdN J s) :=
  (cup_closed _ _).inter (((cup_closed _ _).union (mtb_closed J)).union (frt_closed (box_valid hJ hs)))

theorem holdC_closed (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) : IsClosed (holdC J s) :=
  (cap_closed _ _).union (isClosed_closure.inter ((inner_closed (box_valid hJ hs)).union
    (aft_closed (box_valid hJ hs) (hJ.central.edgeCompact J.h s hs).1)))

/-- The tube of the middle misses the box. -/
theorem mtb_box (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) : Disjoint (mtb J) (J.edge J.h s).box.area := by
  rw [(hJ.models.edgeBox J.h s hs).box, disjoint_left]
  intro q h hq
  obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
  have hk' : k + 1 < (J.A.mid J.i).broad.n := hk
  have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits s hs).1.left
  refine disjoint_left.1 ap (?_ : dilation (Real.exp (J.e.sign * (J.a * J.L))) (shiftH J q) ∈ _) ?_
  · refine closure_mono ?_ (image_closure_subset_closure_image
      (N17_2Rev.continuous_dilation (Real.exp_pos _)) (mem_image_of_mem _ h))
    exact subset_biUnion_of_mem (u := fun k => dilation _ '' (J.A.mid J.i).broad.patch k)
      (show k ∈ Iio _ from (Nat.lt_succ_self k).trans hk')
  · rw [dil_shift, show (J.a : ℝ) * J.L + lag J = ((max J.a J.b : ℕ) : ℝ) * J.L by unfold lag; ring]
    exact mem_image_of_mem _ hq

/-- The tube of the middle misses the arcs of the walk. -/
theorem mtb_arc (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) (hx : (J.midK J.i).Nonempty) {y : Curve} (hy : y ∈ J.edgeK J.h s) : Disjoint (mtb J) y.trace := by
  rw [disjoint_left]
  intro q h hq
  obtain ⟨x, hx⟩ := hx
  obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
  refine disjoint_left.1 ((hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits s hs x hx y hy).2.2.1 k (Nat.zero_le _) hk) ?_ hq
  have h2 := image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos
    (J.e.sign * ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L)))) (mem_image_of_mem _ h)
  rwa [back_shift] at h2

/-- The front of the walk misses its arcs after the box. -/
theorem frt_aft (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) : Disjoint (frt (J.edge J.h s)) (aft (J.edge J.h s).box (J.edgeK J.h s)) := by
  have hb := hJ.models.edgeBox J.h s hs
  rw [disjoint_left]
  rintro q h ⟨y, hy, a, ha, b, hbI, hab, h1, rfl⟩
  obtain ⟨-, -, k3, -, k6⟩ := (hJ.central.edgeCompact J.h s hs).2 y hy
  rcases h with ⟨z, ⟨hz, h2, h3⟩, e⟩ | ⟨-, h⟩
  · rw [← hb.box] at k6
    exact k6.2 a ha b hbI hab h1 ⟨z, ⟨hz, by linarith, h3⟩, e⟩
  · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
    rw [hb.outer] at h
    have hk2 : k + 1 < (J.edge J.h s).outer.n := hk.2
    rw [hb.outer] at hk2
    refine disjoint_left.1 (k3 k hk.1 hk2) ?_ (mem_image_of_mem _ hbI)
    rw [N11_4Wlk.patch_zero]; exact h

/-- **The containers are disjoint.** -/
theorem hold_disj (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) (hx : (J.midK J.i).Nonempty) : Disjoint (holdN J s) (holdC J s) := by
  have hL := hJ.pos
  have hB := box_valid hJ hs
  rw [disjoint_left]
  rintro q ⟨h0, h⟩ (k | ⟨-, k⟩)
  · exact disjoint_left.1 (cup_cap (by linarith)) h0 k
  rcases h with (h | h) | h <;> rcases k with k | k
  · have h1 := inner_area _ k
    rw [(hJ.models.edgeBox J.h s hs).box] at h1
    exact h.2 (band_bey (by linarith) ((hJ.valid.2.1 J.h s hs).2.1 h1))
  · obtain ⟨y, hy, a, ha, b, hb, hab, h1, rfl⟩ := k
    exact disjoint_left.1 ((hJ.central.edgeCompact J.h s hs).2 y hy).2.2.2.1.1 (mem_image_of_mem _ hb) (subset_closure (not_bey (by linarith) h.2))
  · exact disjoint_left.1 (mtb_box hJ hs) h (inner_area _ k)
  · obtain ⟨y, hy, a, ha, b, hb, hab, h1, rfl⟩ := k
    exact disjoint_left.1 (mtb_arc hJ hs hx hy) h (mem_image_of_mem _ hb)
  · exact disjoint_left.1 (frt_inner hB) h k
  · exact disjoint_left.1 (frt_aft hJ hs) h k

/-! ### The middle up to its box -/

theorem shift_back (J : Junction) (q : Sph) : shiftH J (dilation (Real.exp (J.e.sign * offs J)) q) = q := by
  show dilation (Real.exp (J.e.sign * lag J)) _ = q
  rw [show offs J = -lag J from lag_eq J]
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt ((Real.exp (J.e.sign * lag J) : ℂ) * ((Real.exp (J.e.sign * -lag J) : ℂ) * w)) = pt w
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← mul_add, add_neg_cancel, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- The part of a chord up to its box is connected and begins at the end. -/
theorem toV_piece {B : EndBox} (hB : B.valid) {e : End} {x : Curve} (hx : halfChord x) :
    (B.toV (e.outward x)).trace ⊆ closure half ∧ IsPreconnected (B.toV (e.outward x)).trace ∧ e.turn (pt 0) ∈ (B.toV (e.outward x)).trace := by
  set z := e.outward x with hz
  have hzC := N11_3Fin.run_cont z
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hB z
  have hσ : σ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  refine ⟨(N14_1FinTrcInn.toV_sub hB z).trans (by rw [hz, N11_4Rdn.trace_outward]; exact hx.2.2), run_conn _ le_rfl le_rfl, ?_⟩
  rw [← (N11_4Rdn.outward_ends (e := e) hx).1, k.toV, N11_3Fin.seg_trace hzC N11_3Fin.I0 hσ, uIcc_of_le hσ.1]
  exact mem_image_of_mem _ ⟨le_rfl, hσ.1⟩

/-- **The middle up to its last visit of `v`.** -/
theorem mid_in (hJ : J.OK) {x : Curve} (hx : Uses (J.A.mid J.i) J.e x) :
    let T := (movedTo J.e (offs J) ((J.A.mid J.i).B.toV (J.e.outward x))).trace
    IsPreconnected T ∧ J.e.turn (pt 0) ∈ T ∧ ∀ q ∈ T, q ∈ cup J.e (-(5 * J.L)) ∧ (q ∈ cup J.e (11 / 2 * J.L) ∨ q ∈ mtb J) := by
  intro T
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  have hT := (hJ.models.midThrough J.i).1
  obtain ⟨hc, -, -, -, hfol⟩ := hx
  obtain ⟨p1, p2, p3⟩ := toV_piece (hJ.valid.1 J.i).1 (e := J.e) hc
  have eT : T = _ := moved_trace J.e (offs J) _
  rw [eT]
  refine ⟨p2.image _ (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn, ⟨_, p3, ?_⟩, ?_⟩
  · cases J.e
    · exact congrArg pt (mul_zero _)
    · show dilation _ (exchange (pt 0)) = exchange (pt 0)
      rw [N33_1Fin.exchange_zero]; rfl
  · rintro _ ⟨q, hq, rfl⟩
    have h0 : dilation (Real.exp (J.e.sign * offs J)) q ∈ closure half := N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (p1 hq)
    have hnear : ∀ r, q ∈ J.e.near r → dilation (Real.exp (J.e.sign * offs J)) q ∈ J.e.near (r - lag J) := fun r h =>
      (shift_near J _ _).1 (by rw [shift_back]; exact h)
    obtain ⟨k, hk, h⟩ := follows_mem hfol (by rw [N14_1.trace_rev_eq]; exact hq)
    refine ⟨⟨h0, near_cup (by linarith) (hnear _ (hT.banks k hk ⟨h, p1 hq⟩))⟩, ?_⟩
    by_cases h1 : k + 1 < (J.A.mid J.i).broad.n
    · right
      refine mem_preimage.2 ?_
      rw [shift_back]
      exact mem_biUnion (show k ∈ {k : ℕ | k + 1 < _} from h1) (subset_closure h)
    · left
      have h2 : k = (J.A.mid J.i).broad.n - 1 := by
        have : k < (J.A.mid J.i).broad.n := hk
        omega
      have h3 := hT.ends.2.2.1 ⟨h2 ▸ h, p1 hq⟩
      exact ⟨h0, near_cup (by linarith) (hnear _ h3)⟩

end IGBlueprint.Lib.N11_4Sra

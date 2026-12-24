import IGBlueprint.Lib.N11_4WlkFpt
import IGBlueprint.Lib.N11_4WlkPush

/-!
# Node 11.4, the departure of a walk: the closed set which holds the flanks, and the arc for the cut

In the coordinates of the box of a walk the middle is moved by `lag J`. `wP` holds what the middle label can cover up to
the level `14L`, `wZ` its central arcs there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4Wlk

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
  IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdn

variable {J : Junction} {s : Side}

/-- The tube of the middle and the levels beyond `7L`, in the coordinates of the middle. -/
def mtube (J : Junction) : Set Sph :=
  (⋃ k ∈ {k : ℕ | k + 1 < (J.A.mid J.i).broad.n}, closure ((J.A.mid J.i).broad.patch k)) ∪ closure (J.e.near (7 * J.L))

/-- The central arcs of the middle up to `15L`. -/
def mcore (J : Junction) : Set Sph := {q | ∃ y ∈ J.midK J.i, q ∈ y.trace} ∩ closure (J.e.near (-(15 * J.L)))

def wZ (J : Junction) : Set Sph := shiftH J ⁻¹' mcore J

/-- What the middle can cover; empty when it has no central arc. -/
def wM (J : Junction) : Set Sph := {q | (J.midK J.i).Nonempty ∧ shiftH J q ∈ mtube J ∪ mcore J}

def wP (J : Junction) : Set Sph := halfᶜ ∪ wM J

theorem closed_mtube (J : Junction) : IsClosed (mtube J) :=
  (((finite_Iio (J.A.mid J.i).broad.n).subset fun k (hk : k + 1 < _) => (Nat.lt_succ_self k).trans hk).isClosed_biUnion
    fun _ _ => isClosed_closure).union isClosed_closure

theorem closed_mcore (hJ : J.OK) : IsClosed (mcore J) :=
  (isClosed_traces (hJ.central.midCompact J.i).1).inter isClosed_closure

theorem closed_wZ (hJ : J.OK) : IsClosed (wZ J) := (closed_mcore hJ).preimage (shiftH J).continuous

theorem closed_wM (hJ : J.OK) : IsClosed (wM J) := by
  by_cases h : (J.midK J.i).Nonempty
  · have : wM J = shiftH J ⁻¹' (mtube J ∪ mcore J) := by
      ext q; exact ⟨fun k => k.2, fun k => ⟨h, k⟩⟩
    rw [this]
    exact ((closed_mtube J).union (closed_mcore hJ)).preimage (shiftH J).continuous
  · have : wM J = ∅ := by
      ext q; exact ⟨fun k => absurd k.1 h, fun k => absurd k (notMem_empty q)⟩
    rw [this]; exact isClosed_empty

theorem patch_zero (e : End) (T : Tube) (k : ℕ) : patchAt e 0 T k = T.patch k := by
  unfold patchAt
  rw [image_congr fun q _ => dil_zero e q, image_id']

theorem moved_mem (J : Junction) (x : Curve) {q : Sph} (h : shiftH J q ∈ x.trace) :
    q ∈ (movedTo J.e ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L) x).trace := by
  unfold movedTo
  rw [N7_1C.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _))]
  exact ⟨_, h, back_shift J q⟩

theorem shield_area (hJ : J.OK) (hs : J.allows (.walk s)) :
    (J.edge J.h s).box.area = (J.A.edge J.h s).B.area := by rw [(hJ.models.edgeBox J.h s hs).box]

/-- `P` and `Z` lie as `Seat` asks. -/
theorem walk_seat (hJ : J.OK) (hs : J.allows (.walk s)) (hy : (J.edgeK J.h s).Nonempty) :
    Seat (twin J s) (wP J) (wZ J) := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  obtain ⟨y, hy⟩ := hy
  have hval := hJ.valid.2.1 J.h s hs
  have hmix := fun x hx => hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits s hs x hx y hy
  -- the central arcs miss the box
  have hcb : ∀ q, shiftH J q ∈ mcore J → q ∉ (J.A.edge J.h s).B.area := by
    rintro q ⟨⟨x, hx, hq⟩, -⟩ k
    refine disjoint_left.1 (hmix x hx).2.2.2.2.1 (moved_mem J x hq) ⟨q, k, dil_zero J.e q⟩
  have hZa : Disjoint (wZ J) (J.edge J.h s).box.area := by
    rw [shield_area hJ hs]
    exact disjoint_left.2 hcb
  refine ⟨N17_2Far.isOpen_half.isClosed_compl.union (closed_wM hJ), subset_union_left, ?_, closed_wZ hJ, hZa, ?_, ?_⟩
  · show Disjoint (wP J) (J.edge J.h s).box.area
    rw [shield_area hJ hs, disjoint_left]
    rintro q (h | ⟨-, (h | h) | h⟩) hq
    · exact h (hval.1.2.2 hq)
    · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
      have hk' : k + 1 < (J.A.mid J.i).broad.n := hk
      have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits s hs).1.left
      refine disjoint_left.1 ap (?_ : dilation (Real.exp (J.e.sign * (J.a * J.L))) (shiftH J q) ∈ _) ?_
      · refine closure_mono ?_ (image_closure_subset_closure_image
          (N17_2Rev.continuous_dilation (Real.exp_pos _)) (mem_image_of_mem _ h))
        exact subset_biUnion_of_mem (u := fun k => dilation _ '' (J.A.mid J.i).broad.patch k)
          (show k ∈ Iio _ from (Nat.lt_succ_self k).trans hk')
      · rw [dil_shift, show (J.a : ℝ) * J.L + lag J = ((max J.a J.b : ℕ) : ℝ) * J.L by unfold lag; ring]
        exact mem_image_of_mem _ hq
    · have h1 : q ∈ J.e.near (6 * J.L - lag J) := (shift_near J _ _).1 (closure_near_sub (by linarith) h)
      exact near_bey (near_mono (show J.L ≤ 6 * J.L - lag J by linarith) h1) (band_bey (by linarith) (hval.2.1 hq))
    · exact hcb q h hq
  · show Disjoint (wZ J) (closure (J.e.near (6 * J.L)))
    rw [disjoint_left]
    rintro q ⟨⟨x, hx, hq⟩, -⟩ k
    have h5 := ((hJ.central.midCompact J.i).2 x hx).2.2.2.2.1.1
    refine disjoint_left.1 h5 hq (subset_closure ((shift_near J q _).2 ?_))
    exact near_mono (by linarith) (closure_near_sub (show 5 * J.L < 6 * J.L by linarith) k)
  · intro k hk
    rw [disjoint_left]
    rintro q ⟨⟨x, hx, hq⟩, -⟩ h
    have off := (hmix x hx).2.1 k (Nat.zero_le _) hk
    refine disjoint_left.1 off ?_ (moved_mem J x hq)
    rw [patch_zero]
    exact h

/-- **The arc for the cut**, from a chord which uses the shield label. -/
theorem walk_way (hJ : J.OK) (hs : J.allows (.walk s)) {c : Curve} (hc : Uses (J.A.edge J.h s) J.e c) :
    (J.edgeK J.h s).Nonempty ∧ Fed (twin J s) ∧ ∃ γ, Way (twin J s) (wP J) γ := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  have hbox := hJ.models.edgeBox J.h s hs
  have hval := hJ.valid.2.1 J.h s hs
  set B := (J.A.edge J.h s).B with hBd
  have hB : B.valid := hval.1
  obtain ⟨t, ht, hmem, hfar, -⟩ := hJ.central.edgeArc J.h s hs c hc
  obtain ⟨-, -, k3, k5, k6⟩ := (hJ.central.edgeCompact J.h s hs).2 _ hmem
  set b := centralPart (J.A.edge J.h s) J.e c with hb
  set z := J.e.outward c with hz
  have hzC := N11_3Fin.run_cont z
  have hzt : z.trace ⊆ closure half := by
    have h2 : z.trace = c.trace := by
      rw [hz]
      cases J.e
      · rfl
      · exact N14_1.trace_rev_eq c
    rw [h2]; exact hc.1.2.2
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hB z
  have hσ : σ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  have hbs : b = N11_3Fin.seg z.run σ 1 := by
    show B.fromV z = _
    unfold EndBox.fromV; rw [k.toV]
    have h := N11_3Fin.seg_after hzC N11_3Fin.I0 N11_3Fin.I1 hσ
    rw [← N11_3Fin.seg_run z, show (0:ℝ)+(1-0)*σ = σ by ring] at h
    exact h
  have hpass : B.passes z := hc.2.2.1
  have hσv : z.run σ ∈ B.v := by
    have h := hpass.2.1.2.1
    rwa [k.cross, (N11_3Fin.seg_ends hzC hσ k.T_mem).1] at h
  set y := b.part 0 t with hyd
  have hv : y.start ∈ B.v := by
    rw [hyd, N31_6.start_part]
    show b.start ∈ B.v
    rw [hbs, (N11_3Fin.seg_ends hzC hσ N11_3Fin.I1).1]
    exact hσv
  have hfin : y.finish ∉ J.e.near (-(20 * J.L)) := by
    rw [hyd, N31_6.finish_part]
    exact hfar
  have hyh : y.trace ⊆ closure half := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 : (b.part 0 t).trace ⊆ b.trace := by
      rw [N15_1.trace_part b le_rfl ht.1 ht.2]
      exact image_mono (Icc_subset_Icc_right ht.2)
    have h3 : b.trace = z.run '' Icc σ 1 := by
      rw [hbs, N11_3Fin.seg_trace hzC hσ N11_3Fin.I1, uIcc_of_le hσ.2]
    exact hzt (image_mono (Icc_subset_Icc_left hσ.1) (h3 ▸ h1 ⟨u, hu, rfl⟩))
  -- the set which the arc keeps off
  set E : Set Sph := ⋃ k ∈ {k : ℕ | 1 ≤ k ∧ k + 1 < (J.A.edge J.h s).broad.n}, closure ((J.A.edge J.h s).broad.patch k)
    with hE
  have hEc : IsClosed E := ((finite_Iio (J.A.edge J.h s).broad.n).subset
    fun k (hk : 1 ≤ k ∧ k + 1 < _) => (Nat.lt_succ_self k).trans hk.2).isClosed_biUnion fun _ _ => isClosed_closure
  have hMy : Disjoint (wM J) y.trace := by
    rw [disjoint_left]
    rintro q ⟨⟨x, hx⟩, h⟩ hq
    have mx := hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits s hs
    rcases h with (h | h) | ⟨⟨x', hx', h⟩, hn⟩
    · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
      refine disjoint_left.1 ((mx x hx y hmem).2.2.1 k (Nat.zero_le _) hk) ?_ hq
      have h2 := image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos
        (J.e.sign * ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L)))) (mem_image_of_mem _ h)
      rwa [back_shift] at h2
    · have h1 : q ∈ J.e.near (6 * J.L - lag J) := (shift_near J _ _).1 (closure_near_sub (by linarith) h)
      exact disjoint_left.1 k5.1 hq (subset_closure (near_mono (by linarith) h1))
    · have hh := ((hJ.central.midCompact J.i).2 x' hx').2.1
      obtain ⟨w, w0, w1, rfl⟩ := N14_1FinTrc.half_log.1 ((shift_half J q).1 (hh h))
      have hq1 : logPoint w ∈ J.e.near (-(20 * J.L)) := near_mono
        (show -(20 * J.L) ≤ -(16 * J.L) - lag J by linarith)
        ((shift_near J _ _).1 (closure_near_sub (by linarith) hn))
      have hre : |w.re| ≤ 20 * J.L := re_bound (b := 5 * J.L) (by linarith) hq1
        fun k => disjoint_left.1 k5.1 hq (subset_closure k)
      have := (mx x' hx' y hmem).1 w ⟨⟨⟨w0.le, w1.le⟩, moved_mem J x' h⟩, hre⟩ w ⟨⟨⟨w0.le, w1.le⟩, hq⟩, hre⟩
      rw [sub_self, norm_zero] at this
      exact absurd this (not_le.2 hJ.central.pos)
  have hEy : Disjoint E y.trace := by
    rw [disjoint_left]
    intro q h hq
    obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
    refine disjoint_left.1 (k3 k hk.1 hk.2) ?_ hq
    rw [patch_zero]; exact h
  have hBW : B.area ⊆ J.e.near (-(12 * J.L)) := fun p hp =>
    near_sub _ (by linarith) (Front.band_near J.e hL (hB.2.2 hp) (hval.2.1 hp))
  obtain ⟨γ, g1, g2, g3, g4, g5⟩ := push_arc hB hL hBW hv hyh hfin k6
    (((closed_wM hJ).union hEc).union (isClosed_closure (s := J.e.near (5 * J.L))))
    (Or.inr (subset_closure (end_near _ _)))
    (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hMy, hEy⟩, k5.1.symm⟩)
  obtain ⟨g3, g6⟩ := disjoint_union_left.1 g3
  obtain ⟨g3, g7⟩ := disjoint_union_left.1 g3
  refine ⟨⟨_, hmem⟩, ?_, γ, g1, g2, fun k hk hk' => ?_, g6.symm, g4, g5, disjoint_union_left.2
    ⟨disjoint_left.2 fun q h h' => h (g2 h'), g3⟩⟩
  · have h1 : (B.toV z).trace = z.run '' Icc 0 σ := by
      rw [k.toV, N11_3Fin.seg_trace hzC N11_3Fin.I0 hσ, uIcc_of_le hσ.1]
    refine ⟨(B.toV z).rev, hc.2.2.2.2, ?_, ?_, ?_⟩
    · rw [N31_6.start_rev, k.toV, (N11_3Fin.seg_ends hzC N11_3Fin.I0 hσ).2]
      exact hσv
    · rw [N14_1.trace_rev_eq, h1]
      exact (image_mono (Icc_subset_Icc le_rfl hσ.2)).trans hzt
    · show J.e.turn (pt 0) ∈ _
      rw [N14_1.trace_rev_eq, h1, ← N11_4FrD.outward_start J.e hc.1]
      exact mem_image_of_mem _ ⟨le_rfl, hσ.1⟩
  · show Disjoint (closure (patchAt J.e 0 (J.A.edge J.h s).broad k)) γ.trace
    rw [patch_zero]
    exact g7.mono_left (subset_biUnion_of_mem (u := fun k => closure ((J.A.edge J.h s).broad.patch k))
      (show k ∈ {k : ℕ | 1 ≤ k ∧ k + 1 < _} from ⟨hk, hk'⟩))

end Lib.N11_4Wlk
end IGBlueprint

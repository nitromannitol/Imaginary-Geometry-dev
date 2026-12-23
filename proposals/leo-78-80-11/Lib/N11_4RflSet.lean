import IGBlueprint.Lib.N11_4RflArc
import IGBlueprint.Lib.N10_9FinWin
import IGBlueprint.Lib.N14_1FinTrcRfiTst

/-!
# Node 11.4, `FlankStep`: the closed set which holds the flanks

For a side with a shield which is used: the closed patches of its tube but the last, the levels beyond `11L`, and
the part of the traces of the compact family `edgeK` which is not beyond `15L` towards the center. All this in the
coordinates of the shields and then moved to those of the box.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rfl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
  IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Fre

local notation "I" => unitInterval

/-! ### Levels -/

theorem closure_near_sub {e : End} {r r' : ℝ} (h : r' < r) : closure (e.near r) ⊆ e.near r' := fun _ hq =>
  N10_8Fin.not_high_low (neg_lt_neg h) (closure_near hq)

theorem re_bound {e : End} {a b : ℝ} (hab : b ≤ a) {z : ℂ} (h1 : logPoint z ∈ e.near (-a))
    (h2 : logPoint z ∉ e.near b) : |z.re| ≤ a := by
  have n0 : logPoint z ≠ pt 0 := fun h => Complex.exp_ne_zero z (OnePoint.coe_injective h)
  have np : logPoint z ≠ pole := OnePoint.coe_ne_infty _
  rw [abs_le]
  cases e
  · have h1' : low (- -a) (logPoint z) := h1
    have h2' : ¬ low (-b) (logPoint z) := h2
    rcases h1' with h | ⟨-, h⟩
    · exact absurd h n0
    · rw [N10_7Fin.level_logPoint] at h
      have h3 := not_lt.1 fun k => h2' (Or.inr ⟨np, k⟩)
      rw [N10_7Fin.level_logPoint] at h3
      constructor <;> linarith
  · rw [near_top] at h1 h2
    rcases h1 with h | ⟨-, h⟩
    · exact absurd h np
    · rw [N10_7Fin.level_logPoint] at h
      have h3 := not_lt.1 fun k => h2 (Or.inr ⟨n0, k⟩)
      rw [N10_7Fin.level_logPoint] at h3
      constructor <;> linarith

/-! ### The set -/

/-- What one shield label can cover, in the coordinates of the shields. -/
def reach1 (A : ArcLabel) (e : End) (L : ℝ) (K : Set Curve) : Set Sph :=
  ((⋃ k ∈ {k : ℕ | k + 1 < A.broad.n}, closure (A.broad.patch k)) ∪ closure (e.near (11 * L))) ∪
    ({q | ∃ y ∈ K, q ∈ y.trace} ∩ closure (e.near (-(15 * L))))

theorem isClosed_reach1 (A : ArcLabel) (e : End) (L : ℝ) {K : Set Curve} (hK : compactCurves K) :
    IsClosed (reach1 A e L K) := by
  refine (IsClosed.union ?_ isClosed_closure).union ((isClosed_traces hK).inter isClosed_closure)
  exact ((finite_Iio A.broad.n).subset fun k (hk : k + 1 < _) => (Nat.lt_succ_self k).trans hk).isClosed_biUnion
    fun _ _ => isClosed_closure

/-- The sides with a shield which some chord uses. -/
def used (J : Junction) : Set Side := {t | J.e.wallValue (J.p.wall t) ≠ 0 ∧ (J.edgeK J.h t).Nonempty}

/-- The closed set of `FlankStep`. -/
def hold (J : Junction) : Set Sph :=
  halfᶜ ∪ ⋃ t ∈ used J, shiftH J '' reach1 (J.A.edge J.h t) J.e J.L (J.edgeK J.h t)

theorem isClosed_hold {J : Junction} (hJ : J.OK) : IsClosed (hold J) := by
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have : Finite Side := Finite.of_injective (fun s : Side => match s with | .left => true | .right => false)
    (by intro a b; cases a <;> cases b <;> simp)
  exact hhalf.isClosed_compl.union ((toFinite (used J)).isClosed_biUnion fun t ht =>
    (shiftH J).isClosedMap _ (isClosed_reach1 _ _ _ (hJ.central.edgeCompact J.h t ht.1).1))

/-- Everything of a shielded flank which is not beyond `15L` lies in the set of its label. -/
theorem path_reach {A : ArcLabel} {e : End} {L : ℝ} (hT : Through A.broad e L 12) {K : Set Curve}
    {F : ℝ → Sph} {s t : ℝ} (P : FlankPath A e L K F s t) {u : ℝ} (hu : u ∈ I) (hn : F u ∈ e.near (-(15 * L))) :
    F u ∈ reach1 A e L K := by
  have hsI : s ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  rcases le_or_gt u s with h1 | h1
  · obtain ⟨i, hi, h2⟩ := P.tube u ⟨hu.1, h1⟩
    refine Or.inl ?_
    by_cases h3 : i + 1 < A.broad.n
    · exact Or.inl (mem_biUnion h3 (subset_closure h2))
    · have h4 : i = A.broad.n - 1 := by omega
      have h5 := hT.ends.2.2.1 ⟨h4 ▸ h2, P.half u hu⟩
      rw [show ((12 : ℝ) - 1) * L = 11 * L by ring] at h5
      exact Or.inr (subset_closure h5)
  · rcases le_or_gt u t with h2 | h2
    · exact Or.inr ⟨⟨_, P.arc, (seg_mem P.cont hsI P.t_mem P.s_mem.2).2 ⟨u, ⟨h1.le, h2⟩, rfl⟩⟩, subset_closure hn⟩
    · exact absurd hn (P.far u ⟨h2.le, hu.2⟩)

/-! ### Off the middle box -/

/-- The way back from the box to the shields. -/
theorem dil_shift (J : Junction) (m : ℝ) (q : Sph) :
    dilation (Real.exp (J.e.sign * m)) (shiftH J q) = dilation (Real.exp (J.e.sign * (m + lag J))) q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt ((Real.exp (J.e.sign * m) : ℂ) * ((Real.exp (J.e.sign * lag J) : ℂ) * w)) =
      pt ((Real.exp (J.e.sign * (m + lag J)) : ℂ) * w)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, mul_add]

theorem dil_zero (e : End) (q : Sph) : dilation (Real.exp (e.sign * 0)) q = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt ((Real.exp (e.sign * 0) : ℂ) * w) = pt w
    rw [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- The offset of the middle in the frame of the shields is minus the lag. -/
theorem lag_eq (J : Junction) : (J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L = -lag J := by
  unfold lag; ring

theorem back_shift (J : Junction) (q : Sph) :
    dilation (Real.exp (J.e.sign * ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L))) (shiftH J q) = q := by
  rw [lag_eq, dil_shift, neg_add_cancel, dil_zero]

/-- `Central.mixed` speaks of the box only when there is a middle arc; a chord which uses the middle label gives one. -/
theorem hold_box {J : Junction} (hJ : J.OK) (hU : ∃ c, Uses (J.box .redraw).X J.e c) : Disjoint (hold J) (J.box .free).F.box.area := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  have hv := (hJ.models.midBox J.i).box
  show Disjoint (hold J) (J.mid J.i).box.area
  have hvalid := (hJ.valid.1 J.i)
  rw [hv, disjoint_left]
  rintro p (h | h) hp
  · exact h (hvalid.1.2.2 hp)
  · obtain ⟨t, ⟨ht, y, hy⟩, q, hq, rfl⟩ := mem_iUnion₂.1 h
    rcases hq with (hq | hq) | ⟨⟨y, hy, hq⟩, -⟩
    · obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 hq
      have hk' : k + 1 < (J.A.edge J.h t).broad.n := hk
      have ap := (hJ.models.apart J.i J.h J.j J.a J.b hJ.fits t ht).1.right
      refine disjoint_left.1 ap (mem_image_of_mem _ hp) ?_
      rw [dil_shift, show (J.a : ℝ) * J.L + lag J = ((max J.a J.b : ℕ) : ℝ) * J.L by unfold lag; ring]
      refine closure_mono ?_ (image_closure_subset_closure_image
        (N17_2Rev.continuous_dilation (Real.exp_pos _)) (mem_image_of_mem _ hq))
      exact subset_biUnion_of_mem (u := fun k => dilation _ '' (J.A.edge J.h t).broad.patch k)
        (show k ∈ Iio _ from (Nat.lt_succ_self k).trans hk')
    · have h1 : shiftH J q ∈ J.e.near J.L :=
        (shift_near J _ _).2 (closure_near_sub (by linarith) hq)
      exact near_bey h1 (band_bey (by linarith) (hvalid.2.1 hp))
    · have mx := (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht)
      obtain ⟨x, hx⟩ : (J.midK J.i).Nonempty := by
        obtain ⟨c, hc⟩ := hU
        obtain ⟨u, -, hu, -⟩ := hJ.central.midArc J.i c hc
        exact ⟨_, hu⟩
      exact disjoint_left.1 (mx x hx y hy).2.2.2.2.2 hq ⟨_, hp, back_shift J q⟩

/-! ### Off the middle arcs -/

theorem hold_mid {J : Junction} (hJ : J.OK) : ∀ c ∈ J.midK J.i, Disjoint (hold J) c.trace := by
  intro x hx
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  obtain ⟨-, hh, -, -, hst, -⟩ := (hJ.central.midCompact J.i).2 x hx
  rw [disjoint_left]
  rintro p (h | h) hp
  · exact h (hh hp)
  · obtain ⟨t, ⟨ht, y', hy'⟩, q, hq, rfl⟩ := mem_iUnion₂.1 h
    have hqx : q ∈ (movedTo J.e ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L) x).trace := by
      unfold movedTo
      rw [N7_1C.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _))]
      exact ⟨_, hp, back_shift J q⟩
    rcases hq with (hq | hq) | ⟨⟨y, hy, hq⟩, hn⟩
    · obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 hq
      have off := (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht x hx y' hy').2.1 k (Nat.zero_le _) hk
      refine disjoint_left.1 off ?_ hqx
      have e : patchAt J.e 0 (J.A.edge J.h t).broad k = (J.A.edge J.h t).broad.patch k := by
        unfold patchAt
        rw [image_congr fun q _ => dil_zero J.e q, image_id']
      rwa [e]
    · have h1 : shiftH J q ∈ J.e.near (5 * J.L) :=
        (shift_near J _ _).2 (closure_near_sub (by linarith) hq)
      exact disjoint_left.1 hst.1 hp (subset_closure h1)
    · have sep := (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht x hx y hy).1
      obtain ⟨z, z0, z1, rfl⟩ := N14_1FinTrc.half_log.1 ((shift_half J q).1 (hh hp))
      have hy5 := ((hJ.central.edgeCompact J.h t ht).2 y hy).2.2.2.1.1
      have hre : |z.re| ≤ 20 * J.L := re_bound (b := 5 * J.L) (by linarith)
        (closure_near_sub (by linarith) hn) fun k => disjoint_left.1 hy5 hq (subset_closure k)
      have := sep z ⟨⟨⟨z0.le, z1.le⟩, hqx⟩, hre⟩ z ⟨⟨⟨z0.le, z1.le⟩, hq⟩, hre⟩
      rw [sub_self, norm_zero] at this
      exact absurd this (not_le.2 hJ.central.pos)

end IGBlueprint.Lib.N11_4Rfl

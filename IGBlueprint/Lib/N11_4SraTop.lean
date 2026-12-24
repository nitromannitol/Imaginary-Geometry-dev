import IGBlueprint.Lib.N11_4SraMid
import IGBlueprint.Lib.N11_4SraTxt

/-! # Node 11.4: `HullStepA` with the corrected clause `cen`

`hull_box`: an end with a box; the components of the two ends of the line in `holdN` and `holdC`. `hull_free`: an end without a box; the levels from `-5L` on and
the levels beyond `-6L`. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Sra
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Sde

variable {J : Junction} {i : Bool} {s : Side}

theorem boxed_ne (h : Boxed i J.e (J.p.wall s)) : J.e.wallValue (J.p.wall s) ≠ 0 := by
  cases i
  · exact ne_of_lt h
  · exact ne_of_gt h

theorem boxed_twin (h : Boxed i J.e (J.p.wall s)) : ¬ Twin i J.e (J.p.wall s) := by
  rintro ⟨rfl, h2⟩
  exact lt_asymm h2 h

theorem boxed_flat (h : Boxed i J.e (J.p.wall s)) : ¬ Flat i J.e (J.p.wall s) := by
  cases i
  · exact fun k => ne_of_lt h k
  · exact fun k => not_lt.2 k h

theorem midK_ne (hJ : J.OK) (h : ∃ c, Uses (J.A.mid J.i) J.e c) : (J.midK J.i).Nonempty := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨t, -, h, -⟩ := hJ.central.midArc J.i c hc
  exact ⟨_, h⟩

/-- A member of the family which begins in `v` and leads beyond `-20L`. -/
theorem arc_of (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) {c : Curve} (hc : Uses (J.A.edge J.h s) J.e c) :
    ∃ y ∈ J.edgeK J.h s, y.start ∈ (J.edge J.h s).box.v ∧ y.trace ⊆ closure half ∧ y.run 1 ∉ J.e.near (-(20 * J.L)) := by
  have hB := box_valid hJ hs
  have hbox := (hJ.models.edgeBox J.h s hs).box
  obtain ⟨t, ht, hmem, hfar, -⟩ := hJ.central.edgeArc J.h s hs c hc
  set z := J.e.outward c with hz
  have hzC := N11_3Fin.run_cont z
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hB z
  have hσ : σ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  have hbs : centralPart (J.A.edge J.h s) J.e c = N11_3Fin.seg z.run σ 1 := by
    unfold centralPart
    rw [← hbox]
    show (J.edge J.h s).box.fromV z = _
    unfold EndBox.fromV; rw [k.toV]
    have h := N11_3Fin.seg_after hzC N11_3Fin.I0 N11_3Fin.I1 hσ
    rw [← N11_3Fin.seg_run z, show (0:ℝ)+(1-0)*σ = σ by ring] at h
    exact h
  rw [hbs] at hmem hfar
  refine ⟨_, hmem, ?_, ?_, ?_⟩
  · rw [N31_6.start_part]
    show (N11_3Fin.seg z.run σ 1).start ∈ _
    rw [(N11_3Fin.seg_ends hzC hσ N11_3Fin.I1).1]
    have h := hc.2.2.1.2.1.2.1
    rw [← hbox, k.cross, (N11_3Fin.seg_ends hzC hσ k.T_mem).1] at h
    exact h
  · rw [N15_1.trace_part _ le_rfl ht.1 ht.2]
    refine (image_mono (Icc_subset_Icc_right ht.2)).trans ?_
    show (N11_3Fin.seg z.run σ 1).trace ⊆ _
    rw [N11_3Fin.seg_trace hzC hσ N11_3Fin.I1, uIcc_of_le hσ.2]
    refine (image_mono (Icc_subset_Icc_left hσ.1)).trans ?_
    show z.trace ⊆ _
    rw [hz, N11_4Rdn.trace_outward]
    exact hc.1.2.2
  · show ((N11_3Fin.seg z.run σ 1).part 0 t).finish ∉ _
    rw [N31_6.finish_part]
    exact hfar

/-- The bound of the levels between the two sets. -/
theorem lies_pair {N C : Set Sph} (hL : 0 < J.L) (hN : cup J.e (11 / 2 * J.L) ⊆ N) (hC : cap J.e (-(6 * J.L)) ⊆ C) : Lies N C (6 * J.L) := by
  intro p hp h
  refine lies_of (e := J.e) (fun k => h (Or.inl (hN ⟨hp, near_cup (by linarith) k⟩))) ?_
  by_contra k
  exact h (Or.inr (hC ⟨hp, k⟩))

theorem closure_cup (e : End) (r : ℝ) : closure half ∩ closure (e.near r) ⊆ cup e r := fun _ h => ⟨h.1, closure_near h.2⟩

/-- **An end with a box.** -/
theorem hull_box (hJ : J.OK) (hb : Boxed i J.e (J.p.wall s)) (hm : ∃ c, Uses (J.A.mid J.i) J.e c) (he : ∃ c, Uses (J.A.edge J.h s) J.e c) :
    ∃ N C, HullB J i s N C ∧ ∀ j : Fin 3, j ≠ 2 → Setup N C (fam₁ J i s j) (famY J i s) := by
  have hL := hJ.pos
  have hs := boxed_ne hb
  have hB := box_valid hJ hs
  have hM := midK_ne hJ hm
  have hbx := hJ.models.edgeBox J.h s hs
  obtain ⟨c₀, hc₀⟩ := he
  obtain ⟨y, hy, y0, y1, y2⟩ := arc_of hJ hs hc₀
  have hC := fun c hc => (hJ.central.edgeCompact J.h s hs).2 c hc
  have hst : ∀ c ∈ J.edgeK J.h s, Straight (J.edge J.h s).box c := fun c hc => by rw [hbx.box]; exact (hC c hc).2.2.2.2
  have n0 : J.e.turn (pt 0) ∈ holdN J s := ⟨end_cup _ _, Or.inl (Or.inl (end_cup _ _))⟩
  have c0 : J.e.turn pole ∈ holdC J s := Or.inl (other_cap _ _)
  have sC : holdC J s ⊆ closure half := union_subset (fun _ h => h.1) fun _ h => h.1
  obtain ⟨N, C, hP, hN, hC'⟩ := pair_of (holdN_closed hJ hs) (holdC_closed hJ hs) (hold_disj hJ hs hM) (fun _ h => h.1.1) sC n0 c0 (end_off _) (other_off _)
  have kN := mem_connectedComponentIn n0
  have kC := mem_connectedComponentIn c0
  have dN : cup J.e (11 / 2 * J.L) ⊆ connectedComponentIn (holdN J s) (J.e.turn (pt 0)) :=
    in_comp (cup_conn _ _) (fun q hq => ⟨cup_mono (by linarith) hq, Or.inl (Or.inl hq)⟩) (end_cup _ _) kN
  have dC : cap J.e (-(6 * J.L)) ⊆ connectedComponentIn (holdC J s) (J.e.turn pole) := in_comp (cap_conn _ _) subset_union_left (other_cap _ _) kC
  have sI : inner (J.edge J.h s) ⊆ closure half := (inner_area _).trans (hB.2.2.trans subset_closure)
  have iC : inner (J.edge J.h s) ⊆ connectedComponentIn (holdC J s) (J.e.turn pole) := by
    obtain ⟨u, hu, u1, u2⟩ := straight_far hB (hst y hy) y0 hy
    have h1 : y.run '' Icc u 1 ⊆ connectedComponentIn (holdC J s) (J.e.turn pole) := by
      refine in_comp (run_conn y hu.1 le_rfl) ?_ (mem_image_of_mem _ (⟨hu.2, le_rfl⟩ : (1 : ℝ) ∈ Icc u 1)) (dC ⟨y1 (mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩), ?_⟩)
      · rintro _ ⟨b, hb, rfl⟩
        exact Or.inr ⟨y1 (mem_image_of_mem _ ⟨hu.1.trans hb.1, hb.2⟩), Or.inr (u2 b hb)⟩
      · exact not_near_mono (by linarith) y2
    exact in_comp (inner_conn hB) (fun q hq => Or.inr ⟨sI hq, Or.inl hq⟩) u1 (h1 (mem_image_of_mem _ ⟨le_rfl, hu.2⟩))
  refine ⟨N, C, ⟨hP, (closure_cup _ _).trans (dN.trans hN), dC.trans hC', fun x hx => ?_, fun _ c hc hf => ?_, fun _ => iC.trans hC',
    fun _ c hc hv r₀ h0 t ht hin _ hoff => ?_, fun h => absurd h (boxed_twin hb), fun h => absurd h (boxed_flat hb)⟩, fun j hj => ?_⟩
  · obtain ⟨m1, m2, m3⟩ := mid_in hJ hx
    exact (in_comp (P := holdN J s) m1 (fun q hq => ⟨(m3 q hq).1, Or.inl (m3 q hq).2⟩) m2 kN).trans hN
  · have hT := hJ.models.edgeThrough J.h s hs
    rw [← hbx.outer] at hT
    obtain ⟨f1, q, f2, f3⟩ := front_in hB (hJ.models.edgeInner J.h s hs) hT hc hf
    have hsub : ((J.edge J.h s).box.toV c).trace ⊆ closure half := (N14_1FinTrcInn.toV_sub hB c).trans hc
    have f4 : ((J.edge J.h s).box.toV c).trace ⊆ holdN J s := fun p hp => by
      refine ⟨⟨hsub hp, near_cup (by linarith) (f1 p hp).1⟩, ?_⟩
      rcases (f1 p hp).2 with h | h
      · exact Or.inl (Or.inl ⟨hsub hp, near_cup (by linarith) h⟩)
      · exact Or.inr h
    have f5 : q ∈ cup J.e (11 / 2 * J.L) := ⟨hsub f2, near_cup (by linarith) f3⟩
    exact (in_comp (run_conn _ le_rfl le_rfl) f4 f2 (dN f5)).trans hN
  · have g1 : c.run r₀ ∈ c.run '' Icc r₀ t := mem_image_of_mem _ ⟨le_rfl, ht.1⟩
    refine (in_comp (run_conn c h0.1 ht.2) ?_ g1 (iC hin)).trans hC'
    rintro _ ⟨r, hr, rfl⟩
    exact Or.inr ⟨(hoff r hr).1, piece_in hB (hst c hc) hv h0 ht hin (fun r hr => (hoff r hr).2) hc r hr⟩
  · have eY : famY J i s = (J.edge J.h s).K := ite_eq_left hb
    have hY := famY_box hJ hs
    have hK : ∀ c ∈ (J.edge J.h s).K, c.trace ⊆ (J.edge J.h s).box.area := fun c hc =>
      (hbx.valid.2.2.2.2.2.2.2.1 c hc).2.2.2.trans (image_mono fun _ h => h.1.1)
    rw [eY]
    by_cases h0 : j = 0
    · have e1 : fam₁ J i s j = {rayArc J s} := by unfold fam₁; rw [ite_eq_left h0, ite_eq_left hb]
      rw [e1]
      refine ⟨hP, ⟨_, lies_pair hL (dN.trans hN) (dC.trans hC')⟩, (ray_ok J s).1, hY.1, (ray_ok J s).2, hY.2, ?_⟩
      rintro c rfl c' hc' q ⟨q1, q2⟩
      exact absurd (hB.2.2 (hK c' hc' q2)) (rayArc_off J s q1).2
    · have e1 : fam₁ J i s j = famX J := ite_eq_right h0
      rw [e1]
      refine ⟨hP, ⟨_, lies_pair hL (dN.trans hN) (dC.trans hC')⟩, (famX_ok hJ).1, hY.1, (famX_ok hJ).2, hY.2, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ c' hc' q ⟨q1, q2⟩
      have h1 := (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits s hs x hx y hy).2.2.2.2.1
      refine absurd ?_ (disjoint_left.1 h1 q1)
      have h2 := hK c' hc' q2
      rw [hbx.box] at h2
      exact ⟨q, h2, dil_zero J.e q⟩

/-- The middle and the walk meet beyond `-6L` only. -/
theorem mid_walk (hJ : J.OK) (hs : J.e.wallValue (J.p.wall s) ≠ 0) {x y : Curve} (hx : x ∈ famX J) (hy : y ∈ J.edgeK J.h s) :
    x.trace ∩ y.trace ⊆ cap J.e (-(6 * J.L)) := by
  have hL := hJ.pos
  rintro q ⟨q1, q2⟩
  have hh := famX_half hJ hx q1
  refine ⟨subset_closure hh, fun k => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hx
  have sep := (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits s hs x hx y hy).1
  obtain ⟨z, z0, z1, rfl⟩ := N14_1FinTrc.half_log.1 hh
  have hy5 := ((hJ.central.edgeCompact J.h s hs).2 y hy).2.2.2.1.1
  have hre : |z.re| ≤ 20 * J.L := re_bound (b := 5 * J.L) (by linarith) (N11_4Rdn.near_mono (by linarith) k) fun k => disjoint_left.1 hy5 q2 (subset_closure k)
  have := sep z ⟨⟨⟨z0.le, z1.le⟩, q1⟩, hre⟩ z ⟨⟨⟨z0.le, z1.le⟩, q2⟩, hre⟩
  rw [sub_self, norm_zero] at this
  exact absurd this (not_le.2 hJ.central.pos)

/-- **An end without a box.** -/
theorem hull_free (hJ : J.OK) (hb : ¬ Boxed i J.e (J.p.wall s)) :
    ∃ N C, HullB J i s N C ∧ ∀ j : Fin 3, j ≠ 2 → Setup N C (fam₁ J i s j) (famY J i s) := by
  have hL := hJ.pos
  have hd : Disjoint (cup J.e (-(5 * J.L))) (cap J.e (-(6 * J.L))) := cup_cap (by linarith)
  obtain ⟨N, C, hP, hN, hC⟩ := pair_of (cup_closed J.e (-(5 * J.L))) (cap_closed J.e (-(6 * J.L))) hd (fun _ h => h.1) (fun _ h => h.1) (end_cup _ _) (other_cap _ _)
    (end_off _) (other_off _)
  have dN := ((cup_conn J.e (-(5 * J.L))).subset_connectedComponentIn (end_cup _ _) Subset.rfl).trans hN
  have dC := ((cap_conn J.e (-(6 * J.L))).subset_connectedComponentIn (other_cap _ _) Subset.rfl).trans hC
  have d0 : closure half ∩ closure (J.e.near 0) ⊆ N := (closure_cup _ _).trans ((cup_mono (by linarith)).trans dN)
  refine ⟨N, C, ⟨hP, (closure_cup _ _).trans ((cup_mono (by linarith)).trans dN), dC, fun x hx => ?_, fun h => absurd h hb, fun h => absurd h hb,
    fun h => absurd h hb, fun h => ⟨fun y hy => ?_, fun c _ _ t ht hr => d0 (hr t ⟨ht.1, le_rfl⟩)⟩, fun _ q hq => ?_⟩, fun j hj => ?_⟩
  · exact fun q hq => dN ((mid_in hJ hx).2.2 q hq).1
  · have hs : J.e.wallValue (J.p.wall s) ≠ 0 := ne_of_gt h.2
    intro q hq
    have hh := (toV_piece (hJ.valid.2.1 J.h s hs).1 (e := J.e) hy.1).1 hq
    obtain ⟨k, hk, h1⟩ := follows_mem hy.2.2.2.2 (by rw [N14_1.trace_rev_eq]; exact hq)
    exact dN ⟨hh, near_cup (by linarith) ((hJ.models.edgeThrough J.h s hs).banks k hk ⟨h1, hh⟩)⟩
  · refine d0 ⟨closure_minimal ?_ isClosed_closure hq.1, hq.2⟩
    rintro _ ⟨x, -, rfl⟩
    exact N4_5.pt_mem_closure_half (by simp)
  · have hl : Lies N C (6 * J.L) := lies_pair hL ((cup_mono (by linarith)).trans dN) dC
    have hY : Fam (famY J i s) := by
      unfold famY
      rw [ite_eq_right hb]
      split_ifs with h
      · exact famY_twin hJ (ne_of_gt h.2)
      · exact ray_ok J s
    by_cases h0 : j = 0
    · have e1 : fam₁ J i s j = ∅ := by unfold fam₁; rw [ite_eq_left h0, ite_eq_right hb]
      rw [e1]
      exact ⟨hP, ⟨_, hl⟩, none_ok.1, hY.1, none_ok.2, hY.2, fun c hc => absurd hc (notMem_empty c)⟩
    · have e1 : fam₁ J i s j = famX J := ite_eq_right h0
      rw [e1]
      refine ⟨hP, ⟨_, hl⟩, (famX_ok hJ).1, hY.1, (famX_ok hJ).2, hY.2, fun c hc c' hc' => ?_⟩
      unfold famY at hc'
      rw [ite_eq_right hb] at hc'
      split_ifs at hc' with h
      · exact (mid_walk hJ (ne_of_gt h.2) hc hc'.1).trans dC
      · rintro q ⟨q1, q2⟩
        rw [mem_singleton_iff.1 hc'] at q2
        exact absurd (famX_half hJ hc q1) (rayArc_off J s q2).2

/-- **`HullStepA` with the corrected clause.** -/
theorem hullStepB : HullStepB := fun J i s hJ _ hm he => by
  by_cases hb : Boxed i J.e (J.p.wall s)
  · exact hull_box hJ hb hm (he s (boxed_ne hb))
  · exact hull_free hJ hb

end IGBlueprint.Lib.N11_4Sra

import IGBlueprint.Lib.N49_2FinPro
import IGBlueprint.Lib.N49_2FinUni

/-!
# Node 49.2, step `ProjStep`: the union of the blocks projects to the radial path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole mem_cdisc)
open IGBlueprint.Lib.N49_1Fin (Ur Cr Cu Fine crd_of crd_eq openH pt_inj mem_chalf surv toHalf_zero sv_cr isClosed_cr)
open IGBlueprint.Lib.N36_2Fin (Past Sv sv_empty exists_cell isClosed_past Prj)

local notation "I" => unitInterval

variable {q : ℂ} {r r' : Radial} {T : ℝ≥0}

theorem cu_pt {c : OneCut} (h : Cu c) : c.f (pt c.v) = pt c.u := h.f_centre

/-- The path after a cut ends at the target. -/
theorem aft_whole {c : OneCut} (h : Cu c) (a : Aft c.index c.r r' c.t) (hr : Whole c.r) (h1 : r'.life = ⊤) (h2 : r'.valid) (h3 : Continuous r'.W) :
    Whole r' := by
  have hh := h.extended
  have hU := h.U_half
  have hz : ∀ ζ ∈ closure D, c.r.inv c.t (cis c.V * ζ) = 0 → ζ = 0 := fun ζ hζ e => by
    have e1 := f_disk h hζ
    rw [e, toHalf_zero, ← cu_pt h] at e1
    have m1 : diskToHalf c.v (pt ζ) ∈ closure half := by
      rw [← N47_2Fin.image_dth h.v_mem]
      exact ⟨pt ζ, mem_cdisc.2 (by rwa [closD, mem_closedBall_zero_iff] at hζ), rfl⟩
    have m2 : pt c.v ∈ half := ⟨_, h.v_mem, rfl⟩
    have m3 := half_of_img hh hU m1 (e1 ▸ hh.1.2.2.1.mapsTo m2)
    have e2 := hh.1.2.2.1.injOn m3 m2 e1
    rw [← toHalf_zero (u := c.v)] at e2
    exact pt_inj (N36_2Fin.inj_toHalf h.v_mem e2)
  refine ⟨h1, h2, ?_, h3⟩
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  set K := closure D \ Metric.ball (0:ℂ) ε
  have hK : IsCompact K := by
    refine IsCompact.diff ?_ Metric.isOpen_ball
    rw [closD]; exact isCompact_closedBall _ _
  have hc : ContinuousOn (fun ζ => ‖c.r.inv c.t (cis c.V * ζ)‖) K := by
    refine ((a.gen c.t).1.comp (by fun_prop) fun z hz => ?_).norm
    have := hz.1
    rw [closD, mem_closedBall_zero_iff] at this ⊢; rwa [norm_mul, norm_cis, one_mul]
  have htip : ∀ t, r'.tip t ∈ closure D := fun t => inv_clos h3 (a.gen' t) (RadSew.mem_closure_D_cis _)
  rcases K.eq_empty_or_nonempty with h0 | h0
  · refine Eventually.of_forall fun t => ?_
    by_contra hn
    exact (h0 ▸ (⟨htip t, fun h' => hn (mem_ball_zero_iff.1 h')⟩ : r'.tip t ∈ K) : r'.tip t ∈ (∅ : Set ℂ))
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn h0 hc
  have hm0 : 0 < ‖c.r.inv c.t (cis c.V * m)‖ := by
    rw [norm_pos_iff]
    intro e
    refine hm.2 ?_
    rw [hz m hm.1 e]; exact Metric.mem_ball_self hε
  have hl : Tendsto (fun t : ℝ≥0 => c.r.tip (c.t + t)) atTop (𝓝 0) :=
    hr.lim.comp (tendsto_atTop_mono (fun t => le_add_self) tendsto_id)
  filter_upwards [(NormedAddGroup.tendsto_nhds_zero.1 hl) _ hm0] with t ht
  by_contra hn
  have h5 := hmin (⟨htip t, fun h' => hn (mem_ball_zero_iff.1 h')⟩ : r'.tip t ∈ K)
  have h6 : c.r.inv c.t (cis c.V * r'.tip t) = c.r.tip (c.t + t) := a.tip_aft
  rw [← h6] at ht
  exact absurd ht (not_lt.2 h5)

/-- The data of one block. -/
structure Blk (q : ℂ) (r r' : Radial) (c : OneCut) (G B : Curve) (ι : I → I) : Prop where
  hu : c.u = q
  hr : c.r = r
  cu : Cu c
  aft : Aft c.index r r' c.t
  wh : Whole r'
  bl : Bl c.f (Ur q r c.t) G B ι
  cont : Continuous ι
  st : B.start = pt 0
  prj : B.projectsTo half (pt c.v) (r'.path.map (diskToHalf c.v))
  one : Once B c.v
  sp : N36_2Fin.Sparse B

namespace Blk

variable {c : OneCut} {G B : Curve} {ι : I → I} (h : Blk q r r' c G B ι)
include h

theorem f_pt : c.f (pt c.v) = pt q := (cu_pt h.cu).trans (congrArg pt h.hu)

theorem dom (t : ℝ≥0) : c.f '' Ur c.v r' t = Ur q r (c.t + t) := by
  have a := h.aft
  rw [← h.hr] at a
  rw [Ur_aft h.cu a t, h.hu, h.hr]

theorem tip (t : ℝ≥0) : c.f (tipH c.v r' t) = tipH q r (c.t + t) := by
  have a := h.aft
  rw [← h.hr] at a
  unfold tipH
  rw [tip_cut h.cu a t, h.hu, h.hr]

theorem v0 : pt c.v ≠ B.start := fun e => ne_zero_H h.cu.v_mem (pt_inj (e.trans h.st))

theorem vtr : pt c.v ∈ B.trace := h.bl.tr ▸ mem_chalf h.cu.v_mem

/-- The past of the curve at the entrance to the block contains the path. -/
theorem enter {t : ℝ≥0} (ht : c.t ≤ t) : ∃ s : I, tipH q r '' Icc c.t t ⊆ Past G (ι s) ∧ Disjoint (Ur q r t) (Past G (ι s)) := by
  obtain ⟨Q, hQ⟩ := (N36_2Fin.projects_iff h.vtr h.v0).1 h.prj
  obtain ⟨Φ, Φm, ΦI, Φr, ΦP, Φs, b1⟩ := branch_clock h.wh h.cu.v_mem
  obtain ⟨s, hs, e⟩ := hQ.img.symm.subset (⟨(ΦI (t - c.t)).1, (ΦI (t - c.t)).2.le⟩ : Φ (t - c.t) ∈ I)
  have h1 := hQ.past_sub hs
  rw [e, ΦP] at h1
  have hsI : s ∈ I := ⟨hs.1, hs.2.trans hQ.le⟩
  have h2 := hQ.sv s hs
  rw [e, ΦP, (sv_cr h.wh h.cu.v_mem _).2.1] at h2
  refine ⟨⟨s, hsI⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine h.bl.past_img ⟨s, hsI⟩ ⟨tipH c.v r' (x - c.t), h1 ⟨_, ⟨_, ⟨x - c.t, ⟨zero_le, tsub_le_tsub_right hx.2 _⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [h.tip, add_tsub_cancel_of_le hx.1]
  · rw [Set.disjoint_left]
    intro y hy hy'
    have e1 : c.t + (t - c.t) = t := add_tsub_cancel_of_le ht
    have hn : pt c.v ∉ Past B s := fun h' => by
      rw [sv_empty h'] at h2
      exact (Ur_nonempty h.wh h.cu.v_mem (t - c.t)).ne_empty h2.symm
    rw [← e1, ← h.dom, ← h2] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h3 := (exists_cell (isClosed_past B s) (mem_chalf h.cu.v_mem) hn).sub hx
    exact h3.2 ((h.bl.mem_past (s := ⟨s, hsI⟩) h3.1).1 hy')

/-- **The survivor in the block.** -/
theorem surv' (hw : Whole r) (hq : q ∈ H) {s : I} (hs : pt c.v ∉ Past B s) (hcr : Cr q r c.t ⊆ Past G (ι s)) :
    Sv (Past G (ι s)) (pt q) = c.f '' Sv (Past B s) (pt c.v) := by
  rw [← h.f_pt]
  refine h.bl.sv h.cu.v_mem hs fun S hS h1 h2 => ?_
  rw [(sv_cr hw hq c.t).2.2]
  rw [h.f_pt] at h1
  exact hS.subset_connectedComponentIn h1 fun x hx => ⟨(h2 hx).1, fun h' => (h2 hx).2 (hcr h')⟩

theorem mem_q {s : I} : pt q ∈ Past G (ι s) ↔ pt c.v ∈ Past B s := by
  rw [← h.f_pt]; exact h.bl.mem_past ⟨_, h.cu.v_mem, rfl⟩

end Blk

/-- **The union of the blocks projects to the path.** -/
theorem proj_blocks (hw : Whole r) (hq : q ∈ H) (hst : r.W 0 = 2 * q.arg) {G : Curve} (g0 : G.start = pt 0) (gtr : G.trace = closure half)
    (gsp : N36_2Fin.Sparse G) {c : ℕ → OneCut} {r' : ℕ → Radial} {B : ℕ → Curve} {ι : ℕ → I → I} (h : ∀ n, Blk q r (r' n) (c n) G (B n) (ι n))
    (hT : Tendsto (fun n => (c n).t) atTop (𝓝 0)) (hpos : ∀ n, 0 < (c n).t) :
    G.projectsTo half (pt q) (r.path.map (diskToHalf q)) ∧ Once G q := by
  have tc : Continuous (tipH q r) := (N59_2Fin.continuous_diskToHalf q hq).comp (OnePoint.continuous_coe.comp hw.tip_cont)
  have t0 : tipH q r 0 = pt 0 := by
    have e : r.tip 0 = cis (2 * q.arg) := by rw [← hst]; exact N20_2.radialTip_time_zero (hw.gen 0)
    unfold tipH
    rw [e, ← N47_2Fin.roundIn_zero hq]
    exact (N47_2Fin.dth_roundIn hq (N17_2Chart.pt_zero_mem)).2
  have hCr : ∀ t, Cr q r t = tipH q r '' Icc 0 t := fun t => by
    unfold Cr Radial.trace; rw [image_image, image_image]; rfl
  -- the path is in the past at the entrance to each block
  have hcr0 : ∀ n, Cr q r (c n).t ⊆ Past G (ι n 0) := fun n => by
    have h1 : ∀ x ∈ Ioc 0 (c n).t, tipH q r x ∈ Past G (ι n 0) := fun x hx => by
      obtain ⟨m, hm⟩ := (hT.eventually (Iio_mem_nhds hx.1)).exists
      have hm' : (c m).t < x := hm
      obtain ⟨s, s1, s2⟩ := (h m).enter (hm'.le.trans hx.2)
      have h3 : ι m s ≤ ι n 0 := by
        by_contra hlt
        have h4 : ∀ᶠ u in 𝓝 (0:I), ι n u < ι m s := (h n).cont.continuousAt.eventually (Iio_mem_nhds (not_le.1 hlt))
        obtain ⟨u, hu0, hu⟩ : ∃ u : I, 0 < u ∧ ι n u < ι m s := by
          have h5 : (𝓝[>] (0:I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
          obtain ⟨u, h6, h7⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0:I))
          exact ⟨u, h7, h6⟩
        obtain ⟨t', ht', v, hv, e⟩ := sparse_mem (h n).sp (a := 0) (b := u) ⟨le_rfl, zero_le_one⟩ u.2 hu0
        obtain ⟨tI, e'⟩ := run_of_times e
        have h9 : G.run (ι n ⟨t', tI⟩) ∈ Past G (ι m s) := ⟨_, ⟨(ι n ⟨t', tI⟩).2.1, ?_⟩, rfl⟩
        refine Set.disjoint_left.1 s2 ?_ h9
        · rw [(h n).bl.run]
          show (c n).f ((B n).run t') ∈ _
          rw [e']; exact (h n).bl.ext.1.2.2.1.mapsTo ⟨v, hv, rfl⟩
        · have h8 : (⟨t', tI⟩ : I) ≤ u := ht'.2.le
          exact ((h n).bl.mono.monotone h8).trans hu.le
      exact N36_2Fin.past_mono G h3 (s1 ⟨x, ⟨hm'.le, hx.2⟩, rfl⟩)
    rw [hCr]
    have h2 : closure (Ioc 0 (c n).t) = Icc 0 (c n).t := closure_Ioc (hpos n).ne
    rw [← h2]
    exact (image_closure_subset_closure_image tc).trans (closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx) (isClosed_past _ _))
  have hcr : ∀ n s, Cr q r (c n).t ⊆ Past G (ι n s) := fun n s =>
    (hcr0 n).trans (N36_2Fin.past_mono G ((h n).bl.mono.monotone (show (0:I) ≤ s from s.2.1)))
  -- each positive time before the target is in a block
  have loc : ∀ s ∈ I, 0 < s → pt q ∉ Past G s → ∃ (n : ℕ) (s' : I), ((ι n s' : I) : ℝ) = s := fun s hs hs0 hn => by
    obtain ⟨t, ht, v, hv, e⟩ := sparse_mem gsp (a := 0) (b := s) ⟨le_rfl, zero_le_one⟩ hs hs0
    obtain ⟨tI, e'⟩ := run_of_times e
    obtain ⟨n, hn'⟩ := (hT.eventually (Ur_exhaust hw hq (⟨v, hv, rfl⟩ : pt v ∈ half))).exists
    obtain ⟨t', e2⟩ := (h n).bl.mem ⟨t, tI⟩ (by show G.run t ∈ _; rw [e']; exact hn')
    refine ⟨n, ?_⟩
    have h1 : ι n 0 ≤ ⟨s, hs⟩ := by
      refine ((h n).bl.mono.monotone (show (0:I) ≤ t' from t'.2.1)).trans ?_
      rw [e2]; exact ht.2.le
    have h2 : (⟨s, hs⟩ : I) ≤ ι n 1 := by
      by_contra hlt
      have h3 : pt q ∈ Past G (ι n 1) := (h n).mem_q.2 (h n).vtr
      exact hn (N36_2Fin.past_mono G (not_le.1 hlt).le h3)
    obtain ⟨s', e3⟩ := mem_range_of_exists_le_of_exists_ge (h n).cont ⟨0, h1⟩ ⟨1, h2⟩
    exact ⟨s', congrArg Subtype.val e3⟩
  have P0 : Past G 0 = Cr q r 0 := by
    rw [hCr]; unfold Past
    rw [Icc_self, Icc_self, image_singleton, image_singleton, t0]; exact congrArg _ g0
  have B0 : ∀ n, (B n).trace = closure half := fun n => (h n).bl.tr
  have sv0 : Sv (Past G 0) (pt q) = Ur q r 0 := by rw [P0]; exact (sv_cr hw hq 0).2.1
  -- the survivors in a block
  have svn : ∀ (n : ℕ) (s' : I), pt (c n).v ∉ Past (B n) s' → Sv (Past G (ι n s')) (pt q) = (c n).f '' Sv (Past (B n) s') (pt (c n).v) :=
    fun n s' hs' => (h n).surv' hw hq hs' (hcr n s')
  refine ⟨proj_of hw hq g0 gtr (fun s hs hn => ?_) (fun t => ?_) (fun s hs t hn e hstr => ?_), ?_⟩
  · rcases hs.1.eq_or_lt with h0 | h0
    · exact ⟨0, by rw [← h0]; exact sv0⟩
    · obtain ⟨n, s', rfl⟩ := loc s hs h0 hn
      have hn' : pt (c n).v ∉ Past (B n) s' := fun h' => hn ((h n).mem_q.2 h')
      obtain ⟨t, ht⟩ := (surv (h n).wh (h n).cu.v_mem (h n).st (B0 n) (h n).prj).2 s' s'.2 hn'
      exact ⟨(c n).t + t, by rw [svn n s' hn', ht, (h n).dom]⟩
  · rcases eq_or_ne t 0 with rfl | h0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [P0]; exact off_cr hw hq 0, sv0⟩
    · obtain ⟨n, hn⟩ := (hT.eventually (Iio_mem_nhds (pos_iff_ne_zero.2 h0))).exists
      have hn : (c n).t < t := hn
      obtain ⟨s, hs, h1, h2⟩ := (surv (h n).wh (h n).cu.v_mem (h n).st (B0 n) (h n).prj).1 (t - (c n).t)
      refine ⟨ι n ⟨s, hs⟩, (ι n ⟨s, hs⟩).2, fun h' => h1 ((h n).mem_q.1 h'), ?_⟩
      rw [svn n ⟨s, hs⟩ h1, h2, (h n).dom, add_tsub_cancel_of_le hn.le]
  · rcases hs.1.eq_or_lt with h0 | h0
    · subst h0
      have h1 : t = 0 := Ur_time hw hq (e.symm.trans sv0)
      rw [h1, t0]; exact g0
    · obtain ⟨n, s', rfl⟩ := loc s hs h0 hn
      have hn' : pt (c n).v ∉ Past (B n) s' := fun h' => hn ((h n).mem_q.2 h')
      obtain ⟨Q, hQ⟩ := (N36_2Fin.projects_iff (h n).vtr (h n).v0).1 (h n).prj
      set τ := (B n).firstTime {pt (c n).v}
      have hs' : (s' : ℝ) < τ := not_le.1 fun h' => hn' ⟨τ, ⟨hQ.pos.le, h'⟩, hQ.at_⟩
      have hs2 : (s' : ℝ) ∈ Icc 0 τ := ⟨s'.2.1, hs'.le⟩
      have hne : ∀ x, x < τ → pt (c n).v ∉ Past (B n) x := fun x hx => hQ.not_mem hx
      have hrun := hQ.run s' hs2 fun s₁ h1 s₂ h2 l1 l2 heq => by
        have e3 := (hQ.inj s₁ h1 s₂ h2).1 heq
        have h3 : s₂ < τ := by
          refine lt_of_le_of_ne h2.2 fun h' => ?_
          have h4 : pt (c n).v ∈ Past (B n) s₂ := ⟨τ, ⟨hQ.pos.le, h'.ge⟩, hQ.at_⟩
          rw [sv_empty h4] at e3
          exact ((exists_cell (isClosed_past _ _) (mem_chalf (h n).cu.v_mem) (hne s₁ (l1.trans hs'))).nonempty).ne_empty e3
        have i1 : s₁ ∈ I := ⟨h1.1, h1.2.trans hQ.le⟩
        have i2 : s₂ ∈ I := ⟨h2.1, h2.2.trans hQ.le⟩
        refine hstr (ι n ⟨s₁, i1⟩) (ι n ⟨s₁, i1⟩).2 (ι n ⟨s₂, i2⟩) (ι n ⟨s₂, i2⟩).2 ((h n).bl.mono (show (⟨s₁, i1⟩ : I) < s' from l1))
          ((h n).bl.mono (show s' < (⟨s₂, i2⟩ : I) from l2)) (fun h' => hne s₂ h3 ((h n).mem_q.1 h')) ?_
        rw [svn n ⟨s₁, i1⟩ (hne s₁ (l1.trans hs')), svn n ⟨s₂, i2⟩ (hne s₂ h3), e3]
      obtain ⟨Φ, Φm, ΦI, Φr, ΦP, Φs, b1⟩ := branch_clock (h n).wh (h n).cu.v_mem
      have h5 := hQ.sv s' hs2
      have h6 : Q s' < 1 := by
        refine lt_of_le_of_ne (hQ.mapsQ hs2).2 fun h' => ?_
        have h7 : pt (c n).v ∈ Past ((r' n).path.map (diskToHalf (c n).v)) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, b1⟩
        rw [h', sv_empty h7] at h5
        exact ((exists_cell (isClosed_past _ _) (mem_chalf (h n).cu.v_mem) hn').nonempty).ne_empty h5
      obtain ⟨t', e4⟩ := Φs (Q s') ⟨(hQ.mapsQ hs2).1, h6⟩
      rw [← e4, Φr] at hrun
      rw [← e4, ΦP, (sv_cr (h n).wh (h n).cu.v_mem _).2.1] at h5
      rw [svn n s' hn', h5, (h n).dom] at e
      rw [(h n).bl.run, hrun, (h n).tip, Ur_time hw hq e]
  · obtain ⟨t, ht, hu⟩ := (h 0).one
    refine ⟨ι 0 ⟨t, ht.1⟩, ⟨(ι 0 ⟨t, ht.1⟩).2, ?_⟩, fun s hs => ?_⟩
    · rw [(h 0).bl.run]; show (c 0).f ((B 0).run t) = _
      rw [ht.2, (h 0).f_pt]
    · have hv : pt (c 0).v ∈ half := ⟨_, (h 0).cu.v_mem, rfl⟩
      have h1 : pt q ∈ Ur q r (c 0).t := (h 0).f_pt ▸ (h 0).bl.ext.1.2.2.1.mapsTo hv
      obtain ⟨t', e⟩ := (h 0).bl.mem ⟨s, hs.1⟩ (by show G.run s ∈ _; rw [hs.2]; exact h1)
      have e' : ((ι 0 t' : I) : ℝ) = s := congrArg Subtype.val e
      have h2 : (B 0).run t' = pt (c 0).v := by
        refine ((h 0).bl.inj hv ((h 0).bl.run_mem t') ?_).symm
        rw [(h 0).f_pt, ← (h 0).bl.run, e', hs.2]
      have h3 : (t' : ℝ) = t := hu t' ⟨t'.2, h2⟩
      rw [← e']; congr 2; exact Subtype.ext h3

/-- **The step `ProjStep`.** -/
theorem projStep : ProjStep := by
  intro s q r G hq F hG T r' B hT h
  obtain ⟨g0, -, gtr, gsp⟩ := hG
  have hcl : ∀ n, ∃ ι : I → I, Blk q r (r' n) ⟨q, r, ix s, T n⟩ G (B n) ι := fun n => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h n
    have C := F.cu hq h1
    have a : Aft (ix s) r (r' n) (T n) := F.aft h6 h7
    obtain ⟨ι, i1, i2, i3, i4⟩ := block_clock gsp h5 h2.2.2.2.1 C.extended h8 h9
    exact ⟨ι, rfl, rfl, C, a, aft_whole C a F.whole h6.life h6.valid h6.cW, ⟨C.extended, C.U_half, h2.2.2.2.1, i1, i3, i4⟩, i2, h2.1, h3, h4, h5⟩
  choose ι hι using hcl
  refine proj_blocks F.whole hq F.start g0 gtr gsp hι hT fun n => pos_iff_ne_zero.2 fun h0 => ?_
  have h1 : r.V (ix s) (T n) - r.W (T n) ∈ Ioo 0 (2*π) := (h n).1
  have h2 : T n = 0 := h0
  rw [h2, F.mark, F.start, show cotInt (gq (ix s) r) 0 = 0 from intervalIntegral.integral_same] at h1
  cases s <;> simp [Side.select] at h1

end IGBlueprint.Lib.N49_2Fin

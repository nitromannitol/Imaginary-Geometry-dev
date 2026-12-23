import IGBlueprint.Lib.N68_1FinHol
import IGBlueprint.Lib.N64_2FinBan

/-!
# Node 68.1: the banks after the entrance of the cell

`head`: from the lifted entrance on, the bank `s` of `u` is over the walk `d.ambient s`, once over each point, up to the root.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N57_2Fin (fmem cutI cut_first band_closed Is)
open IGBlueprint.Lib.N60_4Fin (Up exists_up)
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell} {a : ℝ} {P : SphereMap}

/-- The abbreviation for the lift of the cell of the situation. -/
abbrev Lf (d : TargetFrame) (u : ℂ) (C : Chamber) (D₀ : RoundCell) (a : ℝ) (P : SphereMap) : Prop :=
  Lft (d.toCell D₀) (d.toParent '' C.U) (d.relative D₀ u) u (fullLift d.K d.w u d.g) (N64_2Fin.entered d C)
    (N56_9Fin.radialPath d.K d.w u d.g) (N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)) a P

theorem open_disc {V : Set Sph} (hV : IsOpen V) (h : V ⊆ closure disc) : V ⊆ disc := fun x hx => by
  obtain ⟨z, hz⟩ : ∃ z, pt z = x := ⟨_, pt_value fun e => pole_cdisc (e ▸ h hx)⟩
  subst hz
  have h1 : pt ⁻¹' V ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 (mem_cdisc.1 (h hw))
  have h2 := interior_maximal h1 (hV.preimage OnePoint.continuous_coe) hx
  rw [interior_closedBall _ one_ne_zero] at h2
  exact ⟨z, h2, rfl⟩

/-- A contact of the banks is a cut of the path. -/
theorem contact_cut {Z : BankPair} {X : Curve} {z : Sph} {t : ℝ} (h : Z.ordered X) (hz : z ∈ Z.contacts) (e : X.run t = z) (ht : t ∈ Ioo (0:ℝ) 1) : Cut X.run t := by
  have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
  refine ⟨ht, fun x hx y hy hxy => ?_⟩
  have hxI : x ∈ I := ⟨hx.1, hx.2.trans htI.2⟩
  have hyI : y ∈ I := ⟨htI.1.trans hy.1, hy.2⟩
  have h1 := cut_split h hz htI e hxI hyI hx.2 hy.1 hxy
  have h2 := h.2.2.2.2.2.2.2.2.1 z hz
  exact ⟨N17_3Fin.visit_unique h2 hxI htI h1 e, N17_3Fin.visit_unique h2 hyI htI (hxy.symm.trans h1) e⟩

theorem coverIn_root {q : ℂ} (hq : q ∈ H) : diskToHalf q (cpt (2 * q.arg)) = pt 0 := by
  have h1 : coverDisk q pole = cpt (2 * q.arg) := by
    rw [← N57_2Fin.wp_zero, N57_2Fin.cover_wp, mul_zero, Complex.exp_zero, mul_one]; rfl
  rw [← h1]; exact N56_9Fin.coverIn_pole hq

variable (S : Sit d u C D₀)
include S

theorem Sit.zf_sub (s : Side) : (d.Z s).trace ⊆ closure disc := (walk_closed s).trans S.frm.closed_sub

/-- The walk in the half-plane is the walk in the disc. -/
theorem Sit.amb_seen (s : Side) : ∃ σ, Seen (d.Z s) (d.ambient s) d.toParent σ := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hw : (d.walks s).trace ⊆ closure half := by
    have h1 := S.frame.ord
    cases s
    · exact h1.2.2.1.2.2
    · exact h1.2.2.2.1.2.2
  have hs := N64_2Fin.out_strip
  have e : d.ambient s = (d.Z s).map d.toParent := by
    show (d.walks s).map (d.f ∘ exchange) = ((d.walks s).map (roundOut Complex.I)).map d.toParent
    rw [N17_2Chart.map_map hK (isClosed_closure (s := disc)).isCompact hw hs.1.1.2 (fun x hx => by
      rw [(N38_1Fin.frontier_strip hs).2.1]; exact mem_image_of_mem _ hx) (N64_2Fin.par_cont S.he S.he0).continuousOn]
    refine N17_2Chart.map_congr hw fun x hx => ?_
    show d.f (exchange x) = d.f (diskToHalf Complex.I (roundIn Complex.I (exchange x)))
    rw [(dth_roundIn N64_2Fin.I_mem (N17_2Raw.mapsTo_exchange hx)).2]
  rw [e]
  exact exists_seen (N64_2Fin.par_cont S.he S.he0).continuousOn ((N64_2Fin.par_inj S.he S.he0).mono (S.zf_sub s))

theorem Sit.amb_simple (s : Side) : (d.ambient s).Simple := by
  obtain ⟨σ, hσ⟩ := S.amb_seen s
  have h1 := (S.frame.band.1.1.1 s).1
  intro x hx y hy e
  obtain ⟨x', hx', rfl⟩ := intermediate_value_Icc zero_le_one hσ.cont.continuousOn (show x ∈ Icc (σ 0) (σ 1) by rwa [hσ.zero, hσ.one])
  obtain ⟨y', hy', rfl⟩ := intermediate_value_Icc zero_le_one hσ.cont.continuousOn (show y ∈ Icc (σ 0) (σ 1) by rwa [hσ.zero, hσ.one])
  rw [hσ.run _ hx', hσ.run _ hy'] at e
  rw [h1 hx' hy' (hσ.inj ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩ e)]

omit S in
/-- The part of the walk from a point on. -/
theorem amb_part (s : Side) {σ : ℝ → ℝ} (hσ : Seen (d.Z s) (d.ambient s) d.toParent σ) {b c : ℝ} (hb : b ∈ I) (hc : c ∈ I) (hbc : b ≤ c) :
    d.toParent '' ((d.Z s).run '' Icc b c) = (d.ambient s).run '' Icc (σ b) (σ c) := by
  ext x; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have htI : t ∈ I := ⟨hb.1.trans ht.1, ht.2.trans hc.2⟩
    exact ⟨σ t, ⟨hσ.mono.monotoneOn hb htI ht.1, hσ.mono.monotoneOn htI hc ht.2⟩, hσ.run t htI⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc hbc hσ.cont.continuousOn ht
    exact ⟨_, ⟨t', ht', rfl⟩, (hσ.run t' ⟨hb.1.trans ht'.1, ht'.2.trans hc.2⟩).symm⟩

/-- The early band of the frame, seen from the target. -/
theorem Sit.early_band (h : Lf d u C D₀ a P) (ha : 0 < a) : ∃ aY ∈ Ioo (0:ℝ) 1, aY = d.Y.firstTime {C.enter} ∧ Cut d.Y.run aY ∧
    let T := Eb d.Z d.Y aY
    (T.projected (fr d u)).bandLaw d.K ((d.Y.part 0 aY).map (fr d u)) ∧ pt 0 ∉ (T.projected (fr d u)).closed ∧
      (∀ s, (T s).trace ⊆ T.closed) ∧ T.closed ⊆ closure disc ∧ (T.projected (fr d u)).closed = fr d u '' T.closed := by
  have hf := S.frm
  have hB := S.frame.band.1
  have hP := pre_of_ordered hB.1
  obtain ⟨c1, c2, c3, c4, c5⟩ := hf.tiled
  have m1 := N4_1.firstTime_mem d.Y {C.enter}
  have m2 := N4_1.firstTime_mem d.Y {C.leave}
  have hC := hf.mem
  obtain ⟨σ, hσ⟩ := hf.x_eq
  have h0 : 0 < d.Y.firstTime {C.enter} := m1.1.lt_of_ne fun e => by
    have h1 := first_run c1
    rw [← e] at h1
    have h2 : (N64_2Fin.X d).run 0 = d.toCell D₀ (pt 0) := by rw [hf.cell_zero, ← h1]; have := hσ.run 0 ⟨le_rfl, zero_le_one⟩; rwa [hσ.zero] at this
    have h3 := h.cut.before 0 ⟨le_rfl, ha⟩
    have h4 := h.cut.head ha
    have h5 : (N64_2Fin.entered d C).start = (N64_2Fin.X d).run 0 := N31_6.start_part _ _ _
    have hcc : ContinuousOn (coverIn u) ((fullLift d.K d.w u d.g).part 0 a).trace := by
      refine (N59_2Fin.continuous_diskToHalf u S.hu).comp_continuousOn (h.lift.2.2.2.2.1.mono ?_)
      rw [N15_1.trace_part _ le_rfl ha.le h.cut.mem.2.le]; exact image_mono (Icc_subset_Icc le_rfl h.cut.mem.2.le)
    have h6 := (N59_2.map_endpoints hcc).1
    rw [h4, N31_6.start_part, h5, h2] at h6
    exact h3 (h6.symm.trans (hf.cell_zero.trans hf.lead_finish.symm))
  have h1 : d.Y.firstTime {C.enter} < 1 := c3.trans_le m2.2
  have hcut : Cut d.Y.run (d.Y.firstTime {C.enter}) := contact_cut hB.1 hC.1 (first_run c1) ⟨h0, h1⟩
  refine ⟨_, ⟨h0, h1⟩, rfl, hcut, ?_⟩
  intro T
  obtain ⟨t1, t2, t3⟩ := early_ordered hB.1 (begin_of hB.1 hcut)
  have hTs : T.closed ⊆ closure disc := t3.trans hf.closed_sub
  have hTd : ∀ B ∈ T.disks, B ∈ early d.Z.disks d.Y (d.Y.firstTime {C.enter}) := fun B hB' => t2 ▸ hB'
  have hsd : ∀ B ∈ T.disks, B.U ⊆ disc := fun B hB' => open_disc (N57_2Fin.disk_open hB') (subset_closure.trans ((disk_closed hB').trans hTs))
  have hE : Emb (fr d u) T T.disks := ⟨S.fr_cont.mono hTs, S.fr_inj.mono hTs, fun B hB' hp => pole_cdisc (subset_closure (hsd B hB' hp)),
    fun B hB' z hz => S.fr_conf (hsd B hB' hz)⟩
  have hTP := pre_of_ordered t1
  have p1 := pre_map hTP hE
  have p2 := closed_map hTP hE
  have hTc := band_closed T
  have hAc : IsClosed (T.projected (fr d u)).closed := band_closed _
  have hAn : IsConnected (T.projected (fr d u)).closedᶜ := by
    rw [p2]; exact disc_holes S.fr_cont S.fr_inj S.fr_maps S.fr_onto hTc hTs t1.2.2.2.2.2.2.2.2.2.2.2.1.isPreconnected
  have hAs : (T.projected (fr d u)).closed ⊆ closure disc := by rw [p2]; rintro _ ⟨x, hx, rfl⟩; exact S.fr_maps (hTs hx)
  have hAp : pole ∉ (T.projected (fr d u)).closed := fun h => pole_cdisc (hAs h)
  refine ⟨⟨ordered_of p1 hAc hAn, (fill_of p1 hAc hAn hAp).symm, hAs, fun h8 => absurd S.hK.2 (not_lt.2 h8)⟩, ?_, walk_closed, hTs, p2⟩
  rw [p2]
  rintro ⟨x, hx, e⟩
  have h2 : d.toParent x = pt u := by rw [← S.fr_back (hTs hx), e, ← N57_2Fin.cov_zero u]; exact N56_9Fin.coverIn_zero u
  obtain ⟨z, hz, e2⟩ := S.sur.2
  have h3 : x = z := N64_2Fin.par_inj S.he S.he0 (hTs hx) (hf.cl_sub (subset_closure hz)) (h2.trans e2.symm)
  subst h3
  rcases hx with hx | hx
  · obtain ⟨B, hB', hxB⟩ := mem_iUnion₂.1 hx
    have h4 := hTd B hB'
    have h5 : B ≠ C := fun e => by
      have h6 := h4.2
      rw [e] at h6; exact absurd c3 (not_lt.2 h6)
    exact disjoint_left.1 (hB.1.2.2.2.2.1 B h4.1 C hC h5) hxB hz
  · obtain ⟨s, hs⟩ := N57_2Fin.of_rim hx
    refine hf.rim_off (N57_2Fin.rim_of (s := s) ?_) hz
    rw [eb_trace] at hs
    exact image_mono (Icc_subset_Icc (fmem _ _).1 le_rfl) hs

/-- **The banks after the entrance.** -/
theorem Sit.head (h : Lf d u C D₀ a P) (s : Side) : let Z := geometricBanks d.K d.w u d.g s
    let β := bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s
    ∃ c ∈ I, (d.ambient s).run c = d.toCell D₀ (pt 0) ∧ coverIn u '' (Z.run '' Icc β 1) = (d.ambient s).run '' Icc c 1 ∧ InjOn (coverIn u) (Z.run '' Icc β 1) := by
  intro Z β
  have hf := S.frm
  have hocc := S.gd.shape.2.2.2.2
  have hZ := is_of hocc
  have hB := S.frame.band.1
  obtain ⟨σ, hσ⟩ := S.amb_seen s
  have m1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  rcases h.sep with h0 | hcut
  · have e0 : (fullLift d.K d.w u d.g).run a = pole := by rw [h0]; exact h.lift.2.1
    have hβ : β = 1 := by
      have h1 : Z.run 1 = (fullLift d.K d.w u d.g).run a := by rw [e0]; exact (hZ.ord.1 s).2.2.trans h.lift.2.1
      show Z.firstTime {_} = 1
      rw [← h1, N15_1.firstTime_run (hZ.ord.1 s).1 m1]
    have h2 : Z.run 1 = pole := (hZ.ord.1 s).2.2.trans h.lift.2.1
    have h3 : (d.ambient s).run 1 = pt 0 := by
      have h4 := hσ.run 1 m1
      rw [hσ.one] at h4
      have h5 : (d.Z s).run 1 = d.Y.start := (hB.1.1 s).2.2
      obtain ⟨σ', hσ'⟩ := hf.x_eq
      have h6 := hσ'.run 0 ⟨le_rfl, zero_le_one⟩
      rw [hσ'.zero] at h6
      rw [h4, h5]
      refine h6.symm.trans ?_
      have h7 : (N64_2Fin.entered d C).start = (N64_2Fin.X d).run 0 := N31_6.start_part _ _ _
      rw [← h7]
      have h8 := h.cut.pre 0 ⟨le_rfl, h.cut.mem.1⟩
      have h9 := h.cut.at'
      rw [e0, N56_9Fin.coverIn_pole S.hu] at h9
      -- the lead starts at the root
      have h10 := S.red.2.2.2.2.2.2.2.1
      have h11 : (N64_2Fin.entered d C).start = (interiorTarget d.K d.w u d.g).start := by
        rw [S.red.2.2.2.2.2.2.2.2.2.2]
        refine (N31_6.start_join ?_).symm
        have hdc := S.cel.disc
        have hc := S.cht
        have hm : ContinuousOn (d.toCell D₀) (interiorTarget d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)).trace := by
          refine hc.strip.1.1.2.mono ?_
          show ((N56_9Fin.radialPath _ _ _ _).map _).trace ⊆ _
          rw [N54_1Fin.trace_map_on (N59_2Fin.continuous_diskToHalf _ hc.hq).continuousOn]
          rintro _ ⟨x, hx, rfl⟩; exact dth_maps hc.hq (hdc.1 hx)
        rw [(N59_2.map_endpoints hm).1, hf.lead_finish, ← hf.cell_zero]
        congr 1
        show _ = ((N56_9Fin.radialPath _ _ _ _).map _).start
        rw [(N59_2.map_endpoints (N59_2Fin.continuous_diskToHalf _ hc.hq).continuousOn).1, hdc.2, ← coverIn_root hc.hq]
      rw [h11, ← S.proj]
      have hcc : ContinuousOn (coverIn u) (fullLift d.K d.w u d.g).trace := (N59_2Fin.continuous_diskToHalf u S.hu).comp_continuousOn h.lift.2.2.2.2.1
      rw [(N59_2.map_endpoints hcc).1, h.lift.2.1, N56_9Fin.coverIn_pole S.hu]
    refine ⟨1, m1, ?_, ?_, ?_⟩
    · rw [h3, hf.cell_zero, ← hf.lead_finish, ← h.cut.at', e0, N56_9Fin.coverIn_pole S.hu]
    · rw [hβ, Icc_self, image_singleton, image_singleton, image_singleton, h2, h3, N56_9Fin.coverIn_pole S.hu]
    · rw [hβ, Icc_self, image_singleton]; exact injOn_singleton _ _
  · have ha : 0 < a := hcut.1.1
    obtain ⟨aY, haY, eY, hcY, hband, h0A, hTs, hTd, hTc⟩ := S.early_band h ha
    set T := Eb d.Z d.Y aY with hT
    set A := T.projected (fr d u) with hA
    set X' := (d.Y.part 0 aY).map (fr d u) with hX'
    set L := fullLift d.K d.w u d.g with hL
    set E := Eb (geometricBanks d.K d.w u d.g) L a with hE
    have hEis : Is E (L.part 0 a) := early_is hZ hcut
    have hLc : ContinuousOn (coverDisk u) (L.part 0 a).trace := h.lift.2.2.2.2.1.mono (by
      rw [N15_1.trace_part _ le_rfl ha.le h.cut.mem.2.le]; exact image_mono (Icc_subset_Icc le_rfl h.cut.mem.2.le))
    have hLh : (L.part 0 a).trace ⊆ closure half := by
      rw [N15_1.trace_part _ le_rfl ha.le h.cut.mem.2.le]
      rintro _ ⟨t, ht, rfl⟩; exact h.lift.2.2.1 ⟨t, ⟨ht.1, ht.2.trans h.cut.mem.2.le⟩, rfl⟩
    -- the path in the disc
    obtain ⟨σ', hσ'⟩ := hf.x_eq
    have haYI : aY ∈ I := ⟨haY.1.le, haY.2.le⟩
    have hYs : (d.Y.part 0 aY).trace ⊆ closure disc := by
      refine Subset.trans ?_ hf.y_sub
      rw [N15_1.trace_part _ le_rfl haYI.1 haYI.2]; exact image_mono (Icc_subset_Icc le_rfl haYI.2)
    have hlead : N64_2Fin.entered d C = (d.Y.part 0 aY).map d.toParent := by
      rw [← hσ'.part ⟨le_rfl, zero_le_one⟩ haYI haYI.1, hσ'.zero, eY, ← hσ'.first hf.tiled.1]; rfl
    have hKd : IsCompact (closure disc) := isClosed_closure.isCompact
    have hKh : IsCompact (closure half) := isClosed_closure.isCompact
    have hproj : (L.part 0 a).map (coverDisk u) = X' := by
      have e1 : (L.part 0 a).map (coverIn u) = (d.Y.part 0 aY).map d.toParent := (h.cut.head ha).trans hlead
      have e2 := congrArg (fun c : Curve => c.map (roundIn u)) e1
      rw [N17_2Chart.map_map (h := coverIn u) (N4_1.isCompact_trace (L.part 0 a)) hKh Subset.rfl ((N59_2Fin.continuous_diskToHalf u S.hu).comp_continuousOn hLc)
        (fun x hx => cin_mem S.hu (hLh hx)) (continuousOn_roundIn S.hu),
        N17_2Chart.map_map hKd hKh hYs (N64_2Fin.par_cont S.he S.he0).continuousOn (fun x hx => S.par_mem hx) (continuousOn_roundIn S.hu)] at e2
      refine (N17_2Chart.map_congr Subset.rfl fun x hx => ?_).trans e2
      exact disc_of S.hu (hLh hx)
    have hXA : X'.trace ⊆ A.closed := trace_closed (pre_of_ordered hband.1)
    have hstart : X'.start = pt (cis (2 * u.arg)) := by
      rw [← hproj, (N59_2.map_endpoints hLc).1, N31_6.start_part, show L.run 0 = pole from h.lift.2.1]
      rw [← N57_2Fin.wp_zero, N57_2Fin.cover_wp, mul_zero, Complex.exp_zero, mul_one]
    obtain ⟨g, G⟩ := exists_up S.hu hband hstart h0A
    have hrun : ∀ t ∈ Icc (0:ℝ) a, L.run t ∈ (L.part 0 a).trace := fun t ht => by
      rw [N15_1.trace_part _ le_rfl ha.le h.cut.mem.2.le]; exact ⟨t, ht, rfl⟩
    have hcA : ∀ x ∈ (L.part 0 a).trace, coverDisk u x ∈ A.closed := fun x hx => hXA (by
      rw [← hproj, N54_1Fin.trace_map_on hLc]; exact ⟨x, hx, rfl⟩)
    have hback : ∀ x ∈ (L.part 0 a).trace, g (coverDisk u x) = x := by
      intro x hx
      rw [N15_1.trace_part _ le_rfl ha.le h.cut.mem.2.le] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have hLr := N59_2Fin.continuous_run L
      have hne : ∀ r ∈ Icc (0:ℝ) a, L.run r ≠ pt 0 := fun r hr => run_ne h.lift ⟨hr.1, hr.2.trans_lt h.cut.mem.2⟩
      have hne' : ∀ r ∈ Icc (0:ℝ) a, g (coverDisk u (L.run r)) ≠ pt 0 := fun r hr => G.ne _ (hcA _ (hrun r hr))
      have c1 : ContinuousOn (fun r => Complex.I * wc (L.run r)) (Icc 0 a) := continuousOn_const.mul fun r hr =>
        ContinuousAt.comp_continuousWithinAt (g := wc) (N59_2Fin.continuousAt_wc (hne r hr)) hLr.continuousWithinAt
      have c2 : ContinuousOn (fun r => g (coverDisk u (L.run r))) (Icc 0 a) := (G.cont.comp hLc hcA).comp hLr.continuousOn hrun
      have c3 : ContinuousOn (fun r => Complex.I * wc (g (coverDisk u (L.run r)))) (Icc 0 a) := continuousOn_const.mul fun r hr =>
        ContinuousAt.comp_continuousWithinAt (g := wc) (N59_2Fin.continuousAt_wc (hne' r hr)) (c2 r hr)
      have h2 := N49_3Fin.lift_const ha.le c1 c3 (fun r hr => by
        have h3 := G.back _ (hcA _ (hrun r hr))
        rw [cov_exp (hne' r hr)] at h3
        conv_rhs at h3 => rw [cov_exp (hne r hr)]
        exact (mul_left_cancel₀ (cis_nz _) (OnePoint.coe_injective h3)).symm) ht
      have e0 : g (coverDisk u (L.run 0)) = pole := by
        rw [← G.root, hstart, show L.run 0 = pole from h.lift.2.1, ← N57_2Fin.wp_zero, N57_2Fin.cover_wp, mul_zero, Complex.exp_zero, mul_one]
      rw [e0, show L.run 0 = pole from h.lift.2.1, sub_self] at h2
      have h3 := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.1 h2)
      rw [← N57_2Fin.wp_wc (hne' t ht), h3, N57_2Fin.wp_wc (hne t ht)]
    have hlift : X'.map g = L.part 0 a := by
      rw [← hproj, N17_2Chart.map_map (N4_1.isCompact_trace _) ((N4_1.isCompact_trace (L.part 0 a)).image_of_continuousOn hLc) Subset.rfl hLc (mapsTo_image _ _)
        (G.cont.mono (by rintro _ ⟨x, hx, rfl⟩; exact hcA x hx)),
        N17_2Chart.map_congr (f := g ∘ coverDisk u) (g := id) Subset.rfl fun x hx => hback x hx]
      exact N62_7Fin.ofFun_run _
    have hAis : Is (A.projected g) (L.part 0 a) := ⟨hlift ▸ G.ord, by rw [G.closed]; rintro _ ⟨x, hx, rfl⟩; exact G.half x hx, G.disks⟩
    have hEA : E = A.projected g := hEis.uniq hAis
    have htr : (E s).trace = g '' (fr d u '' (T s).trace) := by
      rw [hEA]
      show ((A s).map g).trace = _
      rw [N54_1Fin.trace_map_on (G.cont.mono (walk_closed s))]
      show g '' ((T s).map (fr d u)).trace = _
      rw [N54_1Fin.trace_map_on (S.fr_cont.mono ((hTs s).trans hTd))]
    have hAs : ∀ x ∈ fr d u '' (T s).trace, x ∈ A.closed := by
      rw [hTc]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hTs s hx, rfl⟩
    have hEt : (E s).trace = Z.run '' Icc β 1 := eb_trace s
    have hYr : d.Y.run aY = C.enter := by rw [eY]; exact first_run hf.tiled.1
    have hTt : (T s).trace = (d.Z s).run '' Icc ((d.Z s).firstTime {C.enter}) 1 := by rw [hT, eb_trace, hYr]
    have mb := fmem (d.Z s) C.enter
    refine ⟨σ ((d.Z s).firstTime {C.enter}), ?_, ?_, ?_, ?_⟩
    · have h1 := hσ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ mb mb.1
      have h2 := hσ.mono.monotoneOn mb m1 mb.2
      rw [hσ.zero] at h1; rw [hσ.one] at h2; exact ⟨h1, h2⟩
    · rw [hσ.run _ mb, first_run (contact_on s hf.mem.1), hf.cell_zero]
    · rw [← hEt, htr]
      have h1 := amb_part s hσ mb m1 mb.2
      rw [hσ.one, ← hTt] at h1
      rw [← h1]
      ext y; constructor
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        show _ = diskToHalf u (coverDisk u (g (fr d u x)))
        rw [G.back _ (hAs _ ⟨x, hx, rfl⟩), S.fr_back (hTd (hTs s hx))]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
        show diskToHalf u (coverDisk u (g (fr d u x))) = _
        rw [G.back _ (hAs _ ⟨x, hx, rfl⟩), S.fr_back (hTd (hTs s hx))]
    · rw [← hEt, htr]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      have h1 := hAs x hx
      have h2 := hAs y hy
      have h3 : coverDisk u (g x) = coverDisk u (g y) := by rw [disc_of S.hu (G.half x h1), disc_of S.hu (G.half y h2), e]
      rw [G.back x h1, G.back y h2] at h3; rw [h3]

end IGBlueprint.Lib.N68_1Fin

import IGBlueprint.Lib.N68_1FinTal
import IGBlueprint.Lib.N68_1FinAmb

/-!
# Node 68.1: the stop of the inner bank

`arc_free`: the two shores of the cell are not both on one walk. `inner_stop`: the bank `s` of the place `q` in the cell stops at its visit of the principal
place over `v`; the image of the stopped arm is the bank `s` of `u` up to the time `tv`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (wp)
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell} {a : ℝ} {P : SphereMap} {s : Side}

theorem ban_shape {K : ℝ} {w : Word} {u : ℂ} {g : HField} (hu : u ∈ H) (h : properShape K w u g (geometricBanks K w u g)) (s : Side) :
    N56_9Fin.Ban u (geometricBanks K w u g s) ∧ (geometricBanks K w u g s).Simple ∧ (geometricBanks K w u g s).trace ⊆ closure half ∧
      (geometricBanks K w u g s).trace ⊆ (fullLift K w u g).trace := by
  have hI := is_of h.2.2.2.2
  exact ⟨⟨(hI.ord.1 s).2.1.trans h.2.1, (hI.ord.1 s).2.2.trans h.1.2.1,
    (N59_2Fin.continuous_diskToHalf u hu).comp_continuousOn (h.2.2.2.2.2.1.mono (walk_closed s))⟩, (hI.ord.1 s).1, (walk_closed s).trans hI.sub,
    ((pre_of_ordered hI.ord).back s).1⟩

theorem proj_gen {K : ℝ} {w : Word} {u : ℂ} {g : HField} (hu : u ∈ H) (h : (fullLift K w u g).liftsFrom u (N56_9Fin.radialPath K w u g)) :
    (interiorTarget K w u g).trace = coverIn u '' (fullLift K w u g).trace := by
  have hK : IsCompact (fullLift K w u g).trace := (N9_8.isClosed_trace _).isCompact
  have h1 := N17_2Chart.map_map (h := coverDisk u) (g := diskToHalf u) hK (isClosed_closure (s := disc)).isCompact Subset.rfl h.2.2.2.2.1
    (fun x hx => dcl u (h.2.2.1 hx)) (N59_2Fin.continuous_diskToHalf u hu).continuousOn
  rw [h.2.2.2.2.2] at h1
  rw [show interiorTarget K w u g = _ from h1]
  exact N54_1Fin.trace_map_on ((N59_2Fin.continuous_diskToHalf u hu).comp_continuousOn h.2.2.2.2.1)

theorem ray_front (s : Side) {x : Sph} (hx : x ∈ closure s.physicalRay) (h : x ≠ pole) : ∃ p : ℝ, x = realPt p :=
  front_real (closure_minimal (by
    rintro _ ⟨y, -, rfl⟩
    rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N47_2Fin.mem_chalf.2 (by simp), N59_1Fin.real_not_half y⟩) isClosed_frontier hx) h

theorem ps_ne {q : ℂ} (hq : q ∈ H) {v : ℝ} (hv : v ∈ s.ray) : ps q v ≠ 0 := fun h => by
  rw [← ps_zero hq] at h
  have h1 := (ps_mono hq).injective h
  have h2 : 0 < s.sign * v := hv
  rw [h1, mul_zero] at h2; exact lt_irrefl _ h2

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

namespace Sit

variable (S : Sit d u C D₀)
include S

/-- **A point of the other shore of the cell is not on the walk.** -/
theorem arc_free {x : ℝ} (hx : x ∈ s.ray) : d.toCell D₀ (realPt x) ∉ (d.ambient s).trace := by
  intro h
  have hf := S.frm
  have hC := hf.mem
  have hB := S.frame.band.1.1
  have h1 : d.toCell D₀ (realPt x) ∈ d.toParent '' (d.Z.across C s.opp).openTrace := by
    rw [← S.shore_img, opp_opp]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [S.amb_trace] at h
  obtain ⟨w, hw, e⟩ := h1
  obtain ⟨w', hw', e'⟩ := h
  have m1 := fun r => N4_1.firstTime_mem (d.Z r) {C.leave}
  have m2 := fun r => N4_1.firstTime_mem (d.Z r) {C.enter}
  have hlt := fun r => S.leave_lt r
  have hop : ∀ r, (d.Z.across C r).openTrace = (d.Z r).run '' Ioo ((d.Z r).firstTime {C.leave}) ((d.Z r).firstTime {C.enter}) := fun r =>
    N15_1.openTrace_part' (hB.1 r).1 (m1 r).1 (hlt r) (m2 r).2
  have hwo := hw
  rw [hop] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  have htI : t ∈ I := ⟨(m1 _).1.trans ht.1.le, ht.2.le.trans (m2 _).2⟩
  have hwt : (d.Z s.opp).run t ∈ (d.Z s.opp).trace := ⟨t, htI, rfl⟩
  have h2 : w' = (d.Z s.opp).run t := N64_2Fin.par_inj S.he S.he0 (S.zf_sub _ hw') (S.zf_sub _ hwt) (e'.trans e.symm)
  rw [h2] at hw'
  have hft : (d.Z s.opp).firstTime {(d.Z s.opp).run t} = t := N15_1.firstTime_run (hB.1 _).1 htI
  have hct : (d.Z s.opp).run t ∈ d.Z.contacts := by
    cases s
    · exact ⟨hw', hwt⟩
    · exact ⟨hwt, hw'⟩
  have hord : ∀ x ∈ d.Z.contacts, ∀ y ∈ d.Z.contacts, (d.Z s.opp).precedes x y → (d.Z s).precedes x y := fun x hx' y hy h3 => by
    cases s
    · exact (hB.2.1 x hx' y hy).2 h3
    · exact (hB.2.1 x hx' y hy).1 h3
  have p1 := hord _ hC.2.1 _ hct ⟨contact_on _ hC.2.1, hwt, by rw [hft]; exact ht.1.le⟩
  have p2 := hord _ hct _ hC.1 ⟨hwt, contact_on _ hC.1, by rw [hft]; exact ht.2.le⟩
  have hne : ∀ z ∈ d.Z.contacts, (d.Z s.opp).firstTime {z} ≠ t → (d.Z s).firstTime {z} ≠ (d.Z s).firstTime {(d.Z s.opp).run t} := fun z hz h3 h4 => h3 (by
    have h5 := first_run (contact_on s hz)
    rw [h4, first_run hw'] at h5
    rw [← h5]; exact hft)
  have h3 : (d.Z s.opp).run t ∈ (d.Z.across C s).openTrace := by
    rw [hop]
    exact ⟨_, ⟨lt_of_le_of_ne p1.2.2 (hne _ hC.2.1 ht.1.ne), lt_of_le_of_ne p2.2.2 (hne _ hC.1 ht.2.ne').symm⟩, first_run hw'⟩
  rw [← S.red.1.1.2] at h3 hwo
  obtain ⟨_, ⟨x1, hx1, rfl⟩, e1⟩ := h3
  obtain ⟨_, ⟨x2, hx2, rfl⟩, e2⟩ := hwo
  have hr : ∀ b : ℝ, realPt b ∈ closure half := fun b => N47_2Fin.mem_chalf.2 (by simp)
  have h4 := Complex.ofReal_injective (OnePoint.coe_injective (hf.strip.2 (hr x1) (hr x2) (e1.trans e2.symm)))
  subst h4
  have a1 : 0 < s.sign * x1 := hx1
  have a2 : 0 < s.opp.sign * x1 := hx2
  cases s <;> simp only [Side.opp, Side.sign] at a1 a2 <;> linarith

/-- **The stop of the inner bank.** -/
theorem inner_stop (h : Lf d u C D₀ a P) {v tv : ℝ} {pos : ℝ → ℝ} (T : Tail d u D₀ a s v tv pos) :
    (stoppedArm d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) s).map (d.toCell D₀) =
      ((geometricBanks d.K d.w u d.g s).part 0 tv).map (coverIn u) := by
  have hq := S.cht.hq
  obtain ⟨p1, -, -, -, p5⟩ := S.inner_banks h
  replace p5 := p5 s
  set q := d.relative D₀ u with hqd
  set F := d.toCell D₀ with hF
  obtain ⟨b1, b2, b3, b4⟩ := ban_shape hq p1 s
  set c' := geometricBanks d.K (D₀.b.innerWord d.K) q (d.gapField D₀) s with hc'
  have hB := S.ban (s := s)
  have hsm := (S.banks_is.ord.1 s).1
  have hbh := S.bank_half (s := s)
  have hbt := ((occ_tb' S.gd.shape.2.2.2.2 S.gd.shape.2.1 h.sep).2 s).2
  set c := geometricBanks d.K d.w u d.g s with hcd
  set β := bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s with hβd
  have hβI : β ∈ I := hbt.2
  have hβ0 : 0 < β := T.mem.1.trans_le T.le
  have hPc : ContinuousOn P c'.trace := h.up.cont.mono b3
  obtain ⟨σ, hσ⟩ := exists_seen (c := c') (Φ := P) hPc (h.up.inj.mono b3)
  rw [p5] at hσ
  have hcr : ∀ x ∈ I, (c.part 0 β).run x = c.run (β * x) := fun x hx => N17_1Fin.part_run _ hβI hx
  have hb0 : ∀ r ∈ Icc 0 β, r / β ∈ I ∧ β * (r / β) = r := fun r hr => ⟨⟨div_nonneg hr.1 hβ0.le, (div_le_one hβ0).2 hr.2⟩, mul_div_cancel₀ _ hβ0.ne'⟩
  have hin : ∀ r ∈ Icc 0 β, ∃ t ∈ I, σ t = r / β ∧ P (c'.run t) = c.run r := fun r hr => by
    obtain ⟨t, ht, e⟩ := hσ.surj (hb0 r hr).1
    exact ⟨t, ht, e, by rw [← hσ.run t ht, e, hcr _ (hb0 r hr).1, (hb0 r hr).2]⟩
  have hc'h : ∀ t ∈ I, c'.run t ∈ closure half := fun t ht => b3 ⟨t, ht, rfl⟩
  have hsub : Icc tv β ⊆ Icc 0 β := Icc_subset_Icc T.mem.1.le le_rfl
  obtain ⟨t', ht', eσ, eP⟩ := hin tv (hsub ⟨le_rfl, T.le⟩)
  -- the places in the cover of the cell
  set k : ℝ → Sph := fun r => Qi P (c.run r) with hk
  have hkr : ∀ r ∈ Icc 0 β, c.run r ∈ P '' closure half := fun r hr => by
    obtain ⟨t, ht, -, e⟩ := hin r hr; exact ⟨_, hc'h t ht, e⟩
  have hkm : ∀ r ∈ Icc 0 β, k r ∈ closure half ∧ P (k r) = c.run r := fun r hr => ⟨h.up.qmem (hkr r hr), h.up.pq (hkr r hr)⟩
  have hkc : ContinuousOn k (Icc tv β) := h.up.qcont.comp (N59_2Fin.continuous_run c).continuousOn fun r hr => hkr r (hsub hr)
  have hkF : ∀ r ∈ Icc 0 β, F (coverIn q (k r)) = coverIn u (c.run r) := fun r hr => by rw [← (hkm r hr).2]; exact (h.up.cover _ (hkm r hr).1).symm
  have hrh : closure s.opp.physicalRay ⊆ closure half := closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact N47_2Fin.mem_chalf.2 (by simp)) isClosed_closure
  have hkne : ∀ r ∈ Icc tv β, coverIn q (k r) ≠ pole := fun r hr e => (T.shr r hr).2 (by rw [← hkF r (hsub hr), e])
  have hkR : ∀ r ∈ Icc tv β, coverIn q (k r) = realPt (value (coverIn q (k r))).re := fun r hr => by
    obtain ⟨x, hx, e⟩ := (T.shr r hr).1
    have h1 : coverIn q (k r) = x := S.cell_inj (cin_mem hq (hkm r (hsub hr)).1) (hrh hx) ((hkF r (hsub hr)).trans e.symm)
    obtain ⟨p, hp⟩ := ray_front s.opp hx (h1 ▸ hkne r hr)
    rw [h1, hp]; rfl
  have hk0 : ∀ r ∈ Icc tv β, k r ≠ pt 0 := fun r hr e => by
    have h1 := (hkm r (hsub hr)).2
    rw [e, h.up.zero, ← show c.run 0 = pt 0 from hB.start] at h1
    have h2 := hsm ⟨le_rfl, zero_le_one⟩ ⟨T.mem.1.le.trans hr.1, hr.2.trans hβI.2⟩ h1
    exact absurd (T.mem.1.trans_le hr.1) (by rw [← h2]; exact lt_irrefl _)
  have hkcc : ContinuousOn (fun r => coverIn q (k r)) (Icc tv β) := fun r hr =>
    ContinuousAt.comp_continuousWithinAt (g := coverIn q) ((N59_2Fin.continuous_diskToHalf q hq).continuousAt.comp (N57_2Fin.cov_cont q (hk0 r hr))) (hkc r hr)
  have hyc : ContinuousOn (fun r => (value (coverIn q (k r))).re) (Icc tv β) := Complex.continuous_re.comp_continuousOn fun r hr =>
    ContinuousAt.comp_continuousWithinAt (g := value) (N59_2Fin.continuousAt_value' (hkne r hr)) (hkcc r hr)
  have hkβ : k β = pole := by
    show Qi P (c.run β) = _
    rw [hbt.1, ← h.up.start]; exact h.up.qp N17_2Chart.pole_mem
  have hpr := lift_eqv (l := fun r => wp (ps q (value (coverIn q (k r))).re)) hq hkc
    ((N57_2Fin.wp_cont.comp (Complex.continuous_ofReal.comp (ps_cont hq))).comp_continuousOn hyc)
    (by show k β = wp (ps q (value (coverIn q (k β))).re)
        rw [hkβ, N56_9Fin.coverIn_pole hq, show (value (pt 0)).re = 0 from rfl, ps_zero hq]; exact N57_2Fin.wp_zero.symm)
    (fun r hr => ⟨(hkm r (hsub hr)).1, hk0 r hr⟩) (fun r _ => ⟨N57_2Fin.wp_closure (by simp), N57_2Fin.wp_ne _⟩)
    (fun r hr => by rw [ps_cover hq]; exact hkR r hr) tv ⟨le_rfl, T.le⟩
  have hkt : k tv = c'.run t' := by show Qi P (c.run tv) = _; rw [← eP]; exact h.up.qp (hc'h t' ht')
  have hcv : coverIn q (k tv) = realPt v := S.cell_inj (cin_mem hq (hkm tv (hsub ⟨le_rfl, T.le⟩)).1) (hrh (subset_closure ⟨v, T.ray, rfl⟩))
    ((hkF tv (hsub ⟨le_rfl, T.le⟩)).trans T.at')
  have ev : c'.run t' = wp (ps q v) := by
    rw [← hkt, hpr]
    show wp (ps q (value (coverIn q (k tv))).re) = _
    rw [hcv]; rfl
  have hv0 := ps_ne hq T.ray
  have ht'o : t' ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht'.1 fun e => ?_, lt_of_le_of_ne ht'.2 fun e => ?_⟩
    · rw [← e, show c'.run 0 = pt 0 from b1.start] at ev; exact N57_2Fin.wp_ne _ ev.symm
    · rw [e, show c'.run 1 = pole from b1.finish, ← N57_2Fin.wp_zero] at ev
      exact hv0 (Complex.ofReal_injective (N57_2Fin.wp_inj ev).symm)
  have hst := (N67_1Fin.stop_of_first (s := s) hq b1 b2 ht'o ((stop_iff hq (hc'h t' ht')).2 ⟨v, T.ray, T.brk, ev⟩) fun t ht h1 => ?_).2
  · rw [hst]
    have htr : (c'.part 0 t').trace ⊆ c'.trace := by
      rw [N15_1.trace_part _ le_rfl ht'.1 ht'.2]; exact image_mono (Icc_subset_Icc le_rfl ht'.2)
    have hPp : (c'.part 0 t').map P = c.part 0 tv := by
      rw [← hσ.part ⟨le_rfl, zero_le_one⟩ ht' ht'.1, hσ.zero, eσ, N1_1.part_part _ hβI (hb0 tv (hsub ⟨le_rfl, T.le⟩)).1, (hb0 tv (hsub ⟨le_rfl, T.le⟩)).2]
    have hct : (c.part 0 tv).trace ⊆ c.trace := by
      rw [N15_1.trace_part _ le_rfl T.mem.1.le T.mem.2.le]; exact image_mono (Icc_subset_Icc le_rfl T.mem.2.le)
    rw [N60_4Fin.map_comp (b1.cont.mono htr) (S.cell_cont.mono (by rintro _ ⟨x, hx, rfl⟩; exact cin_mem hq (b3 (htr hx)))), ← hPp,
      N60_4Fin.map_comp (hPc.mono htr) (hB.cont.mono (by rw [← N54_1Fin.trace_map_on (hPc.mono htr), hPp]; exact hct))]
    exact N60_4Fin.map_congr fun x hx => (h.up.cover x (b3 (htr hx))).symm
  · have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨y', hy', -, e'⟩ := (stop_iff hq (hc'h t htI)).1 h1
    have h2 : |y'| ≤ |v| := T.far y' hy' (by
      rw [proj_gen hq p1.1]; exact ⟨_, b4 ⟨t, htI, rfl⟩, by rw [e']; exact ps_cover hq y'⟩)
    rcases h2.lt_or_eq with h3 | h3
    · exact (bank_order hq b2 b3 b1.start b1.finish ht' htI T.ray hy' ev e' h3).le
    · have h4 : y' = v := by rw [← (ray_abs hy').2, ← (ray_abs T.ray).2, h3]
      exact (b2 ht' htI (by rw [ev, e', h4])).le

end Sit

end IGBlueprint.Lib.N68_1Fin

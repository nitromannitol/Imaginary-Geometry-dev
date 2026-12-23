import IGBlueprint.Lib.N68_1FinCut
import IGBlueprint.Lib.N56_9FinArmTop

/-!
# Node 68.1: the banks of the target in the cell

`occ_tb`: banks which are cut at a point of the path are banks, with all clauses of `occupiedAt`.
`inner_shape`: the banks of `u`, cut at the entrance and pulled back through the lifted chart, are the banks of the place of `u` in the cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (pre_of_ordered walk_closed disk_closed front_rim rim_trace contact_on first_run trace_closed)
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N62_7Fin (exists_clocked map_ofFun ofFun_run)
open IGBlueprint.Lib.N57_2Fin (Is Tb Trunc trunc_tb trunc_sub ends_of bank_through band_closed comp_of cov_open cov_disc cov_zero disk_open disk_conn disk_rim of_rim rim_of near_int near_con near_tb fmem)

local notation "I" => unitInterval

variable {v u q : ℂ} {L X Y A B R S : Curve} {Z : BankPair} {a : ℝ} {F P : SphereMap} {U : Region} {X0 : Sph}

theorem is_of (h : Z.occupiedAt v X) : Is Z X := ⟨h.1.1, h.1.2.2.1, h.1.2.2.2⟩

theorem occ_tb (h : Z.occupiedAt v X) (hf : X.finish = pt 0) (hc : Cut X.run a) : (Tb Z X a).occupiedAt v (X.part a 1) := by
  have hI := is_of h
  have hP := pre_of_ordered hI.ord
  obtain ⟨h1, h2, h3⟩ := hI.tb hc
  have ht := trunc_tb (ends_of hI.ord) hc (bank_through hP hc)
  have hsub := trunc_sub hP ht
  have hd : ∀ C ∈ (Tb Z X a).disks, C ∈ Z.disks := fun C hC => (h2 ▸ hC : C ∈ N57_2Fin.late Z.disks X a).1
  have hcont := h.2.1.mono h3
  have hT := pre_of_ordered h1.ord
  have hst : ∀ s, (Z s).start = pt 0 := fun s => (hP.walk s).2.1.trans hf
  have hst' : ∀ s, (Tb Z X a s).start = pt 0 := fun s => (hT.walk s).2.1.trans ((N31_6.finish_part _ _ _).trans hf)
  obtain ⟨O, hO, h0, hn1, hn2⟩ := near_tb hI hf hc
  refine ⟨⟨h1.ord, h1.fill, h1.sub, h1.disk⟩, hcont, h.2.2.1.mono ?_, fun C hC => ?_, fun z hz _ _ => ?_, fun s => ?_, ?_⟩
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨C, hd C hC, hxC⟩
  · have hU := disk_open hC
    refine comp_of ((disk_conn hC).image _ (hcont.mono fun x hx => Or.inl (mem_iUnion₂.2 ⟨C, hC, hx⟩))) (cov_open v hU (h1.disk C hC)) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨cov_disc v (h1.disk C hC hx), ?_⟩
      rintro ⟨r, hr, e⟩
      obtain ⟨s, hs⟩ := of_rim hr
      obtain ⟨z, hz, hz2⟩ := h.2.2.2.1 C (hd C hC)
      have h4 : coverDisk v x ∈ connectedComponentIn (disc \ coverDisk v '' Z.rim) z := by rw [← hz2]; exact ⟨x, hx, rfl⟩
      exact (connectedComponentIn_subset _ _ h4).2 ⟨r, rim_of (hsub s hs), e⟩
    · have h4 : closure (coverDisk v '' C.U) ⊆ coverDisk v '' closure C.U :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono (disk_closed hC))).isClosed
      refine h4.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxU : x ∈ C.U
      · exact Or.inl ⟨x, hxU, rfl⟩
      · exact Or.inr ⟨x, front_rim hC (by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩), rfl⟩
  · obtain ⟨w, hw⟩ := encard_eq_one.1 (hT.once z hz)
    have h4 : (X.part a 1).firstTime {z} ∈ (X.part a 1).times z := ⟨fmem _ _, first_run (rim_trace hT (Or.inl hz.1))⟩
    rw [hw] at h4 ⊢; rw [mem_singleton_iff.1 h4]
  · obtain ⟨O', hO', h4, h5⟩ := (near_int (hP.walk s).1).1 (h.2.2.2.2.2.1 s)
    rw [near_int (hT.walk s).1, hst']
    rw [hst] at h4 h5
    exact ⟨O', hO', h4, fun w hw hwO hw0 => h5 w (hsub s hw) hwO hw0⟩
  · have h4 := (near_con (hP.walk .left).1 (S := Z.contacts) inter_subset_left).1 h.2.2.2.2.2.2
    rw [hst] at h4
    rw [near_con (hT.walk .left).1 (S := (Tb Z X a).contacts) inter_subset_left, hst']
    intro O' hO' hO0
    obtain ⟨w, hw, hwO, hw0⟩ := h4 (O ∩ O') (hO.inter hO') ⟨h0, hO0⟩
    exact ⟨w, ⟨hn2 _ w hw.1 hwO.1, hn2 _ w hw.2 hwO.1⟩, hwO.2, hw0⟩

/-- The banks after the time `a`, which may be `0`. -/
def Tb' (Z : BankPair) (X : Curve) (a : ℝ) : BankPair := if a = 0 then Z else Tb Z X a

/-- The time of the bank at which it is at the point of the path at time `a`. -/
def bt (Z : BankPair) (X : Curve) (a : ℝ) (s : Side) : ℝ := (Z s).firstTime {X.run a}

theorem occ_tb' (h : Z.occupiedAt v X) (hf : X.finish = pt 0) (hc : a = 0 ∨ Cut X.run a) : (Tb' Z X a).occupiedAt v (X.part a 1) ∧
    ∀ s, Tb' Z X a s = (Z s).part 0 (bt Z X a s) ∧ (Z s).run (bt Z X a s) = X.run a ∧ bt Z X a s ∈ I := by
  have hP := pre_of_ordered h.1.1
  rcases hc with rfl | hc
  · unfold Tb'
    rw [ite_eq_left rfl, N1_1.part_zero_one]
    refine ⟨h, fun s => ?_⟩
    have e : bt Z X 0 s = 1 := by
      have h1 : (Z s).run 1 = X.run 0 := (hP.walk s).2.2
      unfold bt; rw [← h1, N15_1.firstTime_run (hP.walk s).1 ⟨zero_le_one, le_rfl⟩]
    rw [e, N1_1.part_zero_one]
    exact ⟨rfl, (hP.walk s).2.2, ⟨zero_le_one, le_rfl⟩⟩
  · unfold Tb'
    rw [ite_eq_right hc.1.1.ne']
    exact ⟨occ_tb h hf hc, fun s => ⟨rfl, first_run (bank_through hP hc s), fmem _ _⟩⟩

/-- The lift of the chart of the cell, and the path of the target in the cell. -/
structure Lft (F : SphereMap) (U : Region) (q u : ℂ) (L A R S : Curve) (a : ℝ) (P : SphereMap) : Prop where
  cht : Cht F U q u
  lift : L.liftsFrom u R
  fin : L.finish = pt 0
  tim : L.times (pt 0) = {1}
  cut : At u L A (S.map (F ∘ diskToHalf q)) a
  sep : a = 0 ∨ Cut L.run a
  up : CellLift F q u (L.run a) P
  st : S.start = cpt (2 * q.arg)
  sub : S.trace ⊆ closure disc

theorem dth_maps (hq : q ∈ H) : MapsTo (diskToHalf q) (closure disc) (closure half) := fun x hx => by
  induction x using OnePoint.rec with
  | infty => exact absurd hx N47_2Fin.pole_cdisc
  | coe z => exact dth_cl hq (N47_2Fin.mem_cdisc.1 hx)

theorem map_cancel {K : Set Sph} {Φ : SphereMap} (hK : IsCompact K) (hc : ContinuousOn Φ K) (hi : InjOn Φ K) (hX : X.trace ⊆ K) (hY : Y.trace ⊆ K)
    (e : X.map Φ = Y.map Φ) : X = Y := by
  have key : ∀ {c : Curve}, c.trace ⊆ K → (c.map Φ).map (InverseOn Φ K) = c := fun {c} hcK => by
    rw [N17_2Chart.map_map hK (hK.image_of_continuousOn hc) hcK hc (mapsTo_image _ _) (N14_1.continuousOn_inverseOn hK hc hi),
      N17_2Chart.map_congr (f := InverseOn Φ K ∘ Φ) (g := id) hcK fun x hx => N6_4Fin.inverseOn_eq hi hx]
    exact ofFun_run _
  rw [← key hX, e, key hY]

namespace Lft

variable (h : Lft F U q u L A R S a P)
include h

theorem dcont : ContinuousOn (F ∘ diskToHalf q) (closure disc) :=
  h.cht.strip.1.1.2.comp (N59_2Fin.continuous_diskToHalf q h.cht.hq).continuousOn (dth_maps h.cht.hq)

theorem range : (L.part a 1).trace ⊆ P '' closure half := by
  rw [N15_1.trace_part _ h.cut.mem.1 h.cut.mem.2.le le_rfl]
  rintro _ ⟨t, ht, rfl⟩
  refine h.up.surj _ (h.lift.2.2.1 ⟨t, ⟨h.cut.mem.1.trans ht.1, ht.2⟩, rfl⟩) ?_
  have h1 := h.cut.suf t ht
  rw [N54_1Fin.trace_map_on (h.dcont.mono h.sub)] at h1
  obtain ⟨x, hx, e⟩ := h1
  rw [← e]
  exact ⟨_, dth_maps h.cht.hq (h.sub hx), rfl⟩

theorem dinj : InjOn (F ∘ diskToHalf q) (closure disc) := h.cht.strip.2.comp (fun x hx y hy e => by
  have key : ∀ w ∈ closure disc, roundIn q (diskToHalf q w) = w := fun w hw => by
    induction w using OnePoint.rec with
    | infty => exact absurd hw N47_2Fin.pole_cdisc
    | coe z => exact N47_2Fin.roundIn_dth h.cht.hq hw
  rw [← key x hx, e, key y hy]) (dth_maps h.cht.hq)

/-- **The banks of the target in the cell.** -/
theorem inner (hB : Z.occupiedAt u L) : let Y := (L.part a 1).map (Qi P); let B := (Tb' Z L a).projected (Qi P)
    Y.liftsFrom q S ∧ Y.finish = pt 0 ∧ Y.times (pt 0) = {1} ∧ (∀ W : Curve, W.liftsFrom q S → Y = W) ∧ B.occupiedAt q Y ∧
      B.closed ⊆ closure half ∧ ∀ s, (B s).map P = (Z s).part 0 (bt Z L a s) := by
  intro Y B
  have hr := h.range
  have hY : (L.part a 1).finish = pt 0 := (N31_6.finish_part _ _ _).trans h.fin
  obtain ⟨o1, o2⟩ := occ_tb' hB h.fin h.sep
  obtain ⟨p1, p2, p3⟩ := pull h.cht h.up o1 hr hY
  have hLr := N59_2Fin.continuous_run L
  have ha := h.cut.mem
  have hqc := h.up.qcont
  have hseg : ∀ s ∈ I, a + (1 - a) * s ∈ I := fun s hs => ⟨by nlinarith [ha.1, ha.2, hs.1], by nlinarith [ha.1, ha.2, hs.1, hs.2]⟩
  have hmem : ∀ s ∈ I, L.run (a + (1 - a) * s) ∈ P '' closure half := fun s hs => hr (by
    rw [N15_1.trace_part _ ha.1 ha.2.le le_rfl]; exact ⟨_, ⟨by nlinarith [ha.2, hs.1], (hseg s hs).2⟩, rfl⟩)
  have hG : ContinuousOn (fun s => Qi P (L.run (a + (1 - a) * s))) (Icc 0 1) := hqc.comp (hLr.comp (by fun_prop)).continuousOn hmem
  have eY : Y = Curve.ofFun fun s => Qi P (L.run (a + (1 - a) * s)) := map_ofFun (hLr.comp (by fun_prop)).continuousOn hG
  obtain ⟨φ, hφ⟩ := exists_clocked hG
  have hz : ∀ s ∈ I, Qi P (L.run (a + (1 - a) * s)) = pt 0 → s = 1 := fun s hs e => by
    have h1 : L.run (a + (1 - a) * s) = pt 0 := by rw [← h.up.pq (hmem s hs), e, h.up.zero]
    have h2 : a + (1 - a) * s ∈ L.times (pt 0) := ⟨hseg s hs, h1⟩
    rw [h.tim, mem_singleton_iff] at h2
    have : (1 - a) * (1 - s) = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3 <;> linarith [ha.2]
  have hfin : Y.finish = pt 0 := by
    rw [eY, hφ.finish]
    show Qi P (L.run (a + (1 - a) * 1)) = _
    rw [mul_one, add_sub_cancel, show L.run 1 = pt 0 from h.fin, h.up.qzero]
  have hst : Y.start = pole := by
    rw [eY, hφ.start]
    show Qi P (L.run (a + (1 - a) * 0)) = _
    rw [mul_zero, add_zero, ← h.up.start, h.up.qp N17_2Chart.pole_mem]
  have hYB : Y.trace ⊆ B.closed := trace_closed (pre_of_ordered p1.1.1)
  have hsub : Y.trace ⊆ closure half := hYB.trans p1.1.2.2.1
  have hcc : ContinuousOn (coverDisk q) Y.trace := p1.2.1.mono hYB
  have hYP : Y.map P = L.part a 1 := by
    show ((L.part a 1).map (Qi P)).map P = _
    rw [N17_2Chart.map_map (cpt_half.image_of_continuousOn h.up.cont) cpt_half hr hqc (fun x hx => h.up.qmem hx) h.up.cont,
      N17_2Chart.map_congr (f := P ∘ Qi P) (g := id) hr fun x hx => h.up.pq hx]
    exact ofFun_run _
  have hmap : Y.map (coverDisk q) = S := by
    have hYc : IsCompact Y.trace := (N9_8.isClosed_trace _).isCompact
    refine map_cancel (Φ := F ∘ diskToHalf q) isClosed_closure.isCompact h.dcont h.dinj ?_ h.sub ?_
    · rw [N54_1Fin.trace_map_on hcc]; rintro _ ⟨x, hx, rfl⟩; exact dcl q (hsub hx)
    · have h1 : ContinuousOn (F ∘ diskToHalf q ∘ coverDisk q) Y.trace := h.dcont.comp hcc fun x hx => dcl q (hsub hx)
      have e1 : (Y.map (coverDisk q)).map (F ∘ diskToHalf q) = Y.map (F ∘ diskToHalf q ∘ coverDisk q) :=
        N17_2Chart.map_map hYc isClosed_closure.isCompact Subset.rfl hcc (fun x hx => dcl q (hsub hx)) h.dcont
      rw [e1, ← h.cut.tail, ← hYP]
      have hu : ContinuousOn (coverIn u) (P '' Y.trace) := by
        rw [← N54_1Fin.trace_map_on (h.up.cont.mono hsub), hYP]
        refine (N59_2Fin.continuous_diskToHalf u h.cht.hu).comp_continuousOn (h.lift.2.2.2.2.1.mono ?_)
        rw [N15_1.trace_part _ ha.1 ha.2.le le_rfl]; exact image_mono (Icc_subset_Icc ha.1 le_rfl)
      rw [N17_2Chart.map_map hYc (hYc.image_of_continuousOn (h.up.cont.mono hsub)) Subset.rfl (h.up.cont.mono hsub) (mapsTo_image _ _) hu]
      exact N17_2Chart.map_congr Subset.rfl fun x hx => (h.up.cover x (hsub hx)).symm
  have hl : Y.liftsFrom q S := by
    refine ⟨h.st, hst, hsub, fun h0 => ?_, hcc, hmap⟩
    rw [eY] at h0
    obtain ⟨s, hs, e⟩ := hφ.openTrace h0
    exact hs.2.ne (hz s ⟨hs.1.le, hs.2.le⟩ e)
  refine ⟨hl, hfin, ?_, fun W hW => (lift_same hl hfin hW).symm, p1, p1.1.2.2.1, fun s => (p3 s).trans (o2 s).1⟩
  ext t
  constructor
  · rintro ⟨ht, e⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj ht
    rw [eY, hφ.run s hs] at e
    rw [hz s hs e]; exact hφ.toClk.one
  · intro ht
    rw [mem_singleton_iff.1 ht]
    exact ⟨⟨zero_le_one, le_rfl⟩, hfin⟩

end Lft

end IGBlueprint.Lib.N68_1Fin

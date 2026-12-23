import IGBlueprint.Lib.N68_1FinClf
import IGBlueprint.Lib.N68_1FinInt
import IGBlueprint.Lib.N57_2FinOcc

/-!
# Node 68.1: banks pulled back through the lifted chart of a cell

`P` is the lift of the chart `F` of a cell. Let `B` be banks of a path `Y` in the cover of `u`, and let `Y` stay over the closed cell.
`pull`: the inverse image of `B` is a pair of banks in the cover of `q`, with all clauses of `occupiedAt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (pre_of_ordered pre_map closed_map disks_eq ordered_of Emb walk_closed disk_closed front_rim rim_trace Pre contact_on first_run)
open IGBlueprint.Lib.N57_2Fin (Is south_out lower_conn band_closed comp_adh comp_of cov_open cov_disc cov_cont cov_zero cov_ne wc_im half_wc half_ne disk_open disk_conn disk_rim of_rim rim_of near_int near_con pull_near fmem wp wp_wc wp_zero cover_wp wp_closure)
open IGBlueprint.Lib.N59_2Fin (wc value_pt pt_value)
open IGBlueprint.Lib.N14_1 (inverseOn_spec continuousOn_inverseOn)
open IGBlueprint.Lib.N6_4Fin (inverseOn_eq)

variable {F P : SphereMap} {U : Region} {q u : ℂ} {X0 : Sph} {B : BankPair} {Y : Curve}

/-- The inverse of the lifted chart. -/
def Qi (P : SphereMap) : SphereMap := InverseOn P (closure half)

theorem cpt_half : IsCompact (closure half) := isClosed_closure.isCompact

namespace CellLift

variable (hP : CellLift F q u X0 P)
include hP

theorem qp {x : Sph} (hx : x ∈ closure half) : Qi P (P x) = x := inverseOn_eq hP.inj hx
theorem qmem {x : Sph} (hx : x ∈ P '' closure half) : Qi P x ∈ closure half := (inverseOn_spec hx).1
theorem pq {x : Sph} (hx : x ∈ P '' closure half) : P (Qi P x) = x := (inverseOn_spec hx).2
theorem qcont : ContinuousOn (Qi P) (P '' closure half) := continuousOn_inverseOn cpt_half hP.cont hP.inj
theorem qinj : InjOn (Qi P) (P '' closure half) := fun x hx y hy e => by rw [← hP.pq hx, e, hP.pq hy]
theorem qzero : Qi P (pt 0) = pt 0 := by
  have h0 : pt 0 ∈ closure half := N47_2Fin.mem_chalf.2 (by simp)
  conv_lhs => rw [← hP.zero]
  exact hP.qp h0
theorem range_closed : IsClosed (P '' closure half) := (cpt_half.image_of_continuousOn hP.cont).isClosed
theorem image_open : IsOpen (P '' half) := N47_2Fin.open_image N1_1.isOpen_half N17_2Comp.pole_not_mem_half (hP.inj.mono subset_closure) hP.conf

theorem qhalf {x : Sph} (hx : x ∈ P '' half) : Qi P x ∈ half := by
  obtain ⟨y, hy, rfl⟩ := hx; rw [hP.qp (subset_closure hy)]; exact hy

/-- **The inverse of the lifted chart is conformal.** -/
theorem qconf {z : ℂ} (hz : pt z ∈ P '' half) : Qi P (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord (Qi P)) z := by
  have hn : ∀ {x : Sph}, x ∈ half → x ≠ pole := fun hx e => N17_2Comp.pole_not_mem_half (e ▸ hx)
  refine ⟨hn (hP.qhalf hz), ?_⟩
  have hN : pt ⁻¹' (P '' half) ∈ 𝓝 z := (hP.image_open.preimage OnePoint.continuous_coe).mem_nhds hz
  have hg : ∀ y : ℂ, pt y ∈ P '' half → pt (localCoord (Qi P) y) = Qi P (pt y) := fun y hy => pt_value (hn (hP.qhalf hy))
  have hgH : ∀ y : ℂ, pt y ∈ P '' half → localCoord (Qi P) y ∈ H := fun y hy => N57_2Fin.pt_half.1 (hg y hy ▸ hP.qhalf hy)
  have hsub : P '' half ⊆ P '' closure half := image_mono subset_closure
  have h1 : ContinuousAt (localCoord (Qi P)) z := by
    have h2 : ContinuousAt (Qi P) (pt z) := (hP.qcont.mono hsub).continuousAt (hP.image_open.mem_nhds hz)
    exact ContinuousAt.comp (g := value) (N59_2Fin.continuousAt_value' (hn (hP.qhalf hz))) (h2.comp OnePoint.continuous_coe.continuousAt)
  have hHo : IsOpen (H : Set ℂ) := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (localCoord P) H := fun w hw => (hP.conf w (N57_2Fin.pt_half.2 hw)).2.differentiableWithinAt
  have hi : InjOn (localCoord P) H := fun a ha b hb e => by
    have h3 : ∀ {w : ℂ}, w ∈ H → pt (localCoord P w) = P (pt w) := fun {w} hw => pt_value (hP.conf w (N57_2Fin.pt_half.2 hw)).1
    have h4 : P (pt a) = P (pt b) := by rw [← h3 ha, ← h3 hb, e]
    exact OnePoint.coe_injective (hP.inj (subset_closure (N57_2Fin.pt_half.2 ha)) (subset_closure (N57_2Fin.pt_half.2 hb)) h4)
  have h5 := hgH z hz
  refine (HasDerivAt.of_local_left_inverse h1 (hd.differentiableAt (hHo.mem_nhds h5)).hasDerivAt
    (QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hd hi h5) ?_).differentiableAt
  filter_upwards [hN] with y hy
  show value (P (pt (localCoord (Qi P) y))) = y
  rw [hg y hy, hP.pq (hsub hy), value_pt]

end CellLift

/-- A point over the open half-plane is in the open half-plane. -/
theorem half_of_cover (hq : q ∈ H) {x : Sph} (hx : x ∈ closure half) (hx0 : x ≠ pt 0) (h : coverIn q x ∈ half) : x ∈ half := by
  by_contra hn
  · have h1 := N57_2Fin.real_of hx hn hx0
    have h2 : ‖EE q (wc x)‖ = 1 := by rw [EE_norm, h1]; simp
    rw [← wp_wc hx0, cover_EE] at h
    have h3 := N47_2Fin.dth_mem hq (z := EE q (wc x)) h2.le
    have h4 : roundIn q (diskToHalf q (pt (EE q (wc x)))) = pt (EE q (wc x)) := N47_2Fin.roundIn_dth hq (N47_2Fin.mem_cdisc.2 h2.le)
    have hp : diskToHalf q (pt (EE q (wc x))) ≠ pole := fun e => N17_2Comp.pole_not_mem_half (e ▸ h)
    have h5 := N57_2Fin.pt_half.1 ((pt_value hp).symm ▸ h)
    rw [← pt_value hp, N47_2Fin.roundIn_pt hq h5.le] at h4
    have h6 := N47_2Fin.norm_hd_lt hq h5
    rw [show N33_1Fin.hd q _ = EE q (wc x) from OnePoint.coe_injective h4, h2] at h6
    exact lt_irrefl _ h6

theorem dcl (q : ℂ) {x : Sph} (hx : x ∈ closure half) : coverDisk q x ∈ closure disc := by
  by_cases h0 : x = pt 0
  · rw [h0, cov_zero]; exact N47_2Fin.mem_cdisc.2 (by simp)
  · rw [← wp_wc h0, cover_wp]; exact N47_2Fin.mem_cdisc.2 (EE_le (q := q) (wc_im h0 hx))

theorem disc_of (hq : q ∈ H) {x : Sph} (hx : x ∈ closure half) : coverDisk q x = roundIn q (coverIn q x) := (N47_2Fin.roundIn_dth hq (dcl q hx)).symm

theorem cin_mem (hq : q ∈ H) {x : Sph} (hx : x ∈ closure half) : coverIn q x ∈ closure half := by
  by_cases h0 : x = pt 0
  · rw [h0, N56_9Fin.coverIn_zero]; exact subset_closure (N57_2Fin.pt_half.2 hq)
  · rw [← wp_wc h0, cover_EE]; exact N47_2Fin.dth_mem hq (EE_le (wc_im h0 hx))

theorem cin_half (hq : q ∈ H) {x : Sph} (hx : x ∈ half) : coverIn q x ∈ half := by
  rw [← wp_wc (half_ne hx), cover_EE]
  obtain ⟨h1, h2⟩ := dth_half hq (EE_lt (q := q) (half_wc hx))
  rw [h1]; exact N57_2Fin.pt_half.2 h2

section Pull

variable (h : Cht F U q u) (hP : CellLift F q u X0 P) (hB : B.occupiedAt u Y) (hY : Y.trace ⊆ P '' closure half) (hf : Y.finish = pt 0)
include h hP hB hY

/-- **The disks of the band lie over the open cell.** -/
theorem disk_in {C : Chamber} (hC : C ∈ B.disks) : C.U ⊆ P '' half := by
  obtain ⟨⟨hord, hfil, hsub, hdsk⟩, hcont, -⟩ := hB
  have hch := N38_1Fin.frontier_strip h.strip
  have hCh := hdsk C hC
  have hCc := disk_closed hC
  have hcc : ContinuousOn (coverIn u) B.closed := (N59_2Fin.continuous_diskToHalf u h.hu).comp_continuousOn hcont
  set E := coverIn u '' C.U with hE
  have hEh : E ⊆ half := by rintro _ ⟨x, hx, rfl⟩; exact cin_half h.hu (hCh hx)
  have hEo : IsOpen E := by
    have e : E = half ∩ roundIn u ⁻¹' (coverDisk u '' C.U) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hEh ⟨x, hx, rfl⟩, x, hx, disc_of h.hu (subset_closure (hCh hx))⟩
      · rintro ⟨hz, x, hx, e⟩
        refine ⟨x, hx, ?_⟩
        show diskToHalf u (coverDisk u x) = z
        rw [e]; exact (N47_2Fin.dth_roundIn h.hu (subset_closure hz)).2
    rw [e]
    exact ((N47_2Fin.continuousOn_roundIn h.hu).mono subset_closure).isOpen_inter_preimage N1_1.isOpen_half (cov_open u (disk_open hC) hCh)
  have hfr : frontier E ⊆ closure U := by
    intro z hz
    have h1 : closure E ⊆ coverIn u '' closure C.U :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hcc.mono hCc)).isClosed
    obtain ⟨x, hx, rfl⟩ := h1 (frontier_subset_closure hz)
    have hxU : x ∉ C.U := fun hxU => by rw [hEo.frontier_eq] at hz; exact hz.2 ⟨x, hxU, rfl⟩
    have h2 : x ∈ B.rim := front_rim hC (by rw [(disk_open hC).frontier_eq]; exact ⟨hx, hxU⟩)
    obtain ⟨y, hy, rfl⟩ := hY (rim_trace (pre_of_ordered hord) h2)
    rw [hP.cover y hy, hch.2.1]
    exact ⟨_, cin_mem h.hq hy, rfl⟩
  have hsU : north (-1) ∉ closure U := fun h1 => south_out (closure_mono h.sub h1)
  have hEU : E ⊆ closure U := by
    intro z hz
    by_contra hn
    have h1 := N14_1.subset_of_frontier (N64_5Fin.strip_compl h.strip hsU) hEo (fun v hv hv' => hv (hfr hv')) ⟨z, hn, hz⟩
    exact south_out (subset_closure (hEh (h1 hsU)))
  have hEU' : E ⊆ U := (interior_maximal hEU hEo).trans (strip_int h.strip hsU)
  intro x hx
  have h1 := hEU' ⟨x, hx, rfl⟩
  rw [hch.2.2] at h1
  obtain ⟨z, hz, e⟩ := h1
  obtain ⟨y, hy, rfl⟩ := hP.surj x (subset_closure (hCh hx)) ⟨z, subset_closure hz, e⟩
  have hy0 : y ≠ pt 0 := fun e0 => half_ne (hCh hx) (by rw [e0, hP.zero])
  rw [hP.cover y hy] at e
  exact ⟨y, half_of_cover h.hq hy hy0 (h.strip.2 (subset_closure hz) (cin_mem h.hq hy) e ▸ hz), rfl⟩

theorem band_in : B.closed ⊆ P '' closure half := by
  rintro x (hx | hx)
  · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    exact image_mono subset_closure (disk_in h hP hB hY hC hxC)
  · exact hY (rim_trace (pre_of_ordered hB.1.1) hx)

theorem qemb : Emb (Qi P) B B.disks :=
  ⟨hP.qcont.mono (band_in h hP hB hY), hP.qinj.mono (band_in h hP hB hY), fun C hC hp => N17_2Comp.pole_not_mem_half (hB.1.2.2.2 C hC hp),
    fun _ hC _ hz => hP.qconf (disk_in h hP hB hY hC hz)⟩

/-- The complement of the inverse image is connected. -/
theorem q_holes : IsConnected (Qi P '' B.closed)ᶜ := by
  have hin := band_in h hP hB hY
  have hc := hB.1.1.2.2.2.2.2.2.2.2.2.2.2.1.isPreconnected
  have hcl := band_closed B
  have hEc : IsClosed (Qi P '' B.closed) := (hcl.isCompact.image_of_continuousOn (hP.qcont.mono hin)).isClosed
  have hEs : Qi P '' B.closed ⊆ closure half := by rintro _ ⟨x, hx, rfl⟩; exact hP.qmem (hin hx)
  have hPE : ∀ y ∈ Qi P '' B.closed, P y ∈ B.closed := by rintro _ ⟨x, hx, rfl⟩; rw [hP.pq (hin hx)]; exact hx
  have hPE' : ∀ y ∈ closure half, P y ∈ B.closed → y ∈ Qi P '' B.closed := fun y hy h1 => ⟨_, h1, hP.qp hy⟩
  have hqn : north (-1) ∉ closure half := south_out
  refine ⟨⟨_, fun h => hqn (hEs h)⟩, isPreconnected_of_forall (north (-1)) fun p hp => ?_⟩
  suffices hqp : north (-1) ∈ connectedComponentIn (Qi P '' B.closed)ᶜ p from
    ⟨_, connectedComponentIn_subset _ _, hqp, mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩
  by_contra hno
  set V := connectedComponentIn (Qi P '' B.closed)ᶜ p with hV
  have hVo : IsOpen V := hEc.isOpen_compl.connectedComponentIn
  have hpV : p ∈ V := mem_connectedComponentIn hp
  have hVE : V ⊆ (Qi P '' B.closed)ᶜ := connectedComponentIn_subset _ _
  have hfrV : frontier V ⊆ Qi P '' B.closed := fun x hx => by
    by_contra hn
    have h1 := comp_adh (frontier_subset_closure hx) hn hp
    rw [hVo.frontier_eq] at hx
    exact hx.2 h1
  have hVh : V ⊆ half := N57_2Fin.open_half hVo fun v hv => by
    by_contra hn
    have h3 := lower_conn.subset_connectedComponentIn hn (compl_subset_compl.2 hEs)
    rw [← connectedComponentIn_eq hv] at h3
    exact hno (h3 hqn)
  have hWo : IsOpen (P '' V) := N47_2Fin.open_image hVo (fun e => N17_2Comp.pole_not_mem_half (hVh e)) (hP.inj.mono (hVh.trans subset_closure)) fun z hz => hP.conf z (hVh hz)
  have hcV : closure V ⊆ closure half := closure_mono hVh
  have hWf : frontier (P '' V) ⊆ B.closed := by
    intro z hz
    have h1 : closure (P '' V) ⊆ P '' closure V :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hP.cont.mono hcV)).isClosed
    obtain ⟨x, hx, rfl⟩ := h1 (frontier_subset_closure hz)
    refine hPE _ (hfrV ?_)
    rw [hVo.frontier_eq]
    exact ⟨hx, fun hxV => by rw [hWo.frontier_eq] at hz; exact hz.2 ⟨x, hxV, rfl⟩⟩
  have h1 := N14_1.subset_of_frontier hc hWo (fun v hv hv' => hv (hWf hv')) ⟨P p, fun e => hVE hpV (hPE' _ (subset_closure (hVh hpV)) e), p, hpV, rfl⟩
  obtain ⟨y, hy, e⟩ := h1 (fun e => hqn (hB.1.2.2.1 e) : north (-1) ∈ B.closedᶜ)
  exact hqn (e ▸ hP.maps (subset_closure (hVh hy)))

include hf

/-- **The banks pulled back through the lifted chart.** -/
theorem pull : (B.projected (Qi P)).occupiedAt q (Y.map (Qi P)) ∧ (B.projected (Qi P)).closed = Qi P '' B.closed ∧
    ∀ s, ((B.projected (Qi P)) s).map P = B s := by
  have hin := band_in h hP hB hY
  have hE := qemb h hP hB hY
  have hPr := pre_of_ordered hB.1.1
  have h1 := pre_map hPr hE
  have h2 := closed_map hPr hE
  have h3 := disks_eq h1
  have hord : (B.projected (Qi P)).ordered (Y.map (Qi P)) := ordered_of h1 (band_closed _) (h2 ▸ q_holes h hP hB hY)
  have hsub : (B.projected (Qi P)).closed ⊆ closure half := by rw [h2]; rintro _ ⟨x, hx, rfl⟩; exact hP.qmem (hin hx)
  have hdsk : ∀ C ∈ (B.projected (Qi P)).disks, C.U ⊆ half := by
    rw [h3]; rintro _ ⟨C, hC, rfl⟩ _ ⟨x, hx, rfl⟩; exact hP.qhalf (disk_in h hP hB hY hC hx)
  have hI : Is (B.projected (Qi P)) (Y.map (Qi P)) := ⟨hord, hsub, hdsk⟩
  have hback : ∀ y ∈ (B.projected (Qi P)).closed, P y ∈ B.closed := by
    rw [h2]; rintro _ ⟨x, hx, rfl⟩; rw [hP.pq (hin hx)]; exact hx
  have htr : ∀ s, ((B.projected (Qi P)) s).trace = Qi P '' (B s).trace := fun s => N54_1Fin.trace_map_on (hE.cont.mono (walk_closed s))
  have hst : ∀ s, ((B.projected (Qi P)) s).start = pt 0 := fun s => by
    have e1 : ((B s).map (Qi P)).start = Qi P (B s).start := (N59_2.map_endpoints (hE.cont.mono (walk_closed s))).1
    show ((B s).map (Qi P)).start = _
    rw [e1, (hB.1.1.1 s).2.1, hf, hP.qzero]
  have hcov : ∀ y ∈ closure half, coverDisk q y = roundIn q (InverseOn F (closure half) (coverIn u (P y))) := fun y hy => by
    rw [disc_of h.hq hy, hP.cover y hy, inverseOn_eq h.strip.2 (cin_mem h.hq hy)]
  have hcont : ContinuousOn (coverDisk q) (B.projected (Qi P)).closed := by
    refine ContinuousOn.congr ?_ fun y hy => hcov y (hsub hy)
    refine (N47_2Fin.continuousOn_roundIn h.hq).comp (t := closure half) ?_ fun y hy => ?_
    · refine ContinuousOn.comp (g := InverseOn F (closure half)) (t := F '' closure half) (continuousOn_inverseOn cpt_half h.strip.1.1.2 h.strip.2) ?_ fun y hy => ?_
      · exact ((N59_2Fin.continuous_diskToHalf u h.hu).comp_continuousOn hB.2.1).comp (hP.cont.mono hsub) hback
      · rw [hP.cover y (hsub hy)]; exact ⟨_, cin_mem h.hq (hsub hy), rfl⟩
    · show InverseOn F (closure half) (coverIn u (P y)) ∈ closure half
      rw [hP.cover y (hsub hy), inverseOn_eq h.strip.2 (cin_mem h.hq (hsub hy))]; exact cin_mem h.hq (hsub hy)
  have hup : ∀ {x y : Sph}, x ∈ closure half → y ∈ closure half → coverDisk q x = coverDisk q y → coverDisk u (P x) = coverDisk u (P y) := fun {x y} hx hy e => by
    rw [disc_of h.hu (hP.maps hx), disc_of h.hu (hP.maps hy), hP.cover x hx, hP.cover y hy]
    show roundIn u (F (diskToHalf q (coverDisk q x))) = roundIn u (F (diskToHalf q (coverDisk q y)))
    rw [e]
  refine ⟨⟨⟨hord, hI.fill, hsub, hdsk⟩, hcont, ?_, fun C hC => ?_, fun z hz _ _ => ?_, fun s => ?_, ?_⟩, h2, fun s => ?_⟩
  · -- the cover is injective on the disks
    intro x hx y hy e
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.1 hy
    have mx := subset_closure (hdsk C hC hxC)
    have my := subset_closure (hdsk D hD hyD)
    have e' := hup mx my e
    rw [h3] at hC hD
    obtain ⟨C', hC', rfl⟩ := hC
    obtain ⟨D', hD', rfl⟩ := hD
    obtain ⟨x', hx', rfl⟩ := hxC
    obtain ⟨y', hy', rfl⟩ := hyD
    rw [hP.pq (image_mono subset_closure (disk_in h hP hB hY hC' hx')), hP.pq (image_mono subset_closure (disk_in h hP hB hY hD' hy'))] at e'
    rw [hB.2.2.1 (mem_iUnion₂.2 ⟨_, hC', hx'⟩) (mem_iUnion₂.2 ⟨_, hD', hy'⟩) e']
  · -- the images of the disks are components
    have hU := disk_open hC
    have hUh := hdsk C hC
    refine comp_of ((disk_conn hC).image _ (hcont.mono fun x hx => Or.inl (mem_iUnion₂.2 ⟨C, hC, hx⟩))) (cov_open q hU hUh) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨cov_disc q (hUh hx), ?_⟩
      rintro ⟨r, hr, e⟩
      have mr : r ∈ closure half := hsub (Or.inr hr)
      have e' := hup mr (subset_closure (hUh hx)) e
      obtain ⟨s, hs⟩ := of_rim hr
      rw [htr] at hs
      obtain ⟨r', hr', rfl⟩ := hs
      rw [h3] at hC
      obtain ⟨C', hC', rfl⟩ := hC
      obtain ⟨x', hx', rfl⟩ := hx
      rw [hP.pq (hin (walk_closed s hr')), hP.pq (image_mono subset_closure (disk_in h hP hB hY hC' hx'))] at e'
      obtain ⟨z, hz, hz2⟩ := hB.2.2.2.1 C' hC'
      have h4 : coverDisk u x' ∈ connectedComponentIn (disc \ coverDisk u '' B.rim) z := by rw [← hz2]; exact ⟨x', hx', rfl⟩
      exact (connectedComponentIn_subset _ _ h4).2 ⟨r', rim_of hr', e'⟩
    · have h4 : closure (coverDisk q '' C.U) ⊆ coverDisk q '' closure C.U :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono (disk_closed hC))).isClosed
      refine h4.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxU : x ∈ C.U
      · exact Or.inl ⟨x, hxU, rfl⟩
      · exact Or.inr ⟨x, front_rim hC (by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩), rfl⟩
  · obtain ⟨v, hv⟩ := encard_eq_one.1 ((pre_of_ordered hord).once z hz)
    have h4 : (Y.map (Qi P)).firstTime {z} ∈ (Y.map (Qi P)).times z := ⟨fmem _ _, first_run (rim_trace (pre_of_ordered hord) (Or.inl hz.1))⟩
    rw [hv] at h4 ⊢; rw [mem_singleton_iff.1 h4]
  · -- the banks start in the half-plane
    rw [near_int (hord.1 s).1, hst]
    have h0 : pt 0 ∈ ((B.projected (Qi P)) s).trace := hst s ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h4 := hcont (pt 0) (walk_closed s h0)
    have hdo : IsOpen (disc : Set Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    obtain ⟨O, hO, h5, h6⟩ := mem_nhdsWithin.1 (h4 (hdo.mem_nhds (by rw [cov_zero]; exact ⟨0, mem_ball_self one_pos, rfl⟩)))
    refine ⟨O, hO, h5, fun w hw hwO hw0 => half_of_cover h.hq (hsub (walk_closed s hw)) hw0 ?_⟩
    obtain ⟨z, hz, e⟩ := h6 ⟨hwO, walk_closed s hw⟩
    show diskToHalf q (coverDisk q w) ∈ half
    rw [← e]
    obtain ⟨e1, e2⟩ := dth_half h.hq (mem_ball_zero_iff.1 hz)
    rw [e1]; exact N57_2Fin.pt_half.2 e2
  · -- contacts near the target
    have h4 := (near_con (hB.1.1.1 .left).1 (S := B.contacts) inter_subset_left).1 hB.2.2.2.2.2.2
    rw [(hB.1.1.1 .left).2.1, hf] at h4
    rw [near_con (hord.1 .left).1 (S := (B.projected (Qi P)).contacts) inter_subset_left, hst]
    intro O hO hO0
    obtain ⟨O', hO', h5, h6⟩ := pull_near isClosed_closure hP.cont (fun x hx e => hP.inj hx (N47_2Fin.mem_chalf.2 (by simp)) (e.trans hP.zero.symm)) hO hO0
    obtain ⟨w, hw, hwO, hw0⟩ := h4 O' hO' h5
    have hwR : w ∈ P '' closure half := hin (walk_closed .left hw.1)
    refine ⟨Qi P w, ⟨by rw [htr]; exact ⟨w, hw.1, rfl⟩, by rw [htr]; exact ⟨w, hw.2, rfl⟩⟩, h6 _ (hP.qmem hwR) (by rw [hP.pq hwR]; exact hwO), fun e => hw0 ?_⟩
    rw [← hP.pq hwR, e, hP.zero]
  · have hs : (B s).trace ⊆ P '' closure half := (walk_closed s).trans hin
    show ((B s).map (Qi P)).map P = B s
    rw [N17_2Chart.map_map (cpt_half.image_of_continuousOn hP.cont) cpt_half hs hP.qcont (fun x hx => hP.qmem hx) hP.cont,
      N17_2Chart.map_congr (f := P ∘ Qi P) (g := id) hs fun x hx => hP.pq hx]
    exact N62_7Fin.ofFun_run _

end Pull

end IGBlueprint.Lib.N68_1Fin

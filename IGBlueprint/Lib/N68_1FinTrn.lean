import IGBlueprint.Lib.N68_1FinInr

/-!
# Node 68.1: from the banks of the cell word to the record `Cel` (deterministic)

`once_of`: the banks in the cell have the opening as a contact, so the path in the cell is there only once; hence the lifted path of `u` is at the lifted
entrance only once. `cel_of`: the record `Cel` from the record `Inr` of the cell word, the target and the field of the cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (first_run pre_of_ordered exists_seen run_mem)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam ofFun_run map_ofFun)

local notation "I" => unitInterval

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell}

namespace Pre

variable (S : Pre d u C D₀)
include S

/-- **The lifted path is at the lifted entrance only once.** -/
theorem once_of (hD : DiscOK d D₀ u) (hi : Inr d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)) : OnceOK d D₀ u := by
  obtain ⟨a, P, ha, hP, hfirst⟩ := S.exists_at hD
  have hc := S.cht
  obtain ⟨hdc, hds⟩ := hD
  intro t ht r hr e hta
  set L := fullLift d.K d.w u d.g with hLd
  set F := d.toCell D₀
  set q := d.relative D₀ u
  set R := N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) q (d.gapField D₀)
  set X' := fullLift d.K (D₀.b.innerWord d.K) q (d.gapField D₀)
  have hL := S.lifted
  have hf : L.finish = pt 0 := S.shape.2.1
  have htm : L.times (pt 0) = {1} := S.shape.2.2.1
  have hta' : t = a := hta.trans hfirst.symm
  subst hta'
  have hLr := N59_2Fin.continuous_run L
  have hAf : (N64_2Fin.entered d C).finish = F (pt 0) := S.frm.lead_finish.trans S.frm.cell_zero.symm
  -- the time is not before the entrance
  have hra : t ≤ r := by
    by_contra hn
    refine ha.before r ⟨hr.1, not_le.1 hn⟩ ?_
    rw [← ha.at']; exact congrArg _ e.symm
  have hFc : ContinuousOn (F ∘ diskToHalf q) (closure disc) := hc.strip.1.1.2.comp (N59_2Fin.continuous_diskToHalf _ hc.hq).continuousOn (dth_maps hc.hq)
  have hseg : ∀ s ∈ I, t + (1 - t) * s ∈ Icc t 1 := fun s hs => ⟨by nlinarith [ha.mem.1, ha.mem.2, hs.1], by nlinarith [ha.mem.1, ha.mem.2, hs.1, hs.2]⟩
  have hsegI : ∀ s ∈ I, t + (1 - t) * s ∈ I := fun s hs => ⟨ht.1.trans (hseg s hs).1, (hseg s hs).2⟩
  -- the preimage of the path under the lifted chart
  have hmem : ∀ s ∈ I, L.run (t + (1 - t) * s) ∈ P '' closure half := fun s hs => by
    refine hP.surj _ (hL.2.2.1 ⟨_, hsegI s hs, rfl⟩) ?_
    have h1 := ha.suf _ (hseg s hs)
    rw [N54_1Fin.trace_map_on (hFc.mono hdc)] at h1
    obtain ⟨x, hx, e'⟩ := h1
    rw [← e']; exact ⟨_, dth_maps hc.hq (hdc hx), rfl⟩
  have hG : ContinuousOn (fun s => Qi P (L.run (t + (1 - t) * s))) (Icc 0 1) := hP.qcont.comp (hLr.comp (by fun_prop)).continuousOn hmem
  obtain ⟨φ, hφ⟩ := exists_clocked hG
  set Y := Curve.ofFun fun s => Qi P (L.run (t + (1 - t) * s)) with hY
  have hz : ∀ s ∈ I, Qi P (L.run (t + (1 - t) * s)) = pt 0 → s = 1 := fun s hs e' => by
    have h1 : L.run (t + (1 - t) * s) = pt 0 := by rw [← hP.pq (hmem s hs), e', hP.zero]
    have h2 : t + (1 - t) * s ∈ L.times (pt 0) := ⟨hsegI s hs, h1⟩
    rw [htm, mem_singleton_iff] at h2
    have : (1 - t) * (1 - s) = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3 <;> linarith [ha.mem.2]
  have hst : Y.start = pole := by
    rw [hφ.start]
    show Qi P (L.run (t + (1 - t) * 0)) = _
    rw [mul_zero, add_zero, ← hP.start, hP.qp N17_2Chart.pole_mem]
  have hfin : Y.finish = pt 0 := by
    rw [hφ.finish]
    show Qi P (L.run (t + (1 - t) * 1)) = _
    rw [mul_one, add_sub_cancel, show L.run 1 = pt 0 from hf, hP.qzero]
  have hYt : Y.trace = (fun s => Qi P (L.run (t + (1 - t) * s))) '' I := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hφ.surj hp
      exact ⟨s, hs, (hφ.run s hs).symm⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨φ s, hφ.maps hs, hφ.run s hs⟩
  have hsub : Y.trace ⊆ closure half := by rw [hYt]; rintro _ ⟨s, hs, rfl⟩; exact hP.qmem (hmem s hs)
  have hcov : ∀ x ∈ Y.trace, F (coverIn q x) = coverIn u (P x) := fun x hx => (hP.cover x (hsub hx)).symm
  have hPY : P '' Y.trace ⊆ L.trace := by
    rw [hYt]; rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    show P (Qi P (L.run (t + (1 - t) * s))) ∈ _
    rw [hP.pq (hmem s hs)]; exact ⟨_, hsegI s hs, rfl⟩
  have huc : ContinuousOn (coverIn u) L.trace := (N59_2Fin.continuous_diskToHalf u S.hu).comp_continuousOn hL.2.2.2.2.1
  have hcc : ContinuousOn (coverDisk q) Y.trace := by
    have h1 : ContinuousOn (InverseOn F (closure half)) (F '' closure half) := N14_1.continuousOn_inverseOn cpt_half hc.strip.1.1.2 hc.strip.2
    have h2 : ContinuousOn (fun x => InverseOn F (closure half) (coverIn u (P x))) Y.trace :=
      h1.comp (huc.comp (hP.cont.mono hsub) fun x hx => hPY ⟨x, hx, rfl⟩) fun x hx => by
        rw [← hcov x hx]; exact ⟨_, cin_mem hc.hq (hsub hx), rfl⟩
    have h3 : ContinuousOn (fun x => roundIn q (InverseOn F (closure half) (coverIn u (P x)))) Y.trace :=
      (N47_2Fin.continuousOn_roundIn hc.hq).comp h2 fun x hx => by
        rw [← hcov x hx, N6_4Fin.inverseOn_eq hc.strip.2 (cin_mem hc.hq (hsub hx))]; exact cin_mem hc.hq (hsub hx)
    refine h3.congr fun x hx => ?_
    show coverDisk q x = roundIn q (InverseOn F (closure half) (coverIn u (P x)))
    rw [disc_of hc.hq (hsub hx), ← hcov x hx, N6_4Fin.inverseOn_eq hc.strip.2 (cin_mem hc.hq (hsub hx))]
  have hdinj : InjOn (F ∘ diskToHalf q) (closure disc) := hc.strip.2.comp (fun x hx y hy e' => by
    have key : ∀ w ∈ closure disc, roundIn q (diskToHalf q w) = w := fun w hw => by
      induction w using OnePoint.rec with
      | infty => exact absurd hw N47_2Fin.pole_cdisc
      | coe z => exact N47_2Fin.roundIn_dth hc.hq hw
    rw [← key x hx, e', key y hy]) (dth_maps hc.hq)
  have hYP : Y.map P = L.part t 1 := by
    have h1 : ContinuousOn (fun s => P (Qi P (L.run (t + (1 - t) * s)))) (Icc 0 1) := hP.cont.comp hG fun s hs => hP.qmem (hmem s hs)
    rw [hY, map_ofFun (P := P) hG h1]
    show _ = Curve.ofFun fun s => L.run (t + (1 - t) * s)
    exact (N62_7Fin.ofFun_congr (h1.congr fun s hs => (hP.pq (hmem s hs)).symm) fun s hs => (hP.pq (hmem s hs)).symm)
  have hmap : Y.map (coverDisk q) = R := by
    have hYc : IsCompact Y.trace := (N9_8.isClosed_trace _).isCompact
    refine map_cancel (Φ := F ∘ diskToHalf q) isClosed_closure.isCompact hFc hdinj ?_ hdc ?_
    · rw [N54_1Fin.trace_map_on hcc]; rintro _ ⟨x, hx, rfl⟩; exact dcl q (hsub hx)
    · have e1 : (Y.map (coverDisk q)).map (F ∘ diskToHalf q) = Y.map (F ∘ diskToHalf q ∘ coverDisk q) :=
        N17_2Chart.map_map hYc isClosed_closure.isCompact Subset.rfl hcc (fun x hx => dcl q (hsub hx)) hFc
      rw [e1, ← ha.tail, ← hYP, N17_2Chart.map_map hYc (hYc.image_of_continuousOn (hP.cont.mono hsub)) Subset.rfl (hP.cont.mono hsub) (mapsTo_image _ _)
        (huc.mono hPY)]
      exact N17_2Chart.map_congr Subset.rfl fun x hx => hcov x hx
  have hl : Y.liftsFrom q R := by
    refine ⟨hds, hst, hsub, fun h0 => ?_, hcc, hmap⟩
    obtain ⟨s, hs, e'⟩ := hφ.openTrace h0
    exact hs.2.ne (hz s ⟨hs.1.le, hs.2.le⟩ e')
  have hYX : X' = Y := lift_same hl hfin hi.shape.1
  -- the opening is a contact of the banks in the cell
  have hsh := hi.shape
  have hord := hsh.2.2.2.2.1.1
  have hcon : pole ∈ (geometricBanks d.K (D₀.b.innerWord d.K) q (d.gapField D₀)).contacts := by
    have h1 : ∀ s, (geometricBanks d.K (D₀.b.innerWord d.K) q (d.gapField D₀) s).finish = pole := fun s => (hord.1 s).2.2.trans hsh.1.2.1
    exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, h1 .left⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, h1 .right⟩⟩
  have hv := (pre_of_ordered hord).once pole hcon
  change X'.visits pole = 1 at hv
  rw [hYX] at hv
  -- so the lifted path rests from `t` to `r`
  by_contra hne
  have hlt : t < r := lt_of_le_of_ne hra (Ne.symm hne)
  have h1t : 0 < 1 - t := by linarith [ha.mem.2]
  set s₀ := (r - t) / (1 - t) with hs₀
  have hs₀I : s₀ ∈ I := ⟨div_nonneg (by linarith) h1t.le, (div_le_one h1t).2 (by linarith [hr.2])⟩
  have es₀ : t + (1 - t) * s₀ = r := by rw [hs₀, mul_div_cancel₀ _ h1t.ne']; ring
  have h2 : Y.run (φ s₀) = pole := by
    rw [hφ.run s₀ hs₀I]
    show Qi P (L.run (t + (1 - t) * s₀)) = _
    rw [es₀, ← e, ← hP.start, hP.qp N17_2Chart.pole_mem]
  have h3 : φ s₀ = 0 := by
    have h5 : ∀ x ∈ Y.times pole, ∀ y ∈ Y.times pole, x = y := by
      obtain ⟨x, hx⟩ := encard_eq_one.1 hv
      rw [hx]; rintro _ rfl _ rfl; rfl
    exact h5 _ ⟨hφ.maps hs₀I, h2⟩ _ ⟨⟨le_rfl, zero_le_one⟩, hst⟩
  have hLne : L.start ≠ L.finish := by rw [hL.2.1, hf]; exact fun h => OnePoint.coe_ne_infty _ h.symm
  obtain ⟨r', hr', hm⟩ := N49_5Fin.run_moves hLne ht.1 hlt hr.2
  refine hm ?_
  set s₁ := (r' - t) / (1 - t) with hs₁
  have hs₁I : s₁ ∈ I := ⟨div_nonneg (by linarith [hr'.1]) h1t.le, (div_le_one h1t).2 (by linarith [hr'.2, hr.2])⟩
  have es₁ : t + (1 - t) * s₁ = r' := by rw [hs₁, mul_div_cancel₀ _ h1t.ne']; ring
  have h4 : φ s₁ = 0 := le_antisymm (h3 ▸ hφ.mono hs₁I hs₀I (div_le_div_of_nonneg_right (by linarith [hr'.2]) h1t.le)) (hφ.maps hs₁I).1
  have h6 := hφ.run s₁ hs₁I
  rw [h4, show Y.run 0 = pole from hst] at h6
  have h7 := congrArg P h6
  rw [hP.pq (hmem s₁ hs₁I), hP.start, es₁] at h7
  exact h7.symm

/-- **The path does not visit the exit of the cell.** -/
theorem exit_of (hD : DiscOK d D₀ u) (hO : OnceOK d D₀ u) (hi : pole ∉ (interiorTarget d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)).trace) :
    d.toCell D₀ pole ∉ (interiorTarget d.K d.w u d.g).trace := by
  intro he
  obtain ⟨a, P, h⟩ := S.exists_lft hD hO
  have hc := S.cht
  have hne : d.toCell D₀ pole ≠ d.toCell D₀ (pt 0) := fun h1 =>
    OnePoint.infty_ne_coe _ (hc.strip.2 N17_2Chart.pole_mem N6_6.pt_zero_mem_closure_half h1)
  rw [proj_gen S.hu S.lifted] at he
  obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := he
  rcases le_total t a with h1 | h1
  · have h2 := h.cut.pre t ⟨ht.1, h1⟩
    rw [e] at h2
    exact hne (S.lead_cell h2 ⟨_, N17_2Chart.pole_mem, rfl⟩)
  · have h2 := h.cut.suf t ⟨h1, ht.2⟩
    rw [e, N54_1Fin.trace_map_on (h.dcont.mono h.sub)] at h2
    obtain ⟨x, hx, e'⟩ := h2
    have h3 := hc.strip.2 (dth_maps hc.hq (h.sub hx)) N17_2Chart.pole_mem e'
    refine hi ?_
    show pole ∈ ((N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)).map (diskToHalf (d.relative D₀ u))).trace
    rw [N54_1Fin.trace_map_on ((N59_2Fin.continuous_diskToHalf _ hc.hq).continuousOn)]
    exact ⟨x, hx, h3⟩

/-- **The record of the cell.** -/
theorem cel_of (hD : DiscOK d D₀ u) (hi : Inr d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)) : Cel d D₀ u := by
  have hO := S.once_of hD hi
  obtain ⟨a, P, h⟩ := S.exists_lft hD hO
  obtain ⟨b1, b2, b3, b4, b5⟩ := S.inner_banks h
  have hc := S.cht
  have hafirst : a = (fullLift d.K d.w u d.g).firstTime {x | coverIn u x = d.toCell D₀ (pt 0)} := by
    have hAf : (N64_2Fin.entered d C).finish = d.toCell D₀ (pt 0) := S.frm.lead_finish.trans S.frm.cell_zero.symm
    have haI : a ∈ I := ⟨h.cut.mem.1, h.cut.mem.2.le⟩
    refine le_antisymm (le_csInf (insert_nonempty _ _) ?_) (N4_1.firstTime_le haI (h.cut.at'.trans hAf))
    rintro t (rfl | ⟨ht, h1⟩)
    · exact haI.2
    · by_contra hn
      exact h.cut.before t ⟨ht.1, not_le.1 hn⟩ (h1.trans hAf.symm)
  refine ⟨hO, fun s => ?_, S.exit_of hD hO hi.exit, hD⟩
  · obtain ⟨v, v1, v2, v3, τ, hτ, eτ, hrun⟩ := hi.tl s
    refine ⟨v, v1, v2, v3, ?_⟩
    rw [← hafirst]
    set Z := geometricBanks d.K d.w u d.g
    set Z' := geometricBanks d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)
    change ∃ t ∈ Icc 0 (bt Z (fullLift d.K d.w u d.g) a s), _ ∧ ∀ r ∈ Icc t (bt Z (fullLift d.K d.w u d.g) a s), _
    set β := bt Z (fullLift d.K d.w u d.g) a s
    have hβ : β ∈ I := N4_1.firstTime_mem _ _
    have hZ' : (Z' s).trace ⊆ closure half := (N47_2Fin.walk_closed s).trans b4
    obtain ⟨σ, hσ⟩ := exists_seen (c := Z' s) (h.up.cont.mono hZ') (h.up.inj.mono hZ')
    rw [b5 s] at hσ
    have key : ∀ r ∈ I, coverIn u ((Z s).run (β * σ r)) = d.toCell D₀ (coverIn (d.relative D₀ u) ((Z' s).run r)) := fun r hr => by
      have h1 := hσ.run r hr
      rw [N17_1Fin.part_run _ hβ ⟨hσ.zero ▸ hσ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hr hr.1, hσ.one ▸ hσ.mono.monotoneOn hr ⟨zero_le_one, le_rfl⟩ hr.2⟩] at h1
      rw [h1]; exact h.up.cover _ (hZ' ⟨r, hr, rfl⟩)
    have hσI : ∀ r ∈ I, σ r ∈ I := fun r hr =>
      ⟨hσ.zero ▸ hσ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hr hr.1, hσ.one ▸ hσ.mono.monotoneOn hr ⟨zero_le_one, le_rfl⟩ hr.2⟩
    refine ⟨β * σ τ, ⟨mul_nonneg hβ.1 (hσI τ hτ).1, mul_le_of_le_one_right hβ.1 (hσI τ hτ).2⟩, by rw [key τ hτ, eτ], fun r hr => ?_⟩
    obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ ∈ Icc (σ τ) 1, β * ρ = r := by
      rcases hβ.1.eq_or_lt with h0 | h0
      · exact ⟨1, ⟨(hσI τ hτ).2, le_rfl⟩, by rw [← h0] at hr ⊢; rw [zero_mul] at hr ⊢; exact le_antisymm hr.1 hr.2⟩
      · exact ⟨r / β, ⟨(le_div_iff₀ h0).2 (by linarith [hr.1]), (div_le_one h0).2 hr.2⟩, mul_div_cancel₀ _ h0.ne'⟩
    obtain ⟨r', hr', rfl⟩ := intermediate_value_Icc hτ.2 (hσ.cont.continuousOn (s := Icc τ 1)) (show ρ ∈ Icc (σ τ) (σ 1) by rw [hσ.one]; exact hρ)
    rw [key r' ⟨hτ.1.trans hr'.1, hr'.2⟩]
    exact ⟨_, hrun r' hr', rfl⟩
end Pre

end IGBlueprint.Lib.N68_1Fin

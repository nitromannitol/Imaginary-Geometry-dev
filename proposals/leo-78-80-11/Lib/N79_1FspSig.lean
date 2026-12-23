import IGBlueprint.Lib.N79_1FspRun
import IGBlueprint.Lib.N37_4FinBnkOrbG
import IGBlueprint.S30Marked

/-!
# Node 79.1, `PlaneStep`: the record of the run and the σ-algebra `Gw`

`sigma_eq`: the σ-algebra read from the full record of the run is `Gw`. One direction: the record gives the two lines up to a turn, hence their records, the clock and the past of the
path. Other direction: the records give the lines up to a turn, hence the record without integers; the relative integer of the two rays is read from this by 30.2 (one common source).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N21_1Pair (RadialCode)
open IGBlueprint.Lib.N29_1 (ExteriorRecord)
open IGBlueprint.Lib.N22_1Fin (SamePast)
open IGBlueprint.Lib.N30_2Meas (idxv Reg)
open IGBlueprint.Lib.N30_2Fin (GoodRec)

variable {p : PairParameters} {v : ℝ} {γ : Smp p → Fin 2 → Ray} {Y : Smp p → Radial} {k k' : Smp p}

/-- The run with the clock of the second line. -/
def rn (p : PairParameters) (v : ℝ) (Y : Smp p → Radial) (γ : Smp p → Fin 2 → Ray) (t : ℝ≥0) : SurveyRun (srv p) 2 (Smp p) := run p γ fun k => clk p v Y k t

/-- The data of `Gw`. -/
def dat (p : PairParameters) (v : ℝ) (Y : Smp p → Radial) (t : ℝ≥0) (k : Smp p) : ExteriorRecord × ExteriorRecord × RadialCode :=
  ((one p k).record (ps p).ρ 1, (two p k).record (ps p).ρ (clk p v Y k t), cod t (Y k))

theorem rn_R (h : Ok p v Y γ k) (t : ℝ≥0) : (rn p v Y γ t).R k =
    [(0, .cut 1, true, Ray.addIndex ((RayCut.cut 1).sample (γ k 0)) (-idxv ((γ k 0 0).U 1))),
      (1, .cut (clk p v Y k t), true, Ray.addIndex ((RayCut.cut (clk p v Y k t)).sample (γ k 1)) (-idxv ((γ k 0 0).U 1)))] := all_rq h.reg _

theorem rn_mem (h : Ok p v Y γ k) (t : ℝ≥0) : (rn p v Y γ t).R k ∈ GoodRec 2 2 := by
  rw [rn_R h]
  exact rec_two (good_ray (h.good 0) _ _) (good_ray (h.good 1) _ _)

/-- **The record of the run determines the two lines and the clock.** -/
theorem eqv_of_R (h : Ok p v Y γ k) (h' : Ok p v Y γ k') {t : ℝ≥0} (he : (rn p v Y γ t).R k = (rn p v Y γ t).R k') :
    clk p v Y k t = clk p v Y k' t ∧ Eqv k k' (clk p v Y k t) := by
  rw [rn_R h, rn_R h'] at he
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true, RayCut.cut.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  rw [← h2] at h3
  exact ⟨h2, eqv_of_rays h h' h1 h3⟩

theorem rec_eq {e e' : PlaneRay} {s : ℝ} {n : ℤ} (h : SamePast (e.addIndex n) e' s) (ρ : ℝ) : e.record ρ s = e'.record ρ s := (N37_4Fin.rec_same h ρ).symm

theorem dat_eq (h : Ok p v Y γ k) (h' : Ok p v Y γ k') {t : ℝ≥0} (ht : 0 < t) (hE : Eqv k k' (clk p v Y k t)) : dat p v Y t k = dat p v Y t k' := by
  obtain ⟨n, hn⟩ := hE.line
  have h0 : SamePast ((one p k).addIndex 0) (one p k') 1 := by
    rw [N25_1Fin.addIndex_zero']; exact hE.stub
  have hg := hE.gap
  have hm := h'.car.marked
  rw [← hg] at hm
  unfold N79_1Fsp.dat
  rw [rec_eq h0, rec_eq hn, cod_det h.loc h'.loc h.car.marked hm hE.same, Eqv.clock h h' ht hE]

theorem cont_of_good {e : PlaneRay} (h : e ∈ N22_1Fin.Good) : e ∈ N20_0.planeCont := ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem aem_rec {e : Smp p → PlaneRay} {P : Measure (Smp p)} (he : Measurable e) (hg : ∀ᵐ k ∂P, e k ∈ N20_0.planeCont) {s : Smp p → ℝ} (hs : AEMeasurable s P) (ρ : ℝ) :
    AEMeasurable (fun k => (e k).record ρ (s k)) P := by
  refine (N20_0.measurable_record_of_cont (N20_0.measurable_planeContinuous.comp he) (fun _ => N20_0.planeContinuous_cont _) hs.measurable_mk ρ).aemeasurable.congr ?_
  filter_upwards [hg, hs.ae_eq_mk] with k ha he
  show (N20_0.planeContinuous _).record ρ _ = _
  rw [← he, N20_0.planeContinuous, ite_eq_left ha]

/-- The relative integer is read from the geometry. -/
theorem seed_read {t : ℝ≥0} (hl : (rn p v Y γ t).geometric (wpField (ps p).r)) (hγ : Rays p γ) (hO : ∀ᵐ k ∂wpField (ps p).r, Ok p v Y γ k) :
    ∃ f : Reports 2 → ℤ, ∀ᵐ k ∂wpField (ps p).r,
      f [(1, .cut (clk p v Y k t), false, geoRay (γ k) 1 (clk p v Y k t)), (0, .cut 1, false, geoRay (γ k) 0 1)] =
        idxv ((γ k 1 0).U (clk p v Y k t)) - idxv ((γ k 0 0).U 1) := by
  have hc : (rn p v Y γ t).compact (wpField (ps p).r) := ae_of_all _ fun k j => by
    fin_cases j <;> exact fun h => RayCut.noConfusion h
  obtain ⟨-, f, -, hf⟩ := (n30_2 (wpField (ps p).r) (rn p v Y γ t) ⟨hγ.smp, Or.inl hl⟩ hc).2 1 0
  refine ⟨f, ?_⟩
  filter_upwards [hf, hO] with k hk h
  have h1 : (rn p v Y γ t).pairData 1 0 k = [(1, .cut (clk p v Y k t), false, geoRay (γ k) 1 (clk p v Y k t)), (0, .cut 1, false, geoRay (γ k) 0 1)] := by
    show Request.report (srv p).b.U (srv p).z (γ k) [⟨1, .cut (clk p v Y k t), true⟩, ⟨0, .cut 1, true⟩] .geometric = _
    rw [N37_2Fin.report_geo]
    simp only [List.map_cons, List.map_nil, index_eq h.reg, reduceCtorEq, ite_false]
    rfl
  rw [← h1, hk]
  have a1 : (rn p v Y γ t).active k 1 := fun h => RayCut.noConfusion h
  have a0 : (rn p v Y γ t).active k 0 := fun h => RayCut.noConfusion h
  rw [ite_eq_left ⟨a1, a0, rfl⟩]
  unfold SurveyRun.J
  rw [ite_eq_left a1, ite_eq_left a0]
  have b1 : ((rn p v Y γ t).s k 1).index (srv p).b.U (srv p).z ((rn p v Y γ t).γ k) = idxv ((γ k 1 0).U (clk p v Y k t)) := index_eq h.reg 1 _ true
  have b0 : ((rn p v Y γ t).s k 0).index (srv p).b.U (srv p).z ((rn p v Y γ t).γ k) = idxv ((γ k 0 0).U 1) := index_eq h.reg 0 _ true
  rw [b1, b0]
  ring

theorem Eqv.geo (h : Ok p v Y γ k) (h' : Ok p v Y γ k') {s : ℝ} (hE : Eqv k k' s) : geoRay (γ k) 0 1 = geoRay (γ k') 0 1 ∧ geoRay (γ k) 1 s = geoRay (γ k') 1 s := by
  obtain ⟨i, j, hij⟩ := h.lifts
  obtain ⟨i', j', hij'⟩ := h'.lifts
  have P := h.pt i j hij
  have P' := h'.pt i' j' hij'
  obtain ⟨n, hn⟩ := hE.line
  have h0 : SamePast ((one p k).addIndex 0) (one p k') 1 := by
    rw [N25_1Fin.addIndex_zero']; exact hE.stub
  unfold geoRay
  rw [P.g1, P'.g1, P.g2, P'.g2]
  exact ⟨geo_same P.l1.tip P'.l1.tip h0 i i', geo_same P.l2.tip P'.l2.tip hn j j'⟩

theorem ray_add (g : Ray) (i j : ℤ) : (g.addIndex i).addIndex j = g.addIndex (i + j) := funext fun m => add_add (g m) i j

theorem aem_dat (hp : p.good) (hYm : Measurable Y) (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) {t : ℝ≥0} (ht : 0 < t) :
    AEMeasurable (dat p v Y t) (wpField (ps p).r) := by
  have hm1 : Measurable (one p) := (one_version hp).1
  have hm2 : Measurable (two p) := (one_version hp).1.comp (N29_1.measurable_modField_raise (N21_2.seed_r_pos (ps_good hp)) p.d)
  exact (aem_rec hm1 ((ae_ln hp).mono fun k h => cont_of_good h.1.good) aemeasurable_const _).prodMk
    ((aem_rec hm2 ((ae_ln hp).mono fun k h => cont_of_good h.2.good) (aem_clk hp hYm hY ht) _).prodMk ((measurable_cod t).comp hYm).aemeasurable)

/-- **The record of the run reads `Gw`.** -/
theorem sigma_eq (hp : p.good) (hYm : Measurable Y) (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k))
    (hO : ∀ᵐ k ∂wpField (ps p).r, Ok p v Y γ k) (hγ : Rays p γ) {t : ℝ≥0} (ht : 0 < t) (hl : (rn p v Y γ t).geometric (wpField (ps p).r)) :
    readSigma (wpField (ps p).r) (rn p v Y γ t).R = Gw p v Y t := by
  have i0 := N79_1For.prob hp
  have hg : ∀ᵐ k ∂wpField (ps p).r, ∀ l m, γ k l m ∈ N20_0.planeCont := hO.mono fun k h l m => cont_of_good (h.good l m)
  have hR : AEMeasurable (rn p v Y γ t).R (wpField (ps p).r) :=
    N25_1.aemeasurable_schedule_record hγ.meas.aemeasurable (aem_rq (aem_clk hp hYm hY ht)) hg .all
  refine le_antisymm ?_ ?_
  · -- from the records to the run
    obtain ⟨f, hf⟩ := seed_read hl hγ hO
    let c : ExteriorRecord × ExteriorRecord × RadialCode → ℝ × (ℚ → ℂ × ℝ × ℂ) × (ℚ → ℂ × ℝ × ℂ) := fun z => (z.2.1.1, fun r => z.1.2.1 r, fun r => z.2.1.2.1 r)
    have hc : Measurable c := by
      refine (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk ((measurable_pi_iff.2 fun r => ?_).prodMk (measurable_pi_iff.2 fun r => ?_))
      · exact (measurable_pi_apply (r : ℝ)).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
      · exact (measurable_pi_apply (r : ℝ)).comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
    have i1 : StandardBorelSpace (ℂ × ℝ × ℂ) := inferInstance
    have i2 : StandardBorelSpace (ℚ → ℂ × ℝ × ℂ) := inferInstance
    refine sig_le (std_wp hp) (aem_dat hp hYm hY ht) hc (hO.and hf) ?_
    intro k hk k' hk' he
    obtain ⟨h, hs⟩ := hk
    obtain ⟨h', hs'⟩ := hk'
    have e1 : clk p v Y k t = clk p v Y k' t := congrArg Prod.fst he
    have e2 : ∀ r : ℚ, (one p k).past 1 r = (one p k').past 1 r := fun r => congrFun (congrArg (fun z => z.2.1) he) r
    have e3 : ∀ r : ℚ, (two p k).past (clk p v Y k t) r = (two p k').past (clk p v Y k t) r := fun r => by
      have := congrFun (congrArg (fun z => z.2.2) he) r
      exact this.trans (by show (two p k').past (clk p v Y k' t) r = _; rw [e1])
    obtain ⟨i, j, hij⟩ := h.lifts
    obtain ⟨i', j', hij'⟩ := h'.lifts
    have P := h.pt i j hij
    have P' := h'.pt i' j' hij'
    obtain ⟨m, hm⟩ := past_same P.l1 P'.l1 e2
    have hE : Eqv k k' (clk p v Y k t) := ⟨norm_same zero_le_one P.l1.norm P'.l1.norm (a := m) (b := 0) (by rw [N25_1Fin.addIndex_zero']; exact hm), past_same P.l2 P'.l2 e3⟩
    obtain ⟨g0, g1⟩ := hE.geo h h'
    have hs : f _ = _ := hs
    have hs' : f _ = _ := hs'
    rw [← e1, ← g0, ← g1, hs] at hs'
    rw [rn_R h, rn_R h']
    have r0 : Ray.addIndex ((RayCut.cut 1).sample (γ k 0)) (-idxv ((γ k 0 0).U 1)) = Ray.addIndex ((RayCut.cut 1).sample (γ k' 0)) (-idxv ((γ k' 0 0).U 1)) := g0
    have tw : ∀ g : Fin 2 → Ray, ∀ s, Ray.addIndex ((RayCut.cut s).sample (g 1)) (-idxv ((g 0 0).U 1)) =
        (geoRay g 1 s).addIndex (idxv ((g 1 0).U s) - idxv ((g 0 0).U 1)) := fun g s => by
      unfold geoRay
      rw [ray_add]
      congr 1; ring
    rw [r0, tw, tw, ← e1, ← g1, hs']
  · -- from the run to the records
    obtain ⟨S, _, _, f, g, hf, hgm, hfg⟩ := N30_2Fin.std_rec (n := 2) (m := 2)
    refine sig_le (std_wp hp) hR hf hO fun k h k' h' he => ?_
    have h2 := (hfg _ (rn_mem h t)).symm.trans ((congrArg g he).trans (hfg _ (rn_mem h' t)))
    exact dat_eq h h' ht (eqv_of_R h h' h2).2

end IGBlueprint.Lib.N79_1Fsp

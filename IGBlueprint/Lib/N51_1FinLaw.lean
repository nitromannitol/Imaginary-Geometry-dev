import IGBlueprint.Lib.N51_1FinStp
import IGBlueprint.Lib.N51_1FinTst
import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.N51_1FinAsm

/-!
# Node 51.1: the law of the unsigned field given the record and the other side, in the disc

`ctx`: the facts on the radial kernel of a target. `law_disk`: at the first full fusion the unsigned field has the rooted law of its side,
given the coded record and the readings of the field off the closure of the domain of the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N35_2Fin (Good Cls exists_cls ae_good exists_data diskK_spec given_output)
open IGBlueprint.Lib.N11_1Rep (Tix tst)
open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N32_3Fin (recovers_std)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The facts on the radial kernel of the word `a` with the constant `C`. -/
structure Ctx (K C : ℝ) (a : CircleWord) (ε : ℝ) (M : Radial → ℝ≥0 → DiskField) : Prop where
  pos : 0 < K
  legal : a.legal
  total : a.total = K - 6
  strength : a.strength K = 0
  off : ∀ i, a.offset i = 0
  eps : 0 < ε
  cls : Cls a ε a
  data : N21_2Fin.KernelData K 0 C (diskK K 0 C) a M
  good : ∀ᵐ r ∂radial K (0 / Real.sqrt K) a, Tame r ∧ Run a r ∧ Good a ε K (0 / Real.sqrt K) r

theorem Good.tame {a : CircleWord} {ε q μ : ℝ} {r : Radial} (h : Good a ε q μ r) : Tame r := by
  have hv : ∀ t : ℝ≥0, (t : ℝ≥0∞) < r.life := fun t => by rw [h.life]; exact ENNReal.coe_lt_top
  refine ⟨⟨h.contW, h.contV⟩, h.life, fun t => h.valid.2 t (hv t), ?_⟩
  have h1 := h.valid.1
  rw [show {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ from eq_univ_of_forall hv] at h1
  exact continuousOn_univ.1 h1

theorem circ_off (w : Word) (K : ℝ) (u : ℂ) (i : (w.circular K u).Idx) : (w.circular K u).offset i = 0 := by
  have h : ∀ d ∈ (w.circular K u).data, d.2.2 = 0 := by
    rw [N35_3.circ_data]
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hd; rfl
      · rw [List.mem_singleton.1 hd]
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hd; rfl
  have h1 : (w.circular K u).turns i = 0 := h _ (List.get_mem _ i)
  unfold CircleWord.offset; rw [h1]; simp

theorem ctx (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∃ ε M, Ctx K (w.diskConstant K u) (w.circular K u) ε M := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨h1, h2, h3⟩ := N35_3.circular35 K w hK.1 hw u hu
  obtain ⟨ε, hε, hc⟩ := exists_cls h1
  have hg := ae_good (μ := 0 / Real.sqrt K) hK0 hε hc
  obtain ⟨M, hM⟩ := exists_data (diskK_spec K 0 (w.diskConstant K u) hK0) h1.1 (hg.mono fun r hr => hr.1.life)
  have hr := N49_3Fin.ae_run hK hw hu
  rw [← zero_div (Real.sqrt K)] at hr
  exact ⟨ε, M, hK0, h1, h2, h3, circ_off w K u, hε, hc, hM, by filter_upwards [hg, hr] with r a1 a2 using ⟨Good.tame a1.1, a2, a1.1⟩⟩

section Law
variable {C ε : ℝ} {a : CircleWord} {M : Radial → ℝ≥0 → DiskField}

theorem Ctx.life (h : Ctx K C a ε M) : ∀ᵐ r ∂radial K (0 / Real.sqrt K) a, r.life = ⊤ := h.good.mono fun _ h => h.1.life

theorem Ctx.pair (h : Ctx K C a ε M) : ∀ᵐ x ∂diskK K 0 C a, Tame x.1 ∧ Run a x.1 ∧ Good a ε K (0 / Real.sqrt K) x.1 :=
  ae_pair h.data.fst h.good

theorem Ctx.stop (h : Ctx K C a ε M) : RecordStop (radial K (0 / Real.sqrt K) a) Radial.past fun r => r.firstFull a :=
  stop_full (h.good.mono fun _ hr => ⟨hr.2.1.cont, hr.2.1.fused.imp fun _ => Or.inl⟩)

/-- The first full fusion is a full fusion. -/
theorem full_at {r : Radial} (h : Run a r) : r.allFused a (r.firstFull a) := by
  have hcl : IsClosed {t | r.allFused a t} := by
    have e : {t | r.allFused a t} = ffz a r ⁻¹' {0} := by ext t; exact ffz_zero.symm
    rw [e]
    exact isClosed_singleton.preimage ((continuous_finsetSum _ fun i _ => (h.cont i).abs).mul
      (continuous_finsetSum _ fun i _ => ((h.cont i).sub continuous_const).abs))
  exact hcl.csInf_mem (h.fused.imp fun _ => Or.inl) (OrderBot.bddBelow _)

/-- The side read on the code. -/
def sdr (a : CircleWord) (z : Rcd) : Side := if ∀ i : a.Idx, (decodeRadial z.2).gap a i z.1 = 0 then .right else .left

theorem meas_sdr (a : CircleWord) : Measurable (sdr a) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  have h1 : ∀ i : a.Idx, MeasurableSet {z : Rcd | (decodeRadial z.2).gap a i z.1 = 0} := fun i => by
    have h2 : Measurable fun z : Rcd => (z.2, z.1) := measurable_snd.prodMk measurable_fst
    exact h2 (measurable_decodeRadial_gap a i (measurableSet_singleton (0 : ℝ)))
  rw [ofPred_forall]
  exact MeasurableSet.iInter h1

theorem cut_gaps {ε : ℝ} {r : Radial} {t : ℝ≥0} (h : Cls a ε (r.atCut a t)) {x : ℝ} (hx : ∀ i, r.gap a i t = x) (i : (r.atCut a t).Idx) :
    (r.atCut a t).gap i = x := by
  obtain ⟨j, rfl⟩ := h.sib.lab.surjective i
  rw [N35_2Fin.cut_gap h.sib, hx]

theorem cut_offs {ε : ℝ} {r : Radial} {t : ℝ≥0} (h : Cls a ε (r.atCut a t)) (hx : ∀ i, a.offset i = 0) (i : (r.atCut a t).Idx) :
    (r.atCut a t).offset i = 0 := by
  obtain ⟨j, rfl⟩ := h.sib.lab.surjective i
  rw [h.sib.lab_offset, hx]

/-- The unsigned field read off the rest of the path and the field in the new disc. -/
def outU (K : ℝ) (y : DiskPair) : HField := unsg K (y.1.W 0) y.2

theorem meas_chart (K : ℝ) : Measurable fun p : DiskField × ℝ => pullAdd hWin (rootF p.2) (fun z => -chi K * rootA p.2 z) p.1 := by
  have hc : Measurable cis := by unfold cis; fun_prop
  refine N29_2.measurable_pullAdd_chartFamily (Ω := ℝ) (U := dWin) (V := hWin) rootF (fun W z => -chi K * rootA W z)
    (fun W => (rootF_conf W).1) (fun W => (rootF_conf W).2.injOn) (fun W => (rootF_conf W).2.mapsTo) (fun z hz => ?_)
    (fun W => continuousOn_const.mul (rootA_cont W)) (fun z _ => ?_)
  · simp only [rootF_eq _ (show z ∈ H from hz)]
    exact hc.mul_const _
  · unfold rootA; fun_prop

theorem meas_neg : Measurable fun T : HField => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg

theorem meas_start : Measurable fun y : DiskPair => (y.2, y.1.W 0) :=
  measurable_snd.prodMk ((N35_2Fin.measurable_W 0).comp measurable_fst)

/-- `outU` as a composition. -/
def outP (K : ℝ) : DiskPair → HField :=
  (fun p : DiskField × ℝ => pullAdd hWin (rootF p.2) (fun z => -chi K * rootA p.2 z) p.1) ∘ fun y : DiskPair => (y.2, y.1.W 0)

theorem meas_outP (K : ℝ) : Measurable (outP K) := (meas_chart K).comp meas_start

theorem outU_eq (K : ℝ) : outU K = (fun T : HField => -T) ∘ outP K := rfl

theorem meas_outU (K : ℝ) : Measurable (outU K) := by rw [outU_eq]; exact meas_neg.comp (meas_outP K)

/-- **The law of the unsigned field at a collapsed word.** -/
theorem out_law (hK : 0 < K) (hw : w.ordered) (hu : u ∈ H) {d : CircleWord} (hd : Cls a ε d) (hε : 0 < ε) (ht : a.total = K - 6)
    (s : Side) (hg : ∀ i, d.gap i = s.select fullTurn 0) (ho : ∀ i, d.offset i = 0) :
    (diskK K 0 (w.diskConstant K u) d).map (outU K) = s.rootLaw K := by
  have h1 := (diskK_spec K 0 (w.diskConstant K u) hK).2 d hd.ord
  have h2 : ∀ᵐ x ∂diskK K 0 (w.diskConstant K u) d, x.1.W 0 = d.w := by
    refine ae_pair (p := fun r => r.W 0 = d.w) h1.1.1 ?_
    filter_upwards [ae_good (μ := 0 / Real.sqrt K) hK hε hd] with r hr
    exact congrArg CircleWord.w hr.2
  rw [Measure.map_congr (g := unsg K d.w ∘ Prod.snd) (h2.mono fun x hx => by show unsg K (x.1.W 0) x.2 = _; rw [hx]; rfl),
    ← Measure.map_map (unsg_meas K d.w) measurable_snd, h1.1.2, const_val hK hw hu]
  exact root_law hK s ho (by rw [hd.sib.total_eq, ht]) hg

/-- **The law in the disc.** The readings are those of the family `dt hu (tst i)`. -/
theorem law_disk (hw : w.ordered) (hu : u ∈ H) (h : Ctx K (w.diskConstant K u) a ε M) :
    ∃ Z : DiskPair → Rcd, Measurable Z ∧
      (∀ᵐ x ∂diskK K 0 (w.diskConstant K u) a, Z x = (x.1.firstFull a, cod (x.1.firstFull a) x.1)) ∧
      Given (diskK K 0 (w.diskConstant K u) a)
        (fun x => (Z x, rdn (fun i : Tix => dt hu (tst i)) (fun x => oW (Z x)) Prod.snd x))
        (fun x => unsg K (x.1.W (x.1.firstFull a)) (x.1.rechart 0 (chi K) 0 (x.1.firstFull a) x.2))
        (fun z => (sdr a z.1).rootLaw K) := by
  have hP := h.data.prob
  set L := diskK K 0 (w.diskConstant K u) a with hL
  obtain ⟨Z, hZ, hZe, hM, hG⟩ := cut_pack h.pos h.data h.legal h.strength h.life h.stop
  have hg := h.pair
  have hout : ∀ x : DiskPair, outU K (x.1.rest (x.1.firstFull a), x.1.rechart 0 (chi K) 0 (x.1.firstFull a) x.2) =
      unsg K (x.1.W (x.1.firstFull a)) (x.1.rechart 0 (chi K) 0 (x.1.firstFull a) x.2) := fun x => by
    show unsg K (x.1.W (x.1.firstFull a + 0)) _ = _
    rw [add_zero]
  have hG1 : Given L Z (fun x => unsg K (x.1.W (x.1.firstFull a)) (x.1.rechart 0 (chi K) 0 (x.1.firstFull a) x.2))
      (fun z => (sdr a z).rootLaw K) := by
    have h1 := given_output hG (meas_outU K) (K' := fun z => (sdr a z).rootLaw K)
      ((measurable_from_top (f := fun s : Side => s.rootLaw K)).comp (meas_sdr a)).aemeasurable (fun z => inferInstance) (by
        filter_upwards [hg, hZe] with x h2 h3
        obtain ⟨ht, hr, hgd⟩ := h2
        have hcut := hgd.cut (x.1.firstFull a)
        have e1 : (decodeRadial (Z x).2).atCut a (Z x).1 = x.1.atCut a (x.1.firstFull a) := by rw [h3]; exact wd_cod ht.cset ht.life a _
        have e2 : ∀ i, (decodeRadial (Z x).2).gap a i (Z x).1 = x.1.gap a i (x.1.firstFull a) := fun i => by
          rw [h3, decode_cod ht.cset ht.life]
          unfold Radial.gap
          rw [stp_W le_rfl, stp_V le_rfl]
        show (sdr a (Z x)).rootLaw K = (diskK K 0 (w.diskConstant K u) ((decodeRadial (Z x).2).atCut a (Z x).1)).map (outU K)
        rw [e1]
        refine (out_law h.pos hw hu hcut h.eps h.total (sdr a (Z x)) (fun i => ?_) (cut_offs hcut h.off)).symm
        refine cut_gaps hcut (fun i => ?_) i
        unfold sdr
        simp only [e2]
        rcases full_at hr with h4 | h4
        · rw [ite_eq_left (show ∀ i, x.1.gap a i (x.1.firstFull a) = 0 from h4)]; exact h4 i
        · by_cases h5 : ∀ i, x.1.gap a i (x.1.firstFull a) = 0
          · rw [ite_eq_left h5]; exact h5 i
          · rw [ite_eq_right h5]; exact h4 i)
    simpa only [hout] using h1
  refine ⟨Z, hZ, hZe, given_off (o := rW) hZ measurable_snd meas_oW meas_dW hM ?_ hG1 ?_⟩
  · filter_upwards [hg, hZe] with x h2 h3
    refine rec_spl _ ?_ ?_
    · rw [h3, decode_cod h2.1.cset h2.1.life, trace_stp]; exact h2.1.closed _
    · rw [h3, decode_cod h2.1.cset h2.1.life, trace_stp, dm_cod h2.1.cset h2.1.life]; exact h2.1.dom_eq _
  · have hS : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have hN : Nonempty HField := ⟨0⟩
    have hR : Measurable (rdn (fun i : Tix => dt hu (tst i)) (fun x => dW (Z x)) (Prod.snd : DiskPair → DiskField)) :=
      measurable_pi_iff.2 fun i => rdn_meas hZ measurable_snd meas_dW i
    refine recovers_std (IGBlueprint.Lib.N24_2Fin.stdAe_pair (hg.mono fun x hx => hx.1.cset)) (hZ.prodMk hR).aemeasurable hG1.2.1
      (D := {x | Tame x.1 ∧ Z x = (x.1.firstFull a, cod (x.1.firstFull a) x.1)}) (by filter_upwards [hg, hZe] with x h1 h2 using ⟨h1.1, h2⟩) ?_
    rintro x ⟨hx, hxZ⟩ y ⟨hy, hyZ⟩ hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    replace h1 : Z x = Z y := h1
    replace h2 : rdn _ (fun x => dW (Z x)) Prod.snd x = rdn _ (fun x => dW (Z x)) Prod.snd y := h2
    have h3 := h1
    rw [hxZ, hyZ] at h3
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
    replace h4 : x.1.firstFull a = y.1.firstFull a := h4
    replace h5 : cod (x.1.firstFull a) x.1 = cod (y.1.firstFull a) y.1 := h5
    have h6 : stp (x.1.firstFull a) x.1 = stp (y.1.firstFull a) y.1 := by
      rw [← decode_cod hx.cset hx.life, ← decode_cod hy.cset hy.life, h5]
    have eW : x.1.W (x.1.firstFull a) = y.1.W (y.1.firstFull a) := by
      rw [← stp_W le_rfl x.1, h6, h4, stp_W le_rfl]
    have eI : x.1.inv (x.1.firstFull a) = y.1.inv (x.1.firstFull a) := by
      rw [← inv_stp le_rfl x.1, h6, h4, inv_stp le_rfl]
    have hd : points (dW (Z x)) = x.1.dom (x.1.firstFull a) := by rw [points_dW, hxZ]; exact dm_cod hx.cset hx.life _
    show unsg K (x.1.W _) _ = unsg K (y.1.W _) _
    rw [eW, ← h4]
    congr 1
    refine rechart_read hx.cset eI (chi K) fun ψ hψ => ?_
    refine eq_dt hu (V := x.1.dom (x.1.firstFull a)) (hd ▸ (dW (Z x)).isOpen) (fun i hi => ?_) hψ
    have h7 := congrFun h2 i
    have hi' : tsupport (dt hu (tst i) : ℂ → ℝ) ⊆ points (dW (Z y)) := by rw [← h1, hd]; exact hi
    unfold rdn at h7
    rw [ite_eq_left (show _ ⊆ points (dW (Z x)) by rw [hd]; exact hi), ite_eq_left hi'] at h7
    exact h7

end Law

end IGBlueprint.Lib.N51_1Fin

import IGBlueprint.Lib.N61_3FinMk
import IGBlueprint.Lib.N57_2FinInC

/-!
# Node 61.3: the radial path of the rest

`Rn b r`: what is used of a radial path `r` with the marks of the word `b`. `ae_rn`: it holds almost surely. `fuse_rest`: after the first full
fusion the driver is the driver of the branch of the root word, read from the field in the new disc (57.2, here for every word `Wd`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N51_1Fin (Tame Rcd sdr outU unsg cut_pack stop_full cut_gaps cut_offs out_law const_val meas_outU I_mem)
open IGBlueprint.Lib.N57_2Fin (rI fine_rI meas_rI Lnk meas_lnk Col fuse_root)
open IGBlueprint.Lib.N21_1Pair (decodeRadial)
open IGBlueprint.Lib.N24_2Fin (cod decode_cod stp_W stp_V wd_cod ae_pair)
open IGBlueprint.Lib.N36_2Fin.Rad (ds)
open IGBlueprint.Lib.N49_2Fin (rK)

variable {K : ℝ} {b : CircleWord} {r : Radial}

/-- The facts on the path with the marks of `b`. -/
structure Rn (b : CircleWord) (r : Radial) : Prop where
  whole : Whole r
  tame : Tame r
  mrk : ∀ i : b.Idx, Mk r.W (r.V i.val)
  gap : ∀ (i : b.Idx) t, r.gap b i t = r.V i.val t - r.W t
  W0 : r.W 0 = b.w
  V0 : ∀ i : b.Idx, r.V i.val 0 = b.v i
  gen : AllGen r.W
  fused : ∃ t, r.fullFusion b t

theorem Rn.cont (h : Rn b r) (i : b.Idx) : Continuous (r.gap b i) := by
  have : r.gap b i = fun t => r.V i.val t - r.W t := funext (h.gap i)
  rw [this]; exact (h.mrk i).cont.sub h.gen.cont

/-- The first full fusion is a full fusion. -/
theorem Rn.full (h : Rn b r) : r.allFused b (r.firstFull b) := by
  have hcl : IsClosed {t | r.allFused b t} := by
    have e : {t | r.allFused b t} = N51_1Fin.ffz b r ⁻¹' {0} := by ext t; exact N51_1Fin.ffz_zero.symm
    rw [e]
    exact isClosed_singleton.preimage ((continuous_finsetSum _ fun i _ => (h.cont i).abs).mul
      (continuous_finsetSum _ fun i _ => ((h.cont i).sub continuous_const).abs))
  exact hcl.csInf_mem (h.fused.imp fun _ => Or.inl) (OrderBot.bddBelow _)

theorem Rn.before (_h : Rn b r) {t : ℝ≥0} (ht : t < r.firstFull b) : ¬ r.allFused b t := fun h1 =>
  absurd (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | r.allFused b t} from h1)) (not_le.2 ht)

theorem Wd.legal (hb : Wd K b) : b.legal := by
  obtain ⟨ε, hε, hc⟩ := hb.cls
  exact N24_2Fin.legal_of_cls hε hc

/-- **The facts hold almost surely.** -/
theorem ae_rn (hK : narrow K) (hb : Wd K b) : ∀ᵐ r ∂radial K 0 b, Rn b r := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨ε, hε, hcl⟩ := hb.cls
  have hc : -2 < b.total := by rw [hb.tot]; linarith [hK.1]
  filter_upwards [N35_2Fin.ae_good (μ := 0) hK0 hε hcl, N35_4FinRad.ae_fine (μ := 0) hK0 hb.legal hc,
    N21_1Pair.ae_radialValidityEvent (μ := 0) hK0 hb.legal.1,
    N35_2Fin.ae_fuse' (μ := 0) hK0 hε hc (by rw [hb.tot]; linarith [hK.2]) hcl] with r h1 h2 h3 h4
  obtain ⟨hg, h0⟩ := h1
  have hT := N51_1Fin.Good.tame hg
  obtain ⟨B, -, -, hrun, hW⟩ := hg.run
  have gi : ∀ (k : b.Idx), r.gap b k = fun t => r.V k.val t - r.W t := fun k => funext fun t => by unfold Radial.gap; rw [hb.off, add_zero]
  refine ⟨⟨h2.life, h2.valid, h2.lim, h2.cont⟩, hT, fun k => ⟨hg.contV _, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩, fun k t => by rw [gi], congrArg CircleWord.w h0,
    fun k => ?_, N40_2Cor.allGen_of_event hg.life ⟨hg.contW, hg.contV⟩ h3, h4⟩
  · have := hrun.nc k t; rwa [gi] at this
  · have a1 := hrun.eq k t
    have a2 := hW t
    rw [← gi]
    have a3 : ∑ i, b.ρ i / 2 * cotInt (r.gap b i) t = (∑ i, b.ρ i * cotInt (r.gap b i) t) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [a3] at a1
    have a4 := congrFun (gi k) t
    have a5 := congrFun (gi k) 0
    linarith
  · have := (hrun.mem k t).1; rw [gi] at this; linarith
  · have := (hrun.mem k t).2; rw [gi] at this; linarith
  · have e := congrArg CircleWord.data h0
    have e1 := List.ofFn_injective (e.trans (List.ofFn_get b.data).symm)
    exact congrArg Prod.fst (congrFun e1 k)

/-- The facts under the disk kernel. -/
theorem ae_rn' (hK : narrow K) (hb : Wd K b) (C : ℝ) : ∀ᵐ x ∂diskK K 0 C b, Rn b x.1 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 := ((N35_2Fin.diskK_spec K 0 C hK0).2 _ hb.legal.1).1.1
  rw [zero_div] at h1
  exact ae_pair h1 (ae_rn hK hb)

/-- **The driver after the first full fusion.** -/
theorem fuse_rest (h35 : N36_2Fin.Open35_3) (hK : narrow K) (hb : Wd K b) (hne : b.data ≠ []) : ∀ᵐ x ∂diskK K 0 (rK K) b, ∀ t,
    x.1.W (x.1.firstFull b + t) - x.1.W (x.1.firstFull b) =
      (rI K (x.1.fusionSide b) (unsg K (x.1.W (x.1.firstFull b)) (x.1.rechart 0 (chi K) 0 (x.1.firstFull b) x.2))).W t - π := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨ε, hε, hcl⟩ := hb.cls
  have hc : -2 < b.total := by rw [hb.tot]; linarith [hK.1]
  have hg := N35_2Fin.ae_good (μ := 0 / Real.sqrt K) hK0 hε hcl
  have hrn : ∀ᵐ r ∂radial K (0 / Real.sqrt K) b, Rn b r := by rw [zero_div]; exact ae_rn hK hb
  obtain ⟨M, hM⟩ := N35_2Fin.exists_data (N35_2Fin.diskK_spec K 0 (rK K) hK0) hb.legal.1 (hg.mono fun r hr => hr.1.life)
  have hP := hM.prob
  have hstr : b.strength K = 0 := by
    unfold CircleWord.strength; rw [hb.tot, N36_2Fin.Rad.chi_eq hK0]
    have := (Real.sqrt_pos.2 hK0).ne'
    field_simp; ring
  obtain ⟨Z, hZ, hZe, -, hG⟩ := cut_pack hK0 hM hb.legal hstr (hg.mono fun _ h => h.1.life)
    (stop_full (hrn.mono fun r hr => ⟨hr.cont, hr.fused.imp fun _ => Or.inl⟩))
  have hg' := ae_pair hM.fst (hg.and hrn)
  have hC : Word.bare.diskConstant K Complex.I = rK K := by rw [const_val hK0 N1_3.ordered_bare I_mem]; unfold rK; ring
  have hA : MeasurableSet (Lnk K b ∩ {p : Rcd × DiskPair | rI K (sdr b p.1) (outU K p.2) ∈ Cset}) := by
    refine (meas_lnk hK0 b).inter ?_
    have e : {p : Rcd × DiskPair | rI K (sdr b p.1) (outU K p.2) ∈ Cset} =
        ⋃ s : Side, {p | sdr b p.1 = s} ∩ {p | rI K s (outU K p.2) ∈ Cset} := by
      ext p; simp only [mem_iUnion]
      exact ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨s, h1, h2⟩; have h1 : sdr b p.1 = s := h1; subst h1; exact h2⟩
    rw [e]
    have : Countable Side := ⟨⟨fun s => s.select 0 1, fun a b h => by cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))⟩⟩
    exact MeasurableSet.iUnion fun s => (((N51_1Fin.meas_sdr b).comp measurable_fst) (measurableSet_singleton s)).inter
      (((meas_rI hK0 s).comp ((meas_outU K).comp measurable_snd)) measurableSet_Cset)
  have key := N49_1Fin.giv_ae hG hZ (S := univ) MeasurableSet.univ hA (by
    filter_upwards [hg', hZe] with x h2 h3 _
    obtain ⟨⟨hgd, -⟩, hr⟩ := h2
    have ht := hr.tame
    have hcut := hgd.cut (x.1.firstFull b)
    have e1 : (decodeRadial (Z x).2).atCut b (Z x).1 = x.1.atCut b (x.1.firstFull b) := by rw [h3]; exact wd_cod ht.cset ht.life b _
    have e2 : ∀ i, (decodeRadial (Z x).2).gap b i (Z x).1 = x.1.gap b i (x.1.firstFull b) := fun i => by
      rw [h3, decode_cod ht.cset ht.life]
      unfold Radial.gap
      rw [stp_W le_rfl, stp_V le_rfl]
    set d := x.1.atCut b (x.1.firstFull b)
    have hgap : ∀ i, d.gap i = (sdr b (Z x)).select (2 * π) 0 := fun i => by
      refine cut_gaps hcut (fun i => ?_) i
      unfold sdr
      simp only [e2]
      rcases hr.full with h4 | h4
      · rw [ite_eq_left (show ∀ i, x.1.gap b i (x.1.firstFull b) = 0 from h4)]; exact h4 i
      · by_cases h5 : ∀ i, x.1.gap b i (x.1.firstFull b) = 0
        · rw [ite_eq_left h5]; exact h5 i
        · rw [ite_eq_right h5]; exact h4 i
    have hoff := cut_offs hcut hb.off
    have hc : Col K (sdr b (Z x)) d := ⟨hoff, by rw [hcut.sib.total_eq, hb.tot], hgap⟩
    let i : b.Idx := ⟨0, List.length_pos_of_ne_nil hne⟩
    have h1 := (N35_2Fin.diskK_spec K 0 (rK K) hK0).2 d hcut.ord
    have h2 : ∀ᵐ y ∂diskK K 0 (rK K) d, y.1.W 0 = d.w ∧ y.1 ∈ Cset := by
      refine ae_pair (p := fun r => r.W 0 = d.w ∧ r ∈ Cset) h1.1.1 ?_
      filter_upwards [N35_2Fin.ae_good (μ := 0 / Real.sqrt K) hK0 hε hcut, RepDisk.ae_cont (q := K) (μ := 0 / Real.sqrt K) hK0 hcut.ord]
        with r hr hr'
      exact ⟨congrArg CircleWord.w hr.2, hr'⟩
    have h5 : ∀ᵐ y ∂diskK K 0 (rK K) d, rI K (sdr b (Z x)) (outU K y) ∈ Cset := by
      have h6 := out_law hK0 N1_3.ordered_bare I_mem hcut hε hb.tot (sdr b (Z x)) hgap hoff
      rw [hC] at h6
      have h7 := fine_rI h35 hK (sdr b (Z x))
      rw [← h6] at h7
      exact (ae_of_ae_map (meas_outU K).aemeasurable h7).mono fun y hy => ⟨hy.cW, hy.cV⟩
    show ∀ᵐ y ∂diskK K 0 (rK K) ((decodeRadial (Z x).2).atCut b (Z x).1), (Z x, y) ∈ _
    rw [e1]
    filter_upwards [h2, fuse_root h35 hK hc (hcut.sib.lab i), h5] with y h5 h6 h8
    have e5 : outU K y = unsg K d.w y.2 := by unfold outU; rw [h5.1]
    refine ⟨⟨h5.2, fun h7 n => ?_⟩, h8⟩
    show y.1.W (ds n) - y.1.W 0 = (rI K (sdr b (Z x)) (outU K y)).W (ds n) - π
    have h7 : rI K (sdr b (Z x)) (outU K y) ∈ Cset := h7
    rw [e5] at h7 ⊢
    rw [h5.1]; exact h6 h7 _)
  filter_upwards [key, hg', hZe] with x h1 h2 h3 t
  obtain ⟨⟨h5, h6⟩, h4⟩ := h1 trivial
  have ht := h2.2.tame
  have e0 : sdr b (Z x) = x.1.fusionSide b := by rw [h3]; exact N51_1Fin.sdr_cod ht
  have e1 : outU K (x.1.rest (x.1.firstFull b), x.1.rechart 0 (chi K) 0 (x.1.firstFull b) x.2) =
      unsg K (x.1.W (x.1.firstFull b)) (x.1.rechart 0 (chi K) 0 (x.1.firstFull b) x.2) := by
    show unsg K (x.1.W (x.1.firstFull b + 0)) _ = _
    rw [add_zero]
  have h4 : rI K (sdr b (Z x)) (outU K (x.1.rest (x.1.firstFull b), x.1.rechart 0 (chi K) 0 (x.1.firstFull b) x.2)) ∈ Cset := h4
  have h7 : ∀ n, _ := h6 h4
  simp only [e0, e1] at h7 h4
  have h8 := congrFun (Continuous.ext_on (f := fun t => (x.1.rest (x.1.firstFull b)).W t - (x.1.rest (x.1.firstFull b)).W 0)
    (g := fun t => (rI K (x.1.fusionSide b) (unsg K (x.1.W (x.1.firstFull b)) (x.1.rechart 0 (chi K) 0 (x.1.firstFull b) x.2))).W t - π)
    (TopologicalSpace.denseRange_denseSeq ℝ≥0) (h5.1.sub continuous_const) (h4.1.sub continuous_const) (by rintro _ ⟨n, rfl⟩; exact h7 n)) t
  have h8 : x.1.W (x.1.firstFull b + t) - x.1.W (x.1.firstFull b + 0) = _ := h8
  rw [add_zero] at h8
  exact h8

end IGBlueprint.Lib.N61_3Fin

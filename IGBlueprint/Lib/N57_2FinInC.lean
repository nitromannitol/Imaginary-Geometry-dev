import IGBlueprint.Lib.N57_2FinInB
import IGBlueprint.Lib.N49_1FinMkv

/-!
# Node 57.2, `InRootStep`: the path after the full fusion

`avg_ae`: what holds for almost every unsigned field of each side holds for the unsigned field of the fusion (from `LawStep` of 51.1).
`fused_rest`: after the first full fusion the driver is the driver of the branch of the root word to `i`, read from the unsigned field, and turned.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin (RR JR FineR fineRStep law_root bk)
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N51_1Fin
open IGBlueprint.Lib.N21_1Pair (decodeRadial)
open IGBlueprint.Lib.N24_2Fin (cod decode_cod stp_W stp_V wd_cod ae_pair)
open IGBlueprint.Lib.N36_2Fin.Rad (ds)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- **From the law of the unsigned field to the fusion.** -/
theorem avg_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {R : Side → HField → Prop}
    (hR : ∀ s, ∀ᵐ h ∂s.rootLaw K, R s h) :
    ∀ᵐ g ∂w.field K, R (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u)) := by
  obtain ⟨Z, _, _, ζ, σ, D, hσ, G, hD, hd⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
  let E : Side → Set HField := fun s => toMeasurable (s.rootLaw K) {h | ¬R s h}
  have hE : ∀ s : Side, s.rootLaw K (E s) = 0 := fun s => by rw [measure_toMeasurable]; exact hR s
  have key : ∀ s : Side, ∀ᵐ g ∂w.field K, ¬(ζ g ∈ σ ⁻¹' {s} ∧ Fusion.unsigned (fusedAt K w g u) ∈ E s) := fun s => by
    have hA : MeasurableSet (σ ⁻¹' {s}) := hσ (measurableSet_singleton s)
    have h1 := G.2.2.2.2 (σ ⁻¹' {s}) (E s) hA (measurableSet_toMeasurable _ _)
    have h2 : ∫⁻ g in ζ ⁻¹' (σ ⁻¹' {s}), (σ (ζ g)).rootLaw K (E s) ∂w.field K = 0 := by
      have h3 : NullMeasurableSet (ζ ⁻¹' (σ ⁻¹' {s})) (w.field K) := G.1.nullMeasurableSet_preimage hA
      rw [← lintegral_zero (μ := (w.field K).restrict (ζ ⁻¹' (σ ⁻¹' {s})))]
      refine lintegral_congr_ae ((ae_restrict_iff'₀ h3).2 (ae_of_all _ fun g hg => ?_))
      have : σ (ζ g) = s := hg
      show (σ (ζ g)).rootLaw K (E s) = 0
      rw [this]; exact hE s
    rw [h2] at h1
    rw [ae_iff]; simpa only [not_not] using h1
  filter_upwards [hD, key .left, key .right] with g h1 h2 h3
  have e := (hd g h1).1
  by_contra hn
  have hm : Fusion.unsigned (fusedAt K w g u) ∈ E (Fusion.side (fusedAt K w g u)) := subset_toMeasurable _ _ hn
  rw [← e] at hm
  rcases hs : σ (ζ g) with _ | _
  · rw [hs] at hm; exact h2 ⟨hs, hm⟩
  · rw [hs] at hm; exact h3 ⟨hs, hm⟩

/-- The branch of the root word to `i`, read from the unsigned field. -/
def rI (K : ℝ) (s : Side) (h : HField) : Radial := RR K s Complex.I (rootSigned K 0 h)

theorem fine_rI (h35 : Open35_3) (hK : narrow K) (s : Side) : ∀ᵐ h ∂s.rootLaw K, FineR s Complex.I (rI K s h) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h2 := fineRStep h35 K s hK _ I_mem
  rw [← (law_root hK0 0).2] at h2
  exact ae_of_ae_map (law_root hK0 0).1 h2

theorem meas_rootSigned (K x : ℝ) : Measurable (rootSigned K x) := by
  have hB := N49_2Fin.rtc_bij x
  have harg : ContinuousOn Complex.arg (points hWin) := fun z hz =>
    (Complex.continuousAt_arg (Or.inr (show (0 : ℝ) < z.im from hz).ne')).continuousWithinAt
  have hg : ContinuousOn (fun z : ℂ => 2 * chi (dual K) * z.arg - period (dual K)) (points hWin) :=
    (continuousOn_const.mul harg).sub continuousOn_const
  exact meas_neg.comp (N9_5Fin.meas_pull hB hg)

theorem meas_rI (hK : 0 < K) (s : Side) : Measurable (rI K s) := (N49_2Fin.measurable_RR hK s I_mem).comp (meas_rootSigned K 0)

/-- The driver after the fusion is the turned driver of the branch. -/
def Lnk (K : ℝ) (a : CircleWord) : Set (Rcd × DiskPair) := {p | p.2.1 ∈ Cset ∧ (rI K (sdr a p.1) (outU K p.2) ∈ Cset →
  ∀ n, p.2.1.W (ds n) - p.2.1.W 0 = (rI K (sdr a p.1) (outU K p.2)).W (ds n) - π)}

theorem meas_lnk (hK : 0 < K) (a : CircleWord) : MeasurableSet (Lnk K a) := by
  have h1 : Measurable fun p : Rcd × DiskPair => p.2.1 := measurable_snd.fst
  have h2 : ∀ s, Measurable fun p : Rcd × DiskPair => rI K s (outU K p.2) := fun s =>
    (meas_rI hK s).comp ((meas_outU K).comp measurable_snd)
  have h3 : ∀ s, MeasurableSet {p : Rcd × DiskPair | sdr a p.1 = s} := fun s =>
    ((meas_sdr a).comp measurable_fst) (measurableSet_singleton s)
  have h4 : ∀ s, MeasurableSet {p : Rcd × DiskPair | ∀ n, p.2.1.W (ds n) - p.2.1.W 0 = (rI K s (outU K p.2)).W (ds n) - π} := fun s => by
    have e : {p : Rcd × DiskPair | ∀ n, p.2.1.W (ds n) - p.2.1.W 0 = (rI K s (outU K p.2)).W (ds n) - π} =
        ⋂ n, {p | p.2.1.W (ds n) - p.2.1.W 0 = (rI K s (outU K p.2)).W (ds n) - π} := by ext p; simp only [mem_iInter]; rfl
    rw [e]
    exact MeasurableSet.iInter fun n => measurableSet_eq_fun (((N35_2Fin.measurable_W _).comp h1).sub ((N35_2Fin.measurable_W _).comp h1))
      (((N35_2Fin.measurable_W _).comp (h2 s)).sub_const _)
  have h5 : ∀ s, MeasurableSet ({p : Rcd × DiskPair | sdr a p.1 = s} ∩ ((fun p => p.2.1) ⁻¹' Cset ∩ ({p | rI K s (outU K p.2) ∈ Cset}ᶜ ∪
      {p | ∀ n, p.2.1.W (ds n) - p.2.1.W 0 = (rI K s (outU K p.2)).W (ds n) - π}))) := fun s =>
    (h3 s).inter ((h1 measurableSet_Cset).inter (((h2 s) measurableSet_Cset).compl.union (h4 s)))
  have e : Lnk K a = ⋃ s : Side, {p : Rcd × DiskPair | sdr a p.1 = s} ∩ ((fun p => p.2.1) ⁻¹' Cset ∩ ({p | rI K s (outU K p.2) ∈ Cset}ᶜ ∪
      {p | ∀ n, p.2.1.W (ds n) - p.2.1.W 0 = (rI K s (outU K p.2)).W (ds n) - π})) := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨a1, a2⟩; exact ⟨_, rfl, a1, imp_iff_not_or.1 a2⟩
    · rintro ⟨s, rfl, a1, a2⟩; exact ⟨a1, imp_iff_not_or.2 a2⟩
  rw [e]
  have : Countable Side := ⟨⟨fun s => s.select 0 1, fun a b h => by cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))⟩⟩
  exact MeasurableSet.iUnion h5

/-- **The driver after the first full fusion.** -/
theorem fused_rest (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    let r' := rI K (Fusion.side d) (Fusion.unsigned d)
    FineR (Fusion.side d) Complex.I r' ∧ ∀ t, (Fusion.r d).W (Fusion.time d + t) - Fusion.W d = r'.W t - π := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨ε, M, h⟩ := ctx hK hw hu
  set a := w.circular K u with ha
  set L := diskK K 0 (w.diskConstant K u) a with hL
  have hP := h.data.prob
  obtain ⟨Z, hZ, hZe, -, hG⟩ := cut_pack h.pos h.data h.legal h.strength h.life h.stop
  have hg := h.pair
  have hC : w.diskConstant K u = N49_2Fin.rK K := by rw [const_val hK0 hw.1.1 hu]; unfold N49_2Fin.rK; ring
  have key := N49_1Fin.giv_ae hG hZ (S := univ) MeasurableSet.univ (meas_lnk hK0 a) (by
    filter_upwards [hg, hZe] with x h2 h3 _
    obtain ⟨ht, hr, hgd⟩ := h2
    have hcut := hgd.cut (x.1.firstFull a)
    have e1 : (decodeRadial (Z x).2).atCut a (Z x).1 = x.1.atCut a (x.1.firstFull a) := by rw [h3]; exact wd_cod ht.cset ht.life a _
    have e2 : ∀ i, (decodeRadial (Z x).2).gap a i (Z x).1 = x.1.gap a i (x.1.firstFull a) := fun i => by
      rw [h3, decode_cod ht.cset ht.life]
      unfold Radial.gap
      rw [stp_W le_rfl, stp_V le_rfl]
    set d := x.1.atCut a (x.1.firstFull a)
    have hc : Col K (sdr a (Z x)) d := by
      refine ⟨cut_offs hcut h.off, by rw [hcut.sib.total_eq, h.total], fun i => cut_gaps hcut (fun i => ?_) i⟩
      unfold sdr
      simp only [e2]
      rcases full_at hr with h4 | h4
      · rw [ite_eq_left (show ∀ i, x.1.gap a i (x.1.firstFull a) = 0 from h4)]; exact h4 i
      · by_cases h5 : ∀ i, x.1.gap a i (x.1.firstFull a) = 0
        · rw [ite_eq_left h5]; exact h5 i
        · rw [ite_eq_right h5]; exact h4 i
    obtain ⟨i, -⟩ := hr.marks
    have h1 := (N35_2Fin.diskK_spec K 0 (w.diskConstant K u) hK0).2 d hcut.ord
    have h2 : ∀ᵐ y ∂diskK K 0 (w.diskConstant K u) d, y.1.W 0 = d.w ∧ y.1 ∈ Cset := by
      refine ae_pair (p := fun r => r.W 0 = d.w ∧ r ∈ Cset) h1.1.1 ?_
      filter_upwards [N35_2Fin.ae_good (μ := 0 / Real.sqrt K) hK0 h.eps hcut, RepDisk.ae_cont (q := K) (μ := 0 / Real.sqrt K) hK0 hcut.ord]
        with r hr hr'
      exact ⟨congrArg CircleWord.w hr.2, hr'⟩
    show ∀ᵐ y ∂diskK K 0 (w.diskConstant K u) ((decodeRadial (Z x).2).atCut a (Z x).1), (Z x, y) ∈ Lnk K a
    rw [e1]
    have h4 := fuse_root h35 hK hc (hcut.sib.lab i)
    rw [← hC] at h4
    filter_upwards [h2, h4] with y h5 h6
    have e5 : outU K y = unsg K d.w y.2 := by unfold outU; rw [h5.1]
    refine ⟨h5.2, fun h7 n => ?_⟩
    show y.1.W (ds n) - y.1.W 0 = (rI K (sdr a (Z x)) (outU K y)).W (ds n) - π
    have h7 : rI K (sdr a (Z x)) (outU K y) ∈ Cset := h7
    rw [e5] at h7 ⊢
    rw [h5.1]; exact h6 h7 _)
  obtain ⟨hm, hl⟩ := pr_law h35 hK hw hu
  rw [← ha] at hl
  rw [← hl] at key hg hZe
  filter_upwards [ae_of_ae_map hm key, ae_of_ae_map hm hg, ae_of_ae_map hm hZe, avg_ae h35 hK hw hu (fun s => fine_rI h35 hK s)] with g h1 h2 h3 h4
  obtain ⟨h5, h6⟩ := h1 trivial
  refine ⟨h4, fun t => ?_⟩
  have e0 : sdr a (Z (pr K w u g)) = Fusion.side (fusedAt K w g u) := by rw [h3]; exact sdr_cod h2.1
  have e1 : outU K ((pr K w u g).1.rest ((pr K w u g).1.firstFull a), (pr K w u g).1.rechart 0 (chi K) 0 ((pr K w u g).1.firstFull a) (pr K w u g).2) =
      Fusion.unsigned (fusedAt K w g u) := by
    show unsg K ((pr K w u g).1.W ((pr K w u g).1.firstFull a + 0)) _ = _
    rw [add_zero, unsigned_eq]; rfl
  have h6 := fun h n => h6 h n
  simp only [e0, e1] at h6
  have h7 := h6 ⟨h4.cW, h4.cV⟩
  have h8 := congrFun (Continuous.ext_on (f := fun t => ((pr K w u g).1.rest ((pr K w u g).1.firstFull a)).W t -
      ((pr K w u g).1.rest ((pr K w u g).1.firstFull a)).W 0) (g := fun t => (rI K (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u))).W t - π)
    (TopologicalSpace.denseRange_denseSeq ℝ≥0) (h5.1.sub continuous_const) (h4.cW.sub continuous_const) (by rintro _ ⟨n, rfl⟩; exact h7 n)) t
  have h8 : (pr K w u g).1.W ((pr K w u g).1.firstFull a + t) - (pr K w u g).1.W ((pr K w u g).1.firstFull a + 0) = _ := h8
  rw [add_zero] at h8
  exact h8

end IGBlueprint.Lib.N57_2Fin

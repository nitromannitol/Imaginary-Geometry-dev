import IGBlueprint.Lib.JointDiskSpec
import IGBlueprint.Lib.N51_1FinLst
import IGBlueprint.Lib.N51_1FinFrA
import IGBlueprint.Lib.N24_2FinClass

/-!
# Node 51.1, `FarStep`: the marks and the restart

`gap_uniq`: two gaps with the same driver and the same start are equal. `path_eq`: two radial paths of a word with the same domains up to
`S` have the same driver and the same marks up to `S`. `restart`: at a stop the rest of the path is the function `jointDisk` of the word of
the cut and of the field in the new disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1Pair (decodeRadial)
open IGBlueprint.Lib.N24_2Fin (cod wd_cod)
open IGBlueprint.Lib.N35_2Fin (Good Cls)
open IGBlueprint.Lib.N49_1Fin (zero_of_ac)
open IGBlueprint.Lib.GapPath (antitoneOn_cot_half')

variable {K C ε q μ : ℝ} {a : CircleWord} {M : Radial → ℝ≥0 → DiskField}

theorem gap_uniq {X X' : Angle} {t : ℝ≥0} (hX : Continuous X) (hX' : Continuous X') (h : noCollisionTime X t) (h' : noCollisionTime X' t)
    (e : ∀ s ≤ t, X s - X' s = cotInt X s - cotInt X' s) : X t = X' t := by
  have i1 := GapContraction.intervalIntegrable_cot hX h
  have i2 := GapContraction.intervalIntegrable_cot hX' h'
  have a1 := i1.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := (0:ℝ)) (b := t))
  have a2 := i2.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := (0:ℝ)) (b := t))
  have e' : ∀ x ∈ Icc (0:ℝ) t, (∫ u in (0:ℝ)..x, Real.cot (X u.toNNReal / 2)) - (∫ u in (0:ℝ)..x, Real.cot (X' u.toNNReal / 2)) =
      X x.toNNReal - X' x.toNNReal := fun x hx => by
    have := e x.toNNReal (by rw [Real.toNNReal_le_iff_le_coe]; exact hx.2)
    unfold cotInt at this
    rw [Real.coe_toNNReal x hx.1] at this
    exact this.symm
  have hu1 : uIcc 0 (t:ℝ) = Icc 0 (t:ℝ) := uIcc_of_le t.coe_nonneg
  have key := zero_of_ac (d := fun x => Real.cot (X x.toNNReal / 2) - Real.cot (X' x.toNNReal / 2)) t.coe_nonneg (a1.sub a2) (by simp) (by
    have d1 : ∀ᵐ x ∂volume.restrict (Icc 0 (t:ℝ)), HasDerivAt (fun x => ∫ u in (0:ℝ)..x, Real.cot (X u.toNNReal / 2)) (Real.cot (X x.toNNReal / 2)) x := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [i1.ae_hasDerivAt_integral] with x h5 hx
      exact h5 (by rwa [hu1]) 0 (by simp)
    have d2 : ∀ᵐ x ∂volume.restrict (Icc 0 (t:ℝ)), HasDerivAt (fun x => ∫ u in (0:ℝ)..x, Real.cot (X' u.toNNReal / 2)) (Real.cot (X' x.toNNReal / 2)) x := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [i2.ae_hasDerivAt_integral] with x h5 hx
      exact h5 (by rwa [hu1]) 0 (by simp)
    filter_upwards [d1, d2, h.1, h'.1, ae_restrict_mem measurableSet_Icc] with x b1 b2 b3 b4 hx
    refine ⟨b1.sub b2, ?_⟩
    show _ * ((∫ u in (0:ℝ)..x, Real.cot (X u.toNNReal / 2)) - (∫ u in (0:ℝ)..x, Real.cot (X' u.toNNReal / 2))) ≤ 0
    rw [e' x hx]
    rcases le_total (X x.toNNReal) (X' x.toNNReal) with h7 | h7
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (antitoneOn_cot_half' b3 b4 h7)) (by linarith)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (antitoneOn_cot_half' b4 b3 h7)) (by linarith))
  have h1 := e' t ⟨t.coe_nonneg, le_rfl⟩
  rw [Real.toNNReal_coe] at h1
  have h2 : (∫ u in (0:ℝ)..t, Real.cot (X u.toNNReal / 2)) - (∫ u in (0:ℝ)..t, Real.cot (X' u.toNNReal / 2)) = 0 := key
  rw [h2] at h1
  linarith

/-- The gap and the driver. -/
theorem Good.force {r : Radial} (h : Good a ε q μ r) (i : a.Idx) (t : ℝ≥0) :
    r.gap a i t + r.W t = r.gap a i 0 + r.W 0 + cotInt (r.gap a i) t := by
  obtain ⟨B, -, -, hr, hW⟩ := h.run
  have h1 := hr.eq i t
  have h2 : ∑ j, a.ρ j / 2 * cotInt (r.gap a j) t = (∑ j : a.Idx, a.ρ j * cotInt (r.gap a j) t) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hW t, h2]; ring

theorem Good.nc {r : Radial} (h : Good a ε q μ r) (i : a.Idx) (t : ℝ≥0) : noCollisionTime (r.gap a i) t := by
  obtain ⟨B, -, -, hr, -⟩ := h.run
  exact hr.nc i t

theorem Good.cg {r : Radial} (h : Good a ε q μ r) (i : a.Idx) : Continuous (r.gap a i) := by
  obtain ⟨B, -, -, hr, -⟩ := h.run
  exact hr.cont i

/-- **The driver determines the marks.** -/
theorem marks_eq {r r' : Radial} (h : Good a ε q μ r) (h' : Good a ε q μ r') (h0 : r.atCut a 0 = r'.atCut a 0) {S : ℝ≥0}
    (hW : ∀ t ≤ S, r.W t = r'.W t) {t : ℝ≥0} (ht : t ≤ S) (i : ℕ) : r.V i t = r'.V i t := by
  by_cases hi : i < a.data.length
  · let j : a.Idx := ⟨i, hi⟩
    have g0 : r.V i 0 = r'.V i 0 := by
      have h1 := congrArg CircleWord.data h0
      have h2 := congrFun (List.ofFn_injective h1) j
      exact congrArg Prod.fst h2
    have e0 : r.gap a j 0 = r'.gap a j 0 := by
      show r.V i 0 + _ - r.W 0 = r'.V i 0 + _ - r'.W 0
      rw [g0, hW 0 zero_le]
    have key : r.gap a j t = r'.gap a j t := gap_uniq (Good.cg h j) (Good.cg h' j) (Good.nc h j t) (Good.nc h' j t) fun s hs => by
      have h1 := Good.force h j s
      have h2 := Good.force h' j s
      have h3 := hW s (hs.trans ht)
      have h4 := hW 0 zero_le
      linarith
    have h5 : r.V i t + a.offset j - r.W t = r'.V i t + a.offset j - r'.W t := key
    rw [hW t ht] at h5
    linarith
  · rw [h.zero i (not_lt.1 hi), h'.zero i (not_lt.1 hi)]

/-- **The domains determine the path.** -/
theorem path_eq {r r' : Radial} (h : Good a ε q μ r) (h' : Good a ε q μ r') (h0 : r.atCut a 0 = r'.atCut a 0) {S : ℝ≥0}
    (hd : ∀ t < S, r.dom t = r'.dom t) {t : ℝ≥0} (ht : t ≤ S) : r.W t = r'.W t ∧ ∀ i, r.V i t = r'.V i t := by
  have w0 : r.W 0 = r'.W 0 := congrArg CircleWord.w h0
  have h1 : ∀ t < S, r.W t = r'.W t := fun t ht => N49_1Fin.drv_eq h.contW h'.contW w0 (T := t) (fun s hs => hd s (hs.trans_lt ht)) le_rfl
  have hW : ∀ t ≤ S, r.W t = r'.W t := fun t ht => by
    rcases ht.lt_or_eq with h2 | rfl
    · exact h1 t h2
    · rcases eq_or_ne t 0 with rfl | h3
      · exact w0
      · have h4 : t ∈ closure (Iio t) := by rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h3⟩]; exact mem_Iic.2 le_rfl
        exact closure_minimal (fun s hs => h1 s hs) (isClosed_eq h.contW h'.contW) h4
  exact ⟨hW t ht, marks_eq h h' h0 hW ht⟩

/-- **The restart of the path at a stop.** -/
theorem restart (h : Ctx K C a ε M) {τ : Radial → ℝ≥0} (hτ : RecordStop (radial K (0 / Real.sqrt K) a) Radial.past τ) :
    ∀ᵐ x ∂diskK K 0 C a, ∀ s : ℚ≥0,
      let R := jointDisk K 0 ((C, x.1.atCut a (τ x.1)), x.1.rechart 0 (chi K) 0 (τ x.1) x.2)
      (x.1.rest (τ x.1)).W s = R.W s ∧ ∀ i, (x.1.rest (τ x.1)).V i s = R.V i s := by
  have hP := h.data.prob
  obtain ⟨Z, hZ, hZe, -, hG⟩ := cut_pack h.pos h.data h.legal h.strength h.life hτ
  obtain ⟨hJ, hv⟩ := jointDisk_spec (b := 0) h.pos
  let R : Rcd × DiskPair → Radial := fun p => jointDisk K 0 ((C, (decodeRadial p.1.2).atCut a p.1.1), p.2.2)
  have hw : Measurable fun p : Rcd × DiskPair => (decodeRadial p.1.2).atCut a p.1.1 :=
    (N21_1Pair.measurable_cutWord_eval a).comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
  have hR : Measurable R := hJ.comp ((measurable_const.prodMk hw).prodMk (measurable_snd.comp measurable_snd))
  have mW : ∀ s : ℝ≥0, Measurable fun r : Radial => r.W s := N35_2Fin.measurable_W
  have mV : ∀ (i : ℕ) (s : ℝ≥0), Measurable fun r : Radial => r.V i s := fun i s =>
    (measurable_pi_apply s).comp ((measurable_pi_apply i).comp N20_1Z.measurable_V)
  have hy : Measurable fun p : Rcd × DiskPair => p.2.1 := measurable_fst.comp measurable_snd
  let E : Set (Rcd × DiskPair) := {p | ∀ s : ℚ≥0, p.2.1.W s = (R p).W s ∧ ∀ i, p.2.1.V i s = (R p).V i s}
  have hE : MeasurableSet E := by
    have : E = ⋂ s : ℚ≥0, {p | p.2.1.W s = (R p).W s} ∩ ⋂ i, {p | p.2.1.V i s = (R p).V i s} := by
      ext p; simp only [E, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    rw [this]
    exact MeasurableSet.iInter fun s => (measurableSet_eq_fun ((mW s).comp hy) ((mW s).comp hR)).inter
      (MeasurableSet.iInter fun i => measurableSet_eq_fun ((mV i s).comp hy) ((mV i s).comp hR))
  have hN : Nonempty DiskPair := ⟨(default, 0)⟩
  have hleg : ∀ᵐ z ∂(diskK K 0 C a).map Z, ((decodeRadial z.2).atCut a z.1).legal := by
    refine N22_1Fin.ae_map_of_ae' hZ (IGBlueprint.Lib.N24_2Fin.stdAe_pair (h.pair.mono fun x hx => hx.1.cset)) (N24_2Fin.stdAe_std _) ?_
    filter_upwards [h.pair, hZe] with x h1 h2
    rw [h2]
    have h3 : (decodeRadial (cod (τ x.1) x.1)).atCut a (τ x.1) = x.1.atCut a (τ x.1) := wd_cod h1.1.cset h1.1.life a _
    show ((decodeRadial (cod (τ x.1) x.1)).atCut a (τ x.1)).legal
    rw [h3]
    exact N24_2Fin.legal_of_cls h.eps (h1.2.2.cut _)
  have key := N1_1.ae_of_given hG hE (by
    filter_upwards [hleg] with z hz
    filter_upwards [(hv C _ hz).2] with y hy s
    show y.1.W s = (jointDisk K 0 ((C, (decodeRadial z.2).atCut a z.1), y.2)).W s ∧ ∀ i, y.1.V i s = (jointDisk K 0 ((C, (decodeRadial z.2).atCut a z.1), y.2)).V i s
    rw [hy]
    exact ⟨rfl, fun _ => rfl⟩)
  filter_upwards [key, hZe, h.pair] with x h1 h2 h3 s
  have h4 := h1 s
  have h5 : (decodeRadial (Z x).2).atCut a (Z x).1 = x.1.atCut a (τ x.1) := by rw [h2]; exact wd_cod h3.1.cset h3.1.life a _
  simp only [R] at h4
  rw [h5] at h4
  exact h4

end IGBlueprint.Lib.N51_1Fin

import IGBlueprint.Lib.N40_2CorWord
import IGBlueprint.Lib.N24_2FinCut
import IGBlueprint.Lib.N23_1FinExclude
import IGBlueprint.Lib.N15_3Good
import IGBlueprint.Lib.RepDisk
import IGBlueprint.Lib.N24_1Fin

/-!
# Node 40.2, corrected form: the contact rule on a short window after the start

`ae_short`: for a strict word, on every short window after the start on which the driver moves little,
the lifted radial tip is simple and its contacts lie strictly beyond the source. The proof reads the
chord of the opened word (`ae_contact`) through the opening graph of node 24.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_2Cor

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.SW IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin

variable {o : Opening} {q : ℝ} {j : ℕ} {r : Radial}

/-! ### The property of the opened path -/

/-- The compact pieces of the line which the opened path must miss. -/
def Bad (o : Opening) (i : o.a.Idx) (n : ℕ) : Set ℝ :=
  if Rt o i then Icc (-1) (-(1/((n : ℝ)+1))) ∪ Icc (1/((n : ℝ)+1)) (o.location i)
  else Icc (1/((n : ℝ)+1)) 1 ∪ Icc (o.location i) (-(1/((n : ℝ)+1)))

theorem isCompact_bad (o : Opening) (i : o.a.Idx) (n : ℕ) : IsCompact (Bad o i n) := by
  unfold Bad
  split_ifs <;> exact isCompact_Icc.union isCompact_Icc

/-- Simple paths which miss the bad pieces. -/
def Fine (o : Opening) (i : o.a.Idx) : Set Curve :=
  {c | c.Simple} ∩ ⋂ n : ℕ, {c | Disjoint c.trace (realPt '' Bad o i n)}

theorem measurableSet_fine (o : Opening) (i : o.a.Idx) : MeasurableSet (Fine o i) :=
  N4_5I.measurableSet_simple.inter (MeasurableSet.iInter fun n =>
    N15_3P.measurableSet_disjoint ((isCompact_bad o i n).image N8_1Fin.continuous_realPt))

theorem Fine.pos {i : o.a.Idx} {c : Curve} (h : c ∈ Fine o i) {x : ℝ} (hx : realPt x ∈ c.trace)
    (h0 : 0 < x) (h1 : x ≤ 1) : Rt o i ∧ o.location i < x := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
  have hd := Set.disjoint_left.1 (mem_iInter.1 h.2 n) hx
  by_cases hi : Rt o i
  · refine ⟨hi, not_le.1 fun hle => hd ⟨x, ?_, rfl⟩⟩
    simp only [Bad, hi, ite_true]
    exact Or.inr ⟨hn.le, hle⟩
  · refine absurd ⟨x, ?_, rfl⟩ hd
    simp only [Bad, hi, ite_false]
    exact Or.inl ⟨hn.le, h1⟩

theorem Fine.neg {i : o.a.Idx} {c : Curve} (h : c ∈ Fine o i) {x : ℝ} (hx : realPt x ∈ c.trace)
    (h0 : x < 0) (h1 : -1 ≤ x) : ¬ Rt o i ∧ x < o.location i := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 h0)
  have hd := Set.disjoint_left.1 (mem_iInter.1 h.2 n) hx
  by_cases hi : Rt o i
  · refine absurd ⟨x, ?_, rfl⟩ hd
    simp only [Bad, hi, ite_true]
    exact Or.inl ⟨h1, by linarith⟩
  · refine ⟨hi, not_le.1 fun hle => hd ⟨x, ?_, rfl⟩⟩
    simp only [Bad, hi, ite_false]
    exact Or.inr ⟨hle, by linarith⟩

/-- Almost every opened path is fine. -/
theorem ae_fine (hq : ordinary q) (ho : o.valid) (h : Strict q j o.a) (μ : ℝ) :
    ∀ᵐ r ∂radial q μ o.a, o.cut r ∈ Fine o ⟨j, h.lt⟩ := by
  have g := geo_of_valid ho
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq.1
  set b := μ * Real.sqrt q with hb
  have hμ : b / Real.sqrt q = μ := by rw [hb]; field_simp
  set J := diskK q b 0 o.a with hJ
  have hK := RepDisk.diskKernels_diskK (b := b) (C := 0) hq.1
  have hfst : J.map Prod.fst = radial q μ o.a := by rw [← hμ]; exact (hK.2 _ h.ord).1.1
  have hpJ : IsProbabilityMeasure J := hK.1.2 _ h.ord
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ho.1
  have hrg := ae_rg (μ := μ) hq.1 hε hcl
  obtain ⟨A⟩ := exists_gset (q := q) (μ := μ) (o := o) (J := J) (by
    rw [hfst]
    filter_upwards [hrg] with r hr
    exact ⟨hr.reg rfl, hr.gp.sol⟩)
  obtain ⟨c, hcm, hc⟩ := exists_cutM A g
  obtain ⟨-, hequ, -⟩ := (N24_1Fin.n24_1_of.2 q b 0 o hq.1 ho).1
  have hLm : Measurable (o.localField q b 0) := by
    have : o.localField q b 0 = fun h => restrictField (hCap (2 * o.R)) (XF g q b 0 h) :=
      funext (localField_eq ho q b 0)
    rw [this]
    exact (N2_3R.measurable_restrictField (N24_1Fin.hCap_le _)).comp (measurable_XF _ q b 0)
  have hΦ : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q b 0 x.2)) J := by
    refine ⟨fun x => (c x.1, o.localField q b 0 x.2),
      (hcm.comp measurable_fst).prodMk (hLm.comp measurable_snd), ?_⟩
    filter_upwards [A.ae] with x hx
    rw [hc _ hx]
  have hl := word_legal g h
  -- the chordal side
  have h1 : ∀ᵐ x ∂paired q o.word, x.1.through (outerCircle o.R) ∈ Fine o ⟨j, h.lt⟩ := by
    have h2 := ae_contact hq g h
    have hm := N15_6.paired_fst hq.1 hl.1
    rw [← hm] at h2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with x ⟨h3, h4, h5, h6⟩
    have hsub : (x.1.through (outerCircle o.R)).trace ⊆ x.1.trace := by
      refine (N37_3.trace_through_subset _ _).trans (image_mono fun t ht => ?_)
      exact ⟨ht.1, ht.2.trans (N37_3.firstTime_mem _ _).2⟩
    have hpos : 0 < x.1.firstTime (outerCircle o.R) := by
      have hcl := isClosed_outer o.R
      have hT := N37_3.firstTime_mem x.1 (outerCircle o.R)
      refine lt_of_le_of_ne hT.1 fun h0 => ?_
      have hmem : x.1.run 0 ∈ outerCircle o.R := by
        have hcont : ContinuousOn x.1.run unitInterval := N1_2.continuousOn_run x.1
        have hS : IsClosed {t ∈ unitInterval | x.1.run t ∈ outerCircle o.R} :=
          hcont.preimage_isClosed_of_isClosed isClosed_Icc hcl
        have hins : IsClosed (insert (1 : ℝ) {t ∈ unitInterval | x.1.run t ∈ outerCircle o.R}) :=
          by rw [insert_eq]; exact isClosed_singleton.union hS
        have := hins.csInf_mem (insert_nonempty _ _) (N37_3.firstTime_bdd _ _)
        rcases this with h7 | h7
        · have : x.1.firstTime (outerCircle o.R) = 1 := h7
          rw [← h0] at this; norm_num at this
        · have h8 : x.1.run (x.1.firstTime (outerCircle o.R)) ∈ outerCircle o.R := h7.2
          rwa [← h0] at h8
      have : x.1.run 0 = pt 0 := by
        have : x.1.run 0 = realPt 0 := h4
        rw [this]; simp [realPt]
      rw [this, pt_mem_outer, norm_zero] at hmem
      linarith [g.R_pos]
    refine ⟨N4_5B.simple_part h3 le_rfl hpos (N37_3.firstTime_mem _ _).2, mem_iInter.2 fun n => ?_⟩
    refine Set.disjoint_left.2 ?_
    rintro _ hp ⟨y, hy, rfl⟩
    have hy' : y ∈ x.1.realTrace := hsub hp
    have hn : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
    by_cases hi : Rt o ⟨j, h.lt⟩
    · simp only [Bad, hi, ite_true] at hy
      rcases hy with hy | hy
      · exact (h6 y hy' (by linarith [hy.2])).1 hi
      · exact absurd (h5 y hy' (by linarith [hy.1])).2 (not_lt.2 hy.2)
    · simp only [Bad, hi, ite_false] at hy
      rcases hy with hy | hy
      · exact hi (h5 y hy' (by linarith [hy.1])).1
      · exact absurd (h6 y hy' (by linarith [hy.2])).2 (not_lt.2 hy.1)
  have h2 : ∀ᵐ y ∂o.reference q, y.1 ∈ Fine o ⟨j, h.lt⟩ := by
    refine (ae_map_iff ?_ (measurable_fst (measurableSet_fine o _))).2 h1
    exact (((N6_1C.measurable_through (isClosed_outer o.R)).comp measurable_fst).prodMk
      ((N2_3R.measurable_restrictField (N24_1Fin.hCap_le _)).comp measurable_snd)).aemeasurable
  have h3 : ∀ᵐ x ∂J, o.cut x.1 ∈ Fine o ⟨j, h.lt⟩ := ae_of_ae_map hΦ (hequ.1.ae_le h2)
  rw [← hfst]
  have h4 : ∀ᵐ x ∂J, c x.1 ∈ Fine o ⟨j, h.lt⟩ := by
    filter_upwards [h3, A.ae] with x hx hxA
    rwa [hc _ hxA]
  have h5 := (ae_map_iff (p := fun r => c r ∈ Fine o ⟨j, h.lt⟩) measurable_fst.aemeasurable
    (hcm (measurableSet_fine o _))).2 h4
  have h6 := (ae_map_iff (p := fun r => r ∈ A.G) measurable_fst.aemeasurable A.meas).2 A.ae
  filter_upwards [h5, h6] with r h7 h8
  rwa [hc _ h8] at h7

/-! ### Back to the radial path -/

/-- The opened path is simple in its own clock. -/
theorem tip_injOn (hr : Reg o r) (g : Geo o) (hs : (o.cut r).Simple) :
    InjOn (radialTip r.W) (Iic (o.time r)) := by
  have ht0 : 0 < o.time r := (hr.exit_spec g.z_big g.R_pos).1
  have hne := (hr.exit_spec g.z_big g.R_pos).2.2.2
  have hm : matchCost (rawCut hr g) (o.cut r).rep = 0 := N24_5.matchCost_zero_of_eq (by
    rw [← cut_eq, N1_2.ofRaw_rep (N4_3Rep.hasRep _)])
  have key : ∀ s ≤ o.time r, ∃ v : unitInterval,
      (o.cut r).rep v = pt (o.inv (radialTip r.W s)) ∧
      (fun z => pt (o.inv z)) '' (radialTip r.W '' Icc 0 s) = (o.cut r).rep '' Iic v := by
    intro s hs
    have hu : s / o.time r ≤ 1 := (div_le_one₀ ht0).2 hs
    let u : unitInterval := ⟨((s / o.time r : ℝ≥0) : ℝ), NNReal.coe_nonneg _, by exact_mod_cast hu⟩
    obtain ⟨v, h1, h2⟩ := N24_5.exists_match hm u
    have e : o.time r * ((u : ℝ).toNNReal) = s := by
      show o.time r * (((s / o.time r : ℝ≥0) : ℝ).toNNReal) = s
      rw [Real.toNNReal_coe, mul_div_cancel₀ _ ht0.ne']
    refine ⟨v, ?_, ?_⟩
    · rw [h1]
      show pt (o.inv (radialTip r.W ((o.time r : ℝ) * u).toNNReal)) = _
      rw [Real.toNNReal_mul (o.time r).coe_nonneg, Real.toNNReal_coe, e]
    · rw [← h2, image_rawCut, e]
  intro s hsT t htT he
  obtain ⟨v, hv1, hv2⟩ := key s hsT
  obtain ⟨w, hw1, hw2⟩ := key t htT
  have hvw : v = w := by
    have h1 : (o.cut r).run v = (o.cut r).run w := by
      unfold Curve.run
      rw [dite_eq_left v.2, dite_eq_left w.2]
      show (o.cut r).rep v = (o.cut r).rep w
      rw [hv1, hw1, he]
    exact Subtype.ext (hs v.2 w.2 h1)
  have himg : radialTip r.W '' Icc 0 s = radialTip r.W '' Icc 0 t := by
    refine tips_of_image g ?_ ?_ (hv2.trans (by rw [hvw]; exact hw2.symm))
    · rintro _ ⟨x, hx, rfl⟩; exact hne x (hx.2.trans hsT)
    · rintro _ ⟨x, hx, rfl⟩; exact hne x (hx.2.trans htT)
  exact (maps_eq hr.cont hr.cont (hr.gen s) (hr.gen t) himg).1

/-- The chart position of the angle `x` from the start. -/
def place (o : Opening) (x : ℝ) : ℝ := o.z.im * Real.cot ((o.pivot - x) / 2) + o.z.re

theorem place_lt (hz : 0 < o.z.im) {x y : ℝ} (hxy : x < y) (hy : y < o.pivot)
    (hx : o.pivot - 2 * π < x) : place o x < place o y := by
  have := cot_lt (x := (o.pivot - y) / 2) (y := (o.pivot - x) / 2) (by linarith) (by linarith)
    (by linarith)
  unfold place
  linarith [mul_lt_mul_of_pos_left this hz]

theorem place_turn (x : ℝ) : place o (x - 2 * π) = place o x := by
  unfold place
  rw [show (o.pivot - (x - 2 * π)) / 2 = (o.pivot - x) / 2 + (1 : ℤ) * π by push_cast; ring,
    WinDet.cot_add_int_mul_pi]

theorem place_zero (g : Geo o) : place o 0 = 0 := by
  unfold place
  rw [sub_zero, re_eq o g.z_pos]
  ring

theorem inv_cis (g : Geo o) {x : ℝ} (hx : o.pivot - 2 * π < x) (hx' : x < o.pivot) :
    o.inv (cis (o.a.w + x)) = place o x := by
  have hs : Real.sin ((th0 o - (o.a.w + x)) / 2) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne' <;> unfold th0 <;> linarith
  have hp : cis (o.a.w + x) ≠ o.poleImage := by
    intro h
    rw [← (pivot_spec o g.z_pos).2] at h
    have h1 := cay_cis hs
    have h2 := one_sub_cis_ne hs
    apply h2
    have h3 : cis (th0 o - (o.a.w + x)) * cis (o.a.w + x) = 1 * cis (o.a.w + x) := by
      rw [one_mul]
      conv_rhs => rw [h]
      unfold cis
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_right_cancel₀ (cis_ne_zero _) h3, sub_self]
  rw [inv_eq o hp, mob_eq, ← (pivot_spec o g.z_pos).2, cay_cis hs]
  unfold place th0
  rw [show o.a.w + o.pivot - (o.a.w + x) = o.pivot - x by ring]
  push_cast; ring

/-- In a standard opening the pole stays away from the start. -/
theorem pivot_far (h : Std o) : 1/2 < o.pivot ∧ o.pivot < 2 * π - 1/2 := by
  have g := geo_of_valid h.valid
  have hp := (pivot_spec o g.z_pos).1
  have h0 := place_zero g
  have hpi := Real.pi_gt_three
  have hc : 1 < Real.cot (1/4) := by
    have h4 : Real.cot (π/4) = 1 := by
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      exact div_self (by have := Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num); positivity)
    refine h4.symm.trans_lt ?_
    exact cot_lt (by norm_num) (by linarith) (by linarith)
  unfold place at h0
  rw [sub_zero, h.im, one_mul] at h0
  constructor
  · by_contra hcon
    have h1 : Real.cot (1/4) ≤ Real.cot (o.pivot/2) := by
      rcases (not_lt.1 hcon).lt_or_eq with h2 | h2
      · exact (cot_lt (by linarith [hp.1]) (by linarith) (by linarith)).le
      · rw [h2]; norm_num
    linarith [h.re.1]
  · by_contra hcon
    have h2 : Real.cot (o.pivot/2) ≤ Real.cot (π - 1/4) := by
      rcases (not_lt.1 hcon).lt_or_eq with h2 | h2
      · exact (cot_lt (by linarith) (by linarith) (by linarith [hp.2])).le
      · rw [← h2]; ring_nf; exact le_rfl
    have h3 : Real.cot (π - 1/4) = -Real.cot (1/4) := by
      rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
    linarith [h.re.2]

/-- **The window rule after the start**, for a path whose opening is fine. -/
theorem windowRule_short (hs : Std o) (hr : Reg o r) {i : o.a.Idx} (hf : o.cut r ∈ Fine o i)
    {δ : ℝ≥0} (hδ : (δ : ℝ) < 1/65536) (hosc : ∀ u ≤ δ, |r.W u - r.W 0| ≤ 1/128) {X : Angle}
    (hX : X 0 = o.a.gap i) : WindowRule r.W X 0 δ := by
  have g := geo_of_valid hs.valid
  have hpi := Real.pi_gt_three
  have hT := lt_time hs hr hδ hosc
  have hinj := tip_injOn hr g hf.1
  have hlt := (hr.exit_spec g.z_big g.R_pos).2.1
  have hcov : ∀ u ≤ δ, Complex.exp (Complex.I * radialCoverTip r.W u) = radialTip r.W u := fun u _ =>
    radialCoverTip_exp hr.cont (hr.gen u)
  have hsmall : ∀ u ≤ δ, ‖radialCoverTip r.W u - (r.W 0 : ℂ)‖ ≤ 61 * (1/128) := fun u hu =>
    radialCoverTip_small hr.cont (hr.gen u) (by norm_num) (by norm_num) (by
      have : (u : ℝ) ≤ δ := NNReal.coe_le_coe.2 hu
      norm_num at hδ ⊢; linarith) fun v hv => hosc v (hv.trans hu)
  refine ⟨?_, ?_⟩
  · rw [N23_1Fin.shiftW_zero]
    intro u hu v hv he
    refine hinj (hu.trans hT.le) (hv.trans hT.le) ?_
    rw [← hcov u hu, ← hcov v hv, he]
  · intro u hu0 hu c hc
    rw [N23_1Fin.shiftW_zero] at hc
    have hc1 := (Complex.abs_re_le_norm _).trans (hsmall u hu)
    rw [hc, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hc1
    obtain ⟨hc2, hc3⟩ := abs_le.1 hc1
    set x := c - r.W 0 with hx
    have hcx : c = o.a.w + x := by rw [hx, hr.zero]; ring
    obtain ⟨hp1, hp2⟩ := pivot_far hs
    have hxl : o.pivot - 2 * π < x := by linarith
    have hxr : x < o.pivot := by linarith
    have htip : radialTip r.W u = cis (o.a.w + x) := by
      rw [← hcov u hu, hc, hcx]; unfold cis; rw [mul_comm]
    have hinv : o.inv (radialTip r.W u) = place o x := by rw [htip, inv_cis g hxl hxr]
    have huT : u < o.time r := hu.trans_lt hT
    have hnorm : |place o x| < 1 := by
      have := hlt u huT
      rw [hinv, Complex.norm_real, Real.norm_eq_abs, hs.R] at this
      linarith
    obtain ⟨hn1, hn2⟩ := abs_lt.1 hnorm
    have hmem : realPt (place o x) ∈ (o.cut r).trace := by
      have ht0 : 0 < o.time r := hu0.trans huT
      rw [cut_eq hr g, N15_3G1Cut.trace_ofRaw]
      refine ⟨⟨((u / o.time r : ℝ≥0) : ℝ), NNReal.coe_nonneg _, by
        exact_mod_cast (div_le_one₀ ht0).2 huT.le⟩, ?_⟩
      show pt (o.inv (radialTip r.W ((o.time r : ℝ) * ((u / o.time r : ℝ≥0) : ℝ)).toNNReal)) = _
      rw [← NNReal.coe_mul, Real.toNNReal_coe, mul_div_cancel₀ _ ht0.ne', hinv]
      rfl
    have hgi := g.ordered.2 i
    have hloc : o.location i = place o (o.a.gap i) := location_eq o g.z_pos g.marks i
    have hW : r.W 0 + X 0 = o.a.w + o.a.gap i := by rw [hr.zero, hX]
    rcases lt_trichotomy x 0 with h0 | h0 | h0
    · right
      have h1 : place o x < 0 := place_zero g ▸ place_lt g.z_pos h0 (by linarith) hxl
      obtain ⟨h2, h3⟩ := Fine.neg hf hmem h1 hn1.le
      have h4 : o.pivot < o.a.gap i := lt_of_le_of_ne (not_lt.1 h2) (g.gap_ne i).symm
      rw [hloc, ← place_turn (o.a.gap i)] at h3
      have h5 : x < o.a.gap i - 2 * π := by
        by_contra hcon
        rcases (not_lt.1 hcon).lt_or_eq with h6 | h6
        · exact absurd (place_lt g.z_pos h6 hxr (by linarith)) (not_lt.2 h3.le)
        · rw [h6] at h3; exact lt_irrefl _ h3
      exact ⟨by linarith, by linarith [hr.zero]⟩
    · exfalso
      rw [h0, add_zero, ← hr.tip_zero] at htip
      exact hu0.ne' (hinj huT.le (zero_le : (0 : ℝ≥0) ≤ _) htip)
    · left
      have h1 : 0 < place o x := place_zero g ▸ place_lt g.z_pos h0 hxr (by linarith)
      obtain ⟨h2, h3⟩ := Fine.pos hf hmem h1 hn2.le
      have h4 : o.a.gap i < o.pivot := h2
      rw [hloc] at h3
      have h5 : o.a.gap i < x := by
        by_contra hcon
        rcases (not_lt.1 hcon).lt_or_eq with h6 | h6
        · exact absurd (place_lt g.z_pos h6 h4 hxl) (not_lt.2 h3.le)
        · rw [h6] at h3; exact lt_irrefl _ h3
      exact ⟨by linarith [hr.zero], by linarith⟩

/-- **The contact rule on short windows after the start of a strict word.** -/
theorem ae_short (hq : ordinary q) {a : CircleWord} (h : Strict q j a) (μ : ℝ) :
    ∀ᵐ r ∂radial q μ a, ∀ δ : ℝ≥0, (δ : ℝ) < 1/65536 → (∀ u ≤ δ, |r.W u - r.W 0| ≤ 1/128) →
      WindowRule r.W (r.gap a ⟨j, h.lt⟩) 0 δ := by
  obtain ⟨o, rfl, hs⟩ := exists_opening h.legal
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h.legal
  filter_upwards [ae_fine hq hs.valid h μ, ae_rg (μ := μ) hq.1 hε hcl] with r h1 h2 δ hδ hosc
  refine windowRule_short hs (h2.reg rfl) h1 hδ hosc ?_
  have key : ∀ b, r.atCut o.a 0 = b → ∀ hl : j < b.data.length,
      r.gap o.a ⟨j, h.lt⟩ 0 = b.gap ⟨j, hl⟩ := by
    rintro _ rfl hl
    exact (N21_1Pair.cutLabel_gap r o.a 0 ⟨j, h.lt⟩).symm
  exact key _ h2.start h.lt

end IGBlueprint.Lib.N40_2Cor

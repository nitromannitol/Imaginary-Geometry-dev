import IGBlueprint.Lib.N40_2CorNice
import IGBlueprint.Lib.N40_2CorShort

/-!
# The lifted radial tip of a word with legal end sums never returns

The words of the second reference line of node 79.1 are not strict: no single mark is a source. The
chord of the opened word meets the line only strictly beyond the first mark on either side, so the
contacts of the radial tip on short windows lie beyond one of the two extreme force points, and on one
side only. This gives simplicity of the whole lifted tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1S

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.SW IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N21_1Pair RadSew

/-- Ordered nonempty words whose sums of weights from either end are legal. -/
structure Ends (a : CircleWord) : Prop where
  ord : a.ordered
  lt : 0 < a.data.length
  pre : ∀ n, -2 < N40_2Cor.pre a n
  suf : ∀ n, -2 < N40_2Cor.suf a n

/-- The first mark. -/
def lo {a : CircleWord} (h : Ends a) : a.Idx := ⟨0, h.lt⟩
/-- The last mark. -/
def hi {a : CircleWord} (h : Ends a) : a.Idx := ⟨a.data.length - 1, Nat.sub_lt h.lt one_pos⟩

theorem Ends.legal {a : CircleWord} (h : Ends a) : a.legal := by
  refine ⟨h.ord, fun x _ => ⟨?_, ?_⟩⟩
  · obtain ⟨n, -, -, hn⟩ := sum_lower a (S := fun i => a.gap i ≤ x)
      fun i k hik hk => (h.ord.1 hik).trans hk
    rw [hn]; exact h.pre n
  · obtain ⟨n, -, -, hn⟩ := sum_upper a (S := fun i => x ≤ a.gap i)
      fun i k hik hi => le_trans hi (h.ord.1 hik)
    rw [hn]; exact h.suf n

variable {o : Opening} {q : ℝ} {r : Radial}

theorem opened_legal (g : Geo o) (h : Ends o.a) : o.word.legal := by
  refine ⟨word_ordered o g.z_pos g.marks g.ordered, fun s r _ => ?_⟩
  cases s
  · obtain ⟨n, -, hn⟩ := cum_left_open g r
    rw [hn]; exact h.suf n
  · obtain ⟨n, -, hn⟩ := cum_right_open g r
    rw [hn]; exact h.pre n

/-- **The chord of the opened word meets the line only strictly beyond the extreme marks.** -/
theorem ae_contact2 (hq : ordinary q) (g : Geo o) (h : Ends o.a) :
    ∀ᵐ c ∂chordal q o.word, c.Simple ∧ c.start = realPt 0 ∧
      (∀ x ∈ c.realTrace, x ≠ 0 → x ∉ o.word.marks) ∧
      (∀ x ∈ c.realTrace, 0 < x → Rt o (lo h) ∧ o.location (lo h) < x) ∧
      ∀ x ∈ c.realTrace, x < 0 → ¬ Rt o (hi h) ∧ x < o.location (hi h) := by
  have hl := opened_legal g h
  have hr := N5_2.ready_of_legal hl
  have hav : avoid q ≤ 0 := by unfold avoid; linarith [hq.2]
  filter_upwards [ae_chord hq hl .right, ae_chord hq hl .left,
    N8_1Fin.ae_simple (s := .left) hq hr fun r hr => hl.2 _ r hr,
    N4_3Start.ae_start hq.1 hl.1 (PathMeasurable.aemeasurable_path hq.1 hl.1)] with c h1 h2 h3 h4
  refine ⟨h3, h4, fun x hx hx0 => ?_, fun x hx hx0 => ?_, fun x hx hx0 => ?_⟩
  · rcases hx0.lt_or_gt with h0 | h0
    · exact (h2 x hx (show 0 < -1 * x by linarith)).1
    · exact (h1 x hx (show 0 < 1 * x by linarith)).1
  · obtain ⟨hm, hc⟩ := h1 x hx (show 0 < 1 * x by linarith)
    rw [abs_of_pos hx0] at hc
    obtain ⟨n, hn, he⟩ := cum_right_open g x
    have hjn : 0 < n := by
      by_contra hcon
      have h0 : N40_2Cor.pre o.a n = 0 := by
        unfold N40_2Cor.pre
        exact Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega)]
      rw [he, h0] at hc
      linarith
    obtain ⟨h5, h6⟩ := (hn (lo h)).2 hjn
    exact ⟨h5, lt_of_le_of_ne h6 fun h0 => hm (h0 ▸ mem_marks_location g _)⟩
  · obtain ⟨hm, hc⟩ := h2 x hx (show 0 < -1 * x by linarith)
    rw [abs_of_neg hx0] at hc
    obtain ⟨n, hn, he⟩ := cum_left_open g (-x)
    have hjn : n ≤ o.a.data.length - 1 := by
      by_contra hcon
      have h0 : N40_2Cor.suf o.a n = 0 := by
        unfold N40_2Cor.suf
        refine Finset.sum_eq_zero fun i _ => by
          have : i.val < o.a.data.length := i.isLt
          rw [if_neg (by omega)]
      rw [he, h0] at hc
      linarith
    obtain ⟨h5, h6⟩ := (hn (hi h)).2 hjn
    rw [neg_neg] at h6
    exact ⟨h5, lt_of_le_of_ne h6 fun h0 => hm (h0 ▸ mem_marks_location g _)⟩

/-! ### The property of the opened path -/

/-- The compact pieces of the line which the opened path must miss. -/
def Bad2 (o : Opening) (i k : o.a.Idx) (n : ℕ) : Set ℝ :=
  (if Rt o i then Icc (1/((n : ℝ)+1)) (o.location i) else Icc (1/((n : ℝ)+1)) 1) ∪
  (if Rt o k then Icc (-1) (-(1/((n : ℝ)+1))) else Icc (o.location k) (-(1/((n : ℝ)+1))))

theorem isCompact_bad2 (o : Opening) (i k : o.a.Idx) (n : ℕ) : IsCompact (Bad2 o i k n) := by
  unfold Bad2
  split_ifs <;> exact isCompact_Icc.union isCompact_Icc

/-- The places of the marks away from the start. -/
def Marked (o : Opening) : Set ℝ := {y | y ≠ 0 ∧ ∃ i, o.location i = y}

theorem isCompact_marked (o : Opening) : IsCompact (Marked o) :=
  ((finite_range o.location).subset fun _ h => h.2).isCompact

/-- Simple paths which miss the bad pieces and the marks. -/
def Fine2 (o : Opening) (i k : o.a.Idx) : Set Curve :=
  ({c | c.Simple} ∩ ⋂ n : ℕ, {c | Disjoint c.trace (realPt '' Bad2 o i k n)}) ∩
    {c | Disjoint c.trace (realPt '' Marked o)}

theorem measurableSet_fine2 (o : Opening) (i k : o.a.Idx) : MeasurableSet (Fine2 o i k) :=
  (N4_5I.measurableSet_simple.inter (MeasurableSet.iInter fun n =>
    N15_3P.measurableSet_disjoint ((isCompact_bad2 o i k n).image N8_1Fin.continuous_realPt))).inter
    (N15_3P.measurableSet_disjoint ((isCompact_marked o).image N8_1Fin.continuous_realPt))

theorem Fine2.pos {i k : o.a.Idx} {c : Curve} (h : c ∈ Fine2 o i k) {x : ℝ} (hx : realPt x ∈ c.trace)
    (h0 : 0 < x) (h1 : x ≤ 1) : Rt o i ∧ o.location i < x := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
  have hd := Set.disjoint_left.1 (mem_iInter.1 h.1.2 n) hx
  by_cases hi : Rt o i
  · refine ⟨hi, not_le.1 fun hle => hd ⟨x, ?_, rfl⟩⟩
    exact Or.inl (by rw [if_pos hi]; exact ⟨hn.le, hle⟩)
  · exact absurd ⟨x, Or.inl (by rw [if_neg hi]; exact ⟨hn.le, h1⟩), rfl⟩ hd

theorem Fine2.neg {i k : o.a.Idx} {c : Curve} (h : c ∈ Fine2 o i k) {x : ℝ} (hx : realPt x ∈ c.trace)
    (h0 : x < 0) (h1 : -1 ≤ x) : ¬ Rt o k ∧ x < o.location k := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 h0)
  have hd := Set.disjoint_left.1 (mem_iInter.1 h.1.2 n) hx
  by_cases hk : Rt o k
  · exact absurd ⟨x, Or.inr (by rw [if_pos hk]; exact ⟨h1, by linarith⟩), rfl⟩ hd
  · refine ⟨hk, not_le.1 fun hle => hd ⟨x, ?_, rfl⟩⟩
    exact Or.inr (by rw [if_neg hk]; exact ⟨hle, by linarith⟩)

theorem Fine2.unmarked {i k : o.a.Idx} {c : Curve} (h : c ∈ Fine2 o i k) {x : ℝ} (hx : realPt x ∈ c.trace)
    (h0 : x ≠ 0) (j : o.a.Idx) : x ≠ o.location j := fun e =>
  Set.disjoint_left.1 h.2 hx ⟨x, ⟨h0, j, e.symm⟩, rfl⟩

/-- Almost every opened path is fine. -/
theorem ae_fine2 (hq : ordinary q) (ho : o.valid) (he : Ends o.a) (μ : ℝ) :
    ∀ᵐ r ∂radial q μ o.a, o.cut r ∈ Fine2 o (lo he) (hi he) := by
  have g := geo_of_valid ho
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq.1
  set b := μ * Real.sqrt q with hb
  have hμ : b / Real.sqrt q = μ := by rw [hb]; field_simp
  set J := diskK q b 0 o.a with hJ
  have hK := RepDisk.diskKernels_diskK (b := b) (C := 0) hq.1
  have hfst : J.map Prod.fst = radial q μ o.a := by rw [← hμ]; exact (hK.2 _ he.ord).1.1
  have hpJ : IsProbabilityMeasure J := hK.1.2 _ he.ord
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
  have hl := opened_legal g he
  -- the chordal side
  have h1 : ∀ᵐ x ∂paired q o.word, x.1.through (outerCircle o.R) ∈ Fine2 o (lo he) (hi he) := by
    have h2 := ae_contact2 hq g he
    have hm := N15_6.paired_fst hq.1 hl.1
    rw [← hm] at h2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with x ⟨h3, h4, h7, h5, h6⟩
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
    refine ⟨⟨N4_5B.simple_part h3 le_rfl hpos (N37_3.firstTime_mem _ _).2, mem_iInter.2 fun n => ?_⟩, ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ hp ⟨y, hy, rfl⟩
      have hy' : y ∈ x.1.realTrace := hsub hp
      have hn : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
      rcases hy with hy | hy
      · split_ifs at hy with hi'
        · exact absurd (h5 y hy' (by linarith [hy.1])).2 (not_lt.2 hy.2)
        · exact hi' (h5 y hy' (by linarith [hy.1])).1
      · split_ifs at hy with hi'
        · exact (h6 y hy' (by linarith [hy.2])).1 hi'
        · exact absurd (h6 y hy' (by linarith [hy.2])).2 (not_lt.2 hy.1)
    · refine Set.disjoint_left.2 ?_
      rintro _ hp ⟨y, ⟨hy0, i, rfl⟩, rfl⟩
      exact h7 _ (hsub hp) hy0 (mem_marks_location g i)
  have h2 : ∀ᵐ y ∂o.reference q, y.1 ∈ Fine2 o (lo he) (hi he) := by
    refine (ae_map_iff ?_ (measurable_fst (measurableSet_fine2 o _ _))).2 h1
    exact (((N6_1C.measurable_through (isClosed_outer o.R)).comp measurable_fst).prodMk
      ((N2_3R.measurable_restrictField (N24_1Fin.hCap_le _)).comp measurable_snd)).aemeasurable
  have h3 : ∀ᵐ x ∂J, o.cut x.1 ∈ Fine2 o (lo he) (hi he) := ae_of_ae_map hΦ (hequ.1.ae_le h2)
  rw [← hfst]
  have h4 : ∀ᵐ x ∂J, c x.1 ∈ Fine2 o (lo he) (hi he) := by
    filter_upwards [h3, A.ae] with x hx hxA
    rwa [hc _ hxA]
  have h5 := (ae_map_iff (p := fun r => c r ∈ Fine2 o (lo he) (hi he)) measurable_fst.aemeasurable
    (hcm (measurableSet_fine2 o _ _))).2 h4
  have h6 := (ae_map_iff (p := fun r => r ∈ A.G) measurable_fst.aemeasurable A.meas).2 A.ae
  filter_upwards [h5, h6] with r h7 h8
  rwa [hc _ h8] at h7

/-! ### The rule on a window -/

/-- A contact beyond the first force point. -/
def Up (W Xl Xu : Angle) (r : ℝ≥0) (c : ℝ) : Prop := W r+Xl r < c ∧ c < W r+π ∧ c ≠ W r+Xu r

/-- A contact beyond the last force point. -/
def Low (W Xl Xu : Angle) (r : ℝ≥0) (c : ℝ) : Prop := W r-π < c ∧ c < W r+Xu r-2*π ∧ c ≠ W r+Xl r-2*π

/-- The lifted window is simple and its contacts lie beyond one of the two force points. -/
def Rule (W Xl Xu : Angle) (r δ : ℝ≥0) : Prop :=
  InjOn (radialCoverTip (shiftW W r)) (Iic δ) ∧
  ∀ u : ℝ≥0, 0 < u → u ≤ δ → ∀ c : ℝ, radialCoverTip (shiftW W r) u = c → Up W Xl Xu r c ∨ Low W Xl Xu r c

/-- **The window rule after the start**, for a path whose opening is fine. -/
theorem rule_short (hs : Std o) (hr : Reg o r) {i k : o.a.Idx} (hf : o.cut r ∈ Fine2 o i k)
    {δ : ℝ≥0} (hδ : (δ : ℝ) < 1/65536) (hosc : ∀ u ≤ δ, |r.W u - r.W 0| ≤ 1/128) {Xl Xu : Angle}
    (hXl : Xl 0 = o.a.gap i) (hXu : Xu 0 = o.a.gap k) : Rule r.W Xl Xu 0 δ := by
  have g := geo_of_valid hs.valid
  have hpi := Real.pi_gt_three
  have hT := lt_time hs hr hδ hosc
  have hinj := tip_injOn hr g hf.1.1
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
    have hW : r.W 0 = o.a.w := hr.zero
    have hgi := g.ordered.2 i
    have hgk := g.ordered.2 k
    have hloci : o.location i = place o (o.a.gap i) := location_eq o g.z_pos g.marks i
    have hlock : o.location k = place o (o.a.gap k) := location_eq o g.z_pos g.marks k
    have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, add_zero, ← hr.tip_zero] at htip
      exact hu0.ne' (hinj huT.le (zero_le : (0 : ℝ≥0) ≤ _) htip)
    have hp0 : place o x ≠ 0 := by
      rcases hx0.lt_or_gt with h0 | h0
      · exact ne_of_lt (place_zero g ▸ place_lt g.z_pos h0 (by linarith) hxl)
      · exact ne_of_gt (place_zero g ▸ place_lt g.z_pos h0 hxr (by linarith))
    have hne_i : x ≠ o.a.gap i - 2 * π := fun e => by
      refine Fine2.unmarked hf hmem hp0 i ?_
      rw [hloci, e, place_turn]
    have hne_k : x ≠ o.a.gap k := fun e => Fine2.unmarked hf hmem hp0 k (by rw [hlock, e])
    rcases hx0.lt_or_gt with h0 | h0
    · right
      have h1 : place o x < 0 := place_zero g ▸ place_lt g.z_pos h0 (by linarith) hxl
      obtain ⟨h2, h3⟩ := Fine2.neg hf hmem h1 hn1.le
      have h4 : o.pivot < o.a.gap k := lt_of_le_of_ne (not_lt.1 h2) (g.gap_ne k).symm
      rw [hlock, ← place_turn (o.a.gap k)] at h3
      have h5 : x < o.a.gap k - 2 * π := by
        by_contra hcon
        rcases (not_lt.1 hcon).lt_or_eq with h6 | h6
        · exact absurd (place_lt g.z_pos h6 hxr (by linarith)) (not_lt.2 h3.le)
        · rw [h6] at h3; exact lt_irrefl _ h3
      refine ⟨by linarith, by linarith, fun e => hne_i ?_⟩
      rw [hXl] at e; linarith
    · left
      have h1 : 0 < place o x := place_zero g ▸ place_lt g.z_pos h0 hxr (by linarith)
      obtain ⟨h2, h3⟩ := Fine2.pos hf hmem h1 hn2.le
      have h4 : o.a.gap i < o.pivot := h2
      rw [hloci] at h3
      have h5 : o.a.gap i < x := by
        by_contra hcon
        rcases (not_lt.1 hcon).lt_or_eq with h6 | h6
        · exact absurd (place_lt g.z_pos h6 h4 hxl) (not_lt.2 h3.le)
        · rw [h6] at h3; exact lt_irrefl _ h3
      refine ⟨by linarith, by linarith, fun e => hne_k ?_⟩
      rw [hXu] at e; linarith

/-- **The rule on short windows after the start of a word with legal ends.** -/
theorem ae_short2 (hq : ordinary q) {a : CircleWord} (h : Ends a) (μ : ℝ) :
    ∀ᵐ r ∂radial q μ a, ∀ δ : ℝ≥0, (δ : ℝ) < 1/65536 → (∀ u ≤ δ, |r.W u - r.W 0| ≤ 1/128) →
      Rule r.W (r.gap a (lo h)) (r.gap a (hi h)) 0 δ := by
  obtain ⟨o, rfl, hs⟩ := exists_opening h.legal
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h.legal
  filter_upwards [ae_fine2 hq hs.valid h μ, ae_rg (μ := μ) hq.1 hε hcl] with r h1 h2 δ hδ hosc
  have key (j : o.a.Idx) : r.gap o.a j 0 = o.a.gap j := by
    have aux : ∀ b, r.atCut o.a 0 = b → ∀ hl : j.val < b.data.length,
        r.gap o.a j 0 = b.gap ⟨j.val, hl⟩ := by
      rintro _ rfl hl
      exact (N21_1Pair.cutLabel_gap r o.a 0 j).symm
    exact aux _ h2.start j.isLt
  exact rule_short hs (h2.reg rfl) h1 hδ hosc (key _) (key _)

end IGBlueprint.Lib.N79_1S

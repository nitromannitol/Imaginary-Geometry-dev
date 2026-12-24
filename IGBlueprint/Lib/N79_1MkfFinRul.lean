import IGBlueprint.Lib.N79_1ForceTip
import IGBlueprint.Lib.N79_1MkfFinCap
import IGBlueprint.Lib.N28_2P2Edge

/-!
# The second line of node 79.1 and the tip mark: contacts on a short window

`Three α β b`: a word with three marks of the weights `α, 2, β`, as the words cut from `forceWord`. `ae_mid`: on a short window after the start
a contact of the path with the circle lies before the mark of weight 2 or beyond the next mark; if `avoid q ≤ α + 2 + β`, it lies before the mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Mkf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.SW IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N21_1Pair RadSew


/-- Three marks with the weights `α`, 2, `β`. -/
structure Three (α β : ℝ) (b : CircleWord) : Prop where
  ends : N79_1S.Ends b
  len : b.data.length = 3
  p2 : pre b 2 = α + 2
  p3 : pre b 3 = α + 2 + β
  s1 : suf b 1 = 2 + β
  s0 : suf b 0 = α + 2 + β

/-- The marks. -/
def m0 {b : CircleWord} (h : b.data.length = 3) : b.Idx := ⟨0, by omega⟩
def m1 {b : CircleWord} (h : b.data.length = 3) : b.Idx := ⟨1, by omega⟩
def m2 {b : CircleWord} (h : b.data.length = 3) : b.Idx := ⟨2, by omega⟩

/-- The allowed places `t` of a contact, seen from the driver, for the gaps `x₀, x₁, x₂` of the marks. -/
def Mid (K x₀ x₁ x₂ t : ℝ) : Prop :=
  -π < t ∧ t < π ∧ ((0 < t ∧ (t < x₁ ∨ x₂ + K < t)) ∨ (t < 0 ∧ (x₁ - 2 * π < t ∨ t < x₀ - 2 * π - K)))

/-- The cases: any weights with `K = 0`, or total weight at least `avoid q` with `K = 4 > π`. -/
def Case (q α β K : ℝ) : Prop := K = 0 ∨ (K = 4 ∧ avoid q ≤ α + 2 + β)

/-- The real points of a curve are off the marks and at places where the partial sum is below `avoid q`. -/
def Visits (q : ℝ) (w : Word) (c : Curve) : Prop :=
  ∀ x : ℝ, x ≠ 0 → realPt x ∈ c.trace → x ∉ w.marks ∧ ∃ s : Side, x ∈ s.ray ∧ w.cum s |x| < avoid q

variable {o : Opening} {q α β K : ℝ} {r : Radial}

theorem stdAe_radial_law (μ : ℝ) {a : CircleWord} (hq : 0 < q) (ha : a.legal) : N22_1Fin.StdAe (radial q μ a) := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  exact stdAe_radial ((ae_rg (μ := μ) hq hε hcl).mono fun r hr => hr.gp.cset)

/-- Almost every opened path has the property. -/
theorem ae_visits (hq : flowing q) (ho : o.valid) : ∀ᵐ r ∂radial q 0 o.a, Visits q o.word (o.cut r) := by
  have hK := RepDisk.diskKernels_diskK (b := 0) (C := 0) hq.1
  set J := diskK q 0 0 o.a with hJ
  have hfst : J.map Prod.fst = radial q 0 o.a := by
    have := (hK.2 _ ho.1.1).1.1
    rwa [zero_div] at this
  have hpJ : IsProbabilityMeasure J := hK.1.2 _ ho.1.1
  have hleg := N24_1.opening_word_legal ho
  have hg := N24_1.diskGraph_of_diskSurvival hq.1 ho (N24_1.diskSurvival_of_diskKernels hq.1 hK ho.1)
  have hm := read_meas hq.1 hK ho
  have h1 : ∀ᵐ y ∂J, Visits q o.word (o.cut y.1) := by
    refine cap_transfer (Z := fun z => Visits q o.word z.1) hq ho hg hm ?_
    have h2 := N28_2P2.ae_visit hq hleg
    have h3 : ∀ᵐ c ∂chordal q o.word, ∀ m ∈ o.word.marks, m ≠ 0 → pt (m : ℂ) ∉ c.trace := by
      refine (ae_ball_iff (N7_1H.finite_marks o.word).countable).2 fun m _ => ?_
      by_cases hm : m = 0
      · exact Eventually.of_forall fun _ h => absurd hm h
      · exact (N65_1Fin.ArmS.avoid_ae hq hleg hm).mono fun k hk _ => hk
    rw [← N15_6.paired_fst hq.1 hleg.1] at h2 h3
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2, ae_of_ae_map measurable_fst.aemeasurable h3,
      N37_4Fin.path_offl hq (N5_2.ready_of_legal hleg), N4_1.ae_paired_geom hq.1 hleg.1] with k k1 k2 k3 k4 x hx hmem
    have h5 := sub_trace (through_piece k3.1 k4.1 ho.2.1).2 hmem
    exact ⟨fun h => k2 x h hx h5, k1 x hx h5⟩
  have hstd : N22_1Fin.StdAe (J.map Prod.fst) := by rw [hfst]; exact stdAe_radial_law 0 hq.1 ho.1
  have hstd' : N22_1Fin.StdAe J := by
    refine stdAe_pair (ae_of_ae_map (f := Prod.fst) (p := fun r => r ∈ N21_3.Cset) measurable_fst.aemeasurable ?_)
    rw [hfst]
    obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ho.1
    exact (ae_rg (μ := 0) hq.1 hε hcl).mono fun r hr => hr.gp.cset
  rw [← hfst]
  exact N22_1Fin.ae_map_of_ae' (p := fun r => Visits q o.word (o.cut r)) measurable_fst hstd' hstd h1

/-- **The places of the contacts on a short window**, for one path. -/
theorem mid_short (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hc : Case q α β K) (h3 : Three α β o.a) (hs : Std o) (hr : Reg o r)
    (hsi : (o.cut r).Simple) (hv : Visits q o.word (o.cut r)) {δ : ℝ≥0} (hδ : (δ : ℝ) < 1/65536)
    (hosc : ∀ u ≤ δ, |r.W u - r.W 0| ≤ 1/128) {u : ℝ≥0} (hu0 : 0 < u) (hu : u ≤ δ) {c : ℝ} (hcu : radialCoverTip r.W u = c) :
    Mid K (o.a.gap (m0 h3.len)) (o.a.gap (m1 h3.len)) (o.a.gap (m2 h3.len)) (c - r.W 0) := by
  have g := geo_of_valid hs.valid
  have hpi := Real.pi_gt_three
  have hT := lt_time hs hr hδ hosc
  have hinj := tip_injOn hr g hsi
  have hlt := (hr.exit_spec g.z_big g.R_pos).2.1
  have hav : avoid q < 0 := by unfold avoid; linarith [hq.2]
  have hcov : Complex.exp (Complex.I * radialCoverTip r.W u) = radialTip r.W u := radialCoverTip_exp hr.cont (hr.gen u)
  have hsmall : ‖radialCoverTip r.W u - (r.W 0 : ℂ)‖ ≤ 61 * (1/128) :=
    radialCoverTip_small hr.cont (hr.gen u) (by norm_num) (by norm_num) (by
      have : (u : ℝ) ≤ δ := NNReal.coe_le_coe.2 hu
      norm_num at hδ ⊢; linarith) fun v hv => hosc v (hv.trans hu)
  have hc1 := (Complex.abs_re_le_norm _).trans hsmall
  rw [hcu, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hc1
  obtain ⟨hc2, hc3⟩ := abs_le.1 hc1
  set x := c - r.W 0 with hx
  have hcx : c = o.a.w + x := by rw [hx, hr.zero]; ring
  obtain ⟨hp1, hp2⟩ := pivot_far hs
  have hxl : o.pivot - 2 * π < x := by linarith
  have hxr : x < o.pivot := by linarith
  have htip : radialTip r.W u = cis (o.a.w + x) := by
    rw [← hcov, hcu, hcx]; unfold cis; rw [mul_comm]
  have hinv : o.inv (radialTip r.W u) = place o x := by rw [htip, inv_cis g hxl hxr]
  have huT : u < o.time r := hu.trans_lt hT
  have hmem : realPt (place o x) ∈ (o.cut r).trace := by
    have ht0 : 0 < o.time r := hu0.trans huT
    rw [cut_eq hr g, N15_3G1Cut.trace_ofRaw]
    refine ⟨⟨((u / o.time r : ℝ≥0) : ℝ), NNReal.coe_nonneg _, by
      exact_mod_cast (div_le_one₀ ht0).2 huT.le⟩, ?_⟩
    show pt (o.inv (radialTip r.W ((o.time r : ℝ) * ((u / o.time r : ℝ≥0) : ℝ)).toNNReal)) = _
    rw [← NNReal.coe_mul, Real.toNNReal_coe, mul_div_cancel₀ _ ht0.ne', hinv]
    rfl
  have hloc (i : o.a.Idx) : o.location i = place o (o.a.gap i) := location_eq o g.z_pos g.marks i
  have hx0 : x ≠ 0 := fun h0 => by
    rw [h0, add_zero, ← hr.tip_zero] at htip
    exact hu0.ne' (hinj huT.le (zero_le : (0 : ℝ≥0) ≤ _) htip)
  refine ⟨by linarith, by linarith, ?_⟩
  rcases hx0.lt_or_gt with h0 | h0
  · refine Or.inr ⟨h0, ?_⟩
    have hy : place o x < 0 := place_zero g ▸ place_lt g.z_pos h0 (by linarith) hxl
    obtain ⟨hmk, s, hsr, hcum⟩ := hv _ hy.ne hmem
    have hs' : s = .left := by
      cases s
      · rfl
      · exact absurd (show 0 < 1 * place o x from hsr) (by linarith)
    subst hs'
    obtain ⟨n, hn, he⟩ := cum_left_open g |place o x|
    rw [he] at hcum
    rw [abs_of_neg hy, neg_neg] at hn
    by_contra! hcon
    obtain ⟨hA, hB⟩ := hcon
    -- the mark of weight 2 is counted
    have h1 : o.pivot < o.a.gap (m1 h3.len) := by linarith
    have k1 : n ≤ 1 := (hn (m1 h3.len)).1 ⟨not_lt.2 h1.le, by
      rw [hloc, ← place_turn (o.a.gap _)]
      rcases hA.eq_or_lt with e | e
      · rw [e]
      · exact (place_lt g.z_pos e (by linarith [(g.ordered.2 (m1 h3.len)).2, show fullTurn = 2 * π from rfl]) hxl).le⟩
    rcases Nat.lt_or_ge 0 n with k0 | k0
    · rw [show n = 1 by omega, h3.s1] at hcum; linarith
    · have k0' : n = 0 := by omega
      rw [k0', h3.s0] at hcum
      rcases hc with rfl | ⟨-, hc⟩
      · obtain ⟨k2, k3⟩ := (hn (m0 h3.len)).2 (by omega)
        have k4 : o.pivot < o.a.gap (m0 h3.len) := lt_of_le_of_ne (not_lt.1 k2) (g.gap_ne _).symm
        have k5 : o.a.gap (m0 h3.len) - 2 * π < x ∨ o.a.gap (m0 h3.len) - 2 * π = x := by
          rcases (show o.a.gap (m0 h3.len) - 2 * π ≤ x by linarith).lt_or_eq with e | e
          · exact Or.inl e
          · exact Or.inr e
        rcases k5 with e | e
        · have h6 := place_lt g.z_pos (x := o.a.gap (m0 h3.len) - 2 * π) e hxr (by linarith)
          rw [place_turn, ← hloc] at h6
          linarith
        · refine hmk ?_
          rw [← e, place_turn, ← hloc]
          exact mem_marks_location g _
      · linarith
  · refine Or.inl ⟨h0, ?_⟩
    have hy : 0 < place o x := place_zero g ▸ place_lt g.z_pos h0 hxr (by linarith)
    obtain ⟨hmk, s, hsr, hcum⟩ := hv _ hy.ne' hmem
    have hs' : s = .right := by
      cases s
      · exact absurd (show 0 < -1 * place o x from hsr) (by linarith)
      · rfl
    subst hs'
    obtain ⟨n, hn, he⟩ := cum_right_open g |place o x|
    rw [he] at hcum
    rw [abs_of_pos hy] at hn
    by_contra! hcon
    obtain ⟨hA, hB⟩ := hcon
    have h1 : o.a.gap (m1 h3.len) < o.pivot := by linarith
    have k1 : 1 < n := (hn (m1 h3.len)).1 ⟨h1, by
      rw [hloc]
      rcases hA.eq_or_lt with e | e
      · rw [e]
      · exact (place_lt g.z_pos e hxr (by linarith [(g.ordered.2 (m1 h3.len)).1])).le⟩
    rcases Nat.lt_or_ge 2 n with k0 | k0
    · have k6 : pre o.a n = pre o.a 3 := by
        unfold N40_2Cor.pre
        refine Finset.sum_congr rfl fun i _ => ?_
        have : i.val < 3 := h3.len ▸ i.isLt
        rw [ite_eq_left (by omega), ite_eq_left this]
      rw [k6, h3.p3] at hcum
      rcases hc with rfl | ⟨-, hc⟩
      · obtain ⟨k2, k3⟩ := (hn (m2 h3.len)).2 k0
        have k4 : o.a.gap (m2 h3.len) < o.pivot := k2
        rcases (show x ≤ o.a.gap (m2 h3.len) by linarith).lt_or_eq with e | e
        · have h6 := place_lt g.z_pos e k4 hxl
          rw [← hloc] at h6
          linarith
        · refine hmk ?_
          rw [e, ← hloc]
          exact mem_marks_location g _
      · linarith
    · rw [show n = 2 by omega, h3.p2] at hcum; linarith

/-- **The places of the contacts on short windows after the start.** -/
theorem ae_mid (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hc : Case q α β K) {b : CircleWord} (h3 : Three α β b) :
    ∀ᵐ r ∂radial q 0 b, ∀ δ : ℝ≥0, (δ : ℝ) < 1/65536 → (∀ u ≤ δ, |r.W u - r.W 0| ≤ 1/128) → ∀ u : ℝ≥0, 0 < u → u ≤ δ → ∀ c : ℝ,
      radialCoverTip r.W u = c → Mid K (r.gap b (m0 h3.len) 0) (r.gap b (m1 h3.len) 0) (r.gap b (m2 h3.len) 0) (c - r.W 0) := by
  obtain ⟨o, rfl, hs⟩ := exists_opening h3.ends.legal
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h3.ends.legal
  filter_upwards [N79_1S.ae_fine2 ⟨hq.1, hq.2.le⟩ hs.valid h3.ends 0, ae_visits hq hs.valid, ae_rg (μ := 0) hq.1 hε hcl]
    with r h1 h2 h4 δ hδ hosc u hu0 hu c hcu
  have key (j : o.a.Idx) : r.gap o.a j 0 = o.a.gap j := by
    have aux : ∀ b, r.atCut o.a 0 = b → ∀ hl : j.val < b.data.length, r.gap o.a j 0 = b.gap ⟨j.val, hl⟩ := by
      rintro _ rfl hl
      exact (N21_1Pair.cutLabel_gap r o.a 0 j).symm
    exact aux _ h4.start j.isLt
  rw [key, key, key]
  exact mid_short hq hα hβ hc h3 hs (h4.reg rfl) h1.1.1 h2 hδ hosc hu0 hu hcu

end IGBlueprint.Lib.N79_1Mkf

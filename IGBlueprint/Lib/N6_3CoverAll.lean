import IGBlueprint.Lib.N6_3PieceCoupling
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N5_2PocketGeometry
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N6_3Zero
import IGBlueprint.Lib.N6_6Rec
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N5_2MeasuredPocket
import IGBlueprint.Lib.N5_2IncidentMeasure
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N5_3ShoreGeometry
import IGBlueprint.Lib.N3_2ShoreTime
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Mean
import Mathlib.Data.Rat.Denumerable

/-!
# Node 6.3: the pieces cover almost every chord

IG.tex 2386-2391. Fix `M > 0` beyond the marks. A simple completed chord `c` in the closed
half-plane that misses the integer-spaced points `M + 4 + m` is in some piece of the cover: take
the last visit `t₀` to `[-M, 0]`, choose `y = M + 4 + m` beyond the prefix `c[0, t₀]`, and `e`
by avoidance of `y`. The incident right pocket over `y` (it may close at infinity) closes at a real
point beyond `y` or at infinity. So the last visit `t₁` to `I = [-M, y-e]` precedes the closing:
a later positive visit would break the record order of the chord (`N4_5D.Rec`), and a later visit
to `[-M, 0]` happens before `t₀`, which precedes the closing. Rational times after `t₁` inside
the arc give the subarc, from which on `c` misses `I`.

* `mem_cover`: the deterministic statement;
* `ae_mem_cover`: almost every chord of a legal word is in a piece;
* `cover_couplings`: the countable cover by merger couplings required by
  `N6_3MergeAC.n6_3_of_couplingsAC`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N6_3CoverAll
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair

/-- A finite point of the closure of the right physical ray is a nonnegative real point. -/
theorem shore_point {z : ℂ} (hz : pt z ∈ closure Side.right.physicalRay) : z.im = 0 ∧ 0 ≤ z.re := by
  have hind : Topology.IsInducing ((↑) : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isInducing
  have hs' : ((↑) : ℂ → Sph) '' ((fun x : ℝ => (x : ℂ)) '' Side.right.ray) =
      Side.right.physicalRay := by
    rw [Set.image_image]
    rfl
  have h1 : z ∈ closure ((fun x : ℝ => (x : ℂ)) '' Side.right.ray) := by
    rw [hind.closure_eq_preimage_closure_image, hs']
    exact hz
  have hT : IsClosed {w : ℂ | w.im = 0 ∧ 0 ≤ w.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have hsub : (fun x : ℝ => (x : ℂ)) '' Side.right.ray ⊆ {w : ℂ | w.im = 0 ∧ 0 ≤ w.re} := by
    rintro _ ⟨x, hx, rfl⟩
    have h : (0 : ℝ) < Side.sign .right * x := hx
    simp only [Side.sign, one_mul] at h
    exact ⟨Complex.ofReal_im x, by rw [Complex.ofReal_re]; exact h.le⟩
  exact closure_minimal hsub hT h1

/-- The last visit of a chord ending at the pole to a closed set of finite points containing the
origin. -/
theorem last_visit {c : Curve} (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole) {K : Set Sph}
    (hK : IsClosed K) (h0K : pt 0 ∈ K) (hpK : pole ∉ K) :
    ∃ t ∈ Ico (0 : ℝ) 1, c.run t ∈ K ∧ ∀ s ∈ Icc (0 : ℝ) 1, c.run s ∈ K → s ≤ t := by
  have hrc : Continuous c.run := N17_2Window.continuous_run c
  have hSc : IsClosed (Icc (0 : ℝ) 1 ∩ c.run ⁻¹' K) := isClosed_Icc.inter (hK.preimage hrc)
  have h0S : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ c.run ⁻¹' K := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    show c.run 0 ∈ K
    rw [h0]
    exact h0K
  have hSb : BddAbove (Icc (0 : ℝ) 1 ∩ c.run ⁻¹' K) := ⟨1, fun s hs => hs.1.2⟩
  have htS := hSc.csSup_mem ⟨0, h0S⟩ hSb
  have hK' : c.run (sSup (Icc (0 : ℝ) 1 ∩ c.run ⁻¹' K)) ∈ K := htS.2
  refine ⟨sSup (Icc (0 : ℝ) 1 ∩ c.run ⁻¹' K), ⟨htS.1.1, lt_of_le_of_ne htS.1.2 ?_⟩, hK',
    fun s hs hsK => le_csSup hSb ⟨hs, hsK⟩⟩
  intro h
  rw [h, h1] at hK'
  exact hpK hK'

/-- **A simple completed chord missing the points `M + 4 + m` lies in a piece of the cover.** -/
theorem mem_cover {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) (hf : c.finish = pole)
    (hin : c.trace ⊆ closure half) {M : ℝ} (hM0 : 0 < M)
    (hy : ∀ m : ℕ, realPt (M + 4 + m) ∉ c.trace) :
    ∃ m j : ℕ, ∃ q1 q2 : ℚ,
      c ∈ N6_3CoverSet.coverSet M (M + 4 + m) (N6_3.rad (j + 1)) q1 q2 := by
  have hrc : Continuous c.run := N17_2Window.continuous_run c
  have h0' : c.run 0 = pt 0 := h0
  have h1' : c.run 1 = pole := hf
  have hrec := N6_6Rec.rec_of_simple hs h0' h1' hin
  have hpole : ∀ t ∈ unitInterval, c.run t = pole → t = 1 := fun t ht h =>
    hs ht ⟨zero_le_one, le_rfl⟩ (h.trans h1'.symm)
  have hreal (a b : ℝ) : IsClosed (realPt '' Icc a b) :=
    (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have hnopole (a b : ℝ) : pole ∉ realPt '' Icc a b := by
    rintro ⟨x, -, hx⟩
    exact OnePoint.coe_ne_infty _ hx
  have hpt0 : realPt 0 = pt 0 := by simp [realPt]
  -- the last visit to `[-M, 0]` and a bound on the prefix
  obtain ⟨t₀, ht₀, -, ht₀max⟩ := last_visit h0' h1' (hreal (-M) 0)
    ⟨0, ⟨by linarith, le_rfl⟩, hpt0⟩ (hnopole _ _)
  have hP0c : IsCompact (c.run '' Icc 0 t₀) := isCompact_Icc.image hrc
  have hP0r : c.run '' Icc 0 t₀ ⊆ range ((↑) : ℂ → Sph) := by
    rintro _ ⟨s, hs0, rfl⟩
    have hne : c.run s ≠ pole := fun h =>
      absurd (hpole s ⟨hs0.1, hs0.2.trans ht₀.2.le⟩ h) (ne_of_lt (lt_of_le_of_lt hs0.2 ht₀.2))
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    exact ⟨z, hz⟩
  have hKc : IsCompact (((↑) : ℂ → Sph) ⁻¹' (c.run '' Icc 0 t₀)) :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff hP0r).2 hP0c
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_gt (R - M - 4)
  refine ⟨m, ?_⟩
  have hyK0 := hy m
  generalize hydef : M + 4 + (m : ℝ) = y at hyK0 ⊢
  have hyR : R < y := by rw [← hydef]; linarith
  have hyM : M + 3 < y := by rw [← hydef]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hy0 : 0 < y := by linarith
  -- the small box around `y`
  obtain ⟨ε, hε, hbox⟩ := N6_3Pair.miss_of_not_mem hyK0
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨j, ?_⟩
  have he0' : 0 < N6_3.rad (j + 1) := by unfold N6_3.rad; positivity
  have he1' : N6_3.rad (j + 1) < 1 := by
    unfold N6_3.rad; push_cast
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have heε' : N6_3.rad (j + 1) < ε := by
    unfold N6_3.rad; push_cast
    have h2 : (1 : ℝ) / ((j : ℝ) + 1 + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact lt_of_le_of_lt h2 hj
  generalize hedef : N6_3.rad (j + 1) = e at he0' he1' heε' ⊢
  -- the incident right pocket over `y`
  have hyray : y ∈ Side.right.ray := by
    show (0 : ℝ) < Side.sign .right * y
    simp only [Side.sign, one_mul]
    exact hy0
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hs h0' h1' hin hyK0
  have hav := N5_2.incidentAvailable_of_ispec hs hyray hp
  have hclk := N5_2.incidentClock_eq hs hyray hp
  have hpc : p.ofChord c := hp.1
  have hside : p.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) hyray
  have horder := N5_2.prefix_shore_order (c := c) (d := c) ⟨hs, ⟨h0, hf, hin⟩⟩ (τ := 1)
    ⟨zero_lt_one, le_rfl⟩ (N1_1.part_zero_one c) p.side
  have hbase := N5_2.height_base_of_order hpc horder
  have hht : N3_2.heightOf (realPt y) < N3_2.heightOf (c.run p.last) := by
    have h := mem_image_of_mem N3_2.heightOf hp.2.1
    rw [hbase] at h
    exact h.2
  have hshore : c.run p.last ∈ closure Side.right.physicalRay := by
    have h := (N5_3.side_contacts hpc rfl).2.2
    rw [hside] at h
    exact h
  have hlastI : p.last ∈ unitInterval := ⟨hpc.1.trans hpc.2.1.le, hpc.2.2.1⟩
  -- the closing is at infinity or at a real point beyond `y`
  have hclose : c.run p.last = pole ∨ ∃ x : ℝ, y < x ∧ c.run p.last = realPt x := by
    by_cases hcp : c.run p.last = pole
    · exact Or.inl hcp
    · right
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hcp
      rw [← hz] at hshore hht
      obtain ⟨him, hre⟩ := shore_point hshore
      have hzr : (z : Sph) = realPt z.re := by
        show (z : Sph) = ((z.re : ℂ) : Sph)
        congr 1
        apply Complex.ext <;> simp [him]
      rw [hzr, N3_2.height_real, N3_2.height_real] at hht
      have h1 : 1 / (z.re ^ 2 + 1) < 1 / (y ^ 2 + 1) := by linarith
      have h2 := (one_div_lt_one_div (by positivity) (by positivity)).1 h1
      have hxy : y < z.re := by
        by_contra hh
        push_neg at hh
        linarith [mul_le_mul hh hh hre hy0.le]
      exact ⟨z.re, hxy, hz.symm.trans hzr⟩
  -- the last visit to `I` precedes the closing
  obtain ⟨t₁, ht₁, ht₁I, ht₁max⟩ := last_visit h0' h1' (hreal (-M) (y - e))
    ⟨0, ⟨by linarith, by linarith⟩, hpt0⟩ (hnopole _ _)
  have ht₁l : t₁ < p.last := by
    by_contra hle
    push_neg at hle
    rcases hclose with hcp | ⟨x, hyx, hcx⟩
    · have := hpole p.last hlastI hcp
      linarith [ht₁.2]
    · obtain ⟨a, ha, hae⟩ := ht₁I
      have hne : p.last ≠ t₁ := by
        intro h
        rw [h, ← hae] at hcx
        have hax : a = x := Complex.ofReal_injective (OnePoint.coe_injective hcx)
        linarith [ha.2]
      have hlt : p.last < t₁ := lt_of_le_of_ne hle hne
      rcases le_or_gt a 0 with ha0 | ha0
      · have h1 : t₁ ≤ t₀ := ht₀max t₁ ⟨ht₁.1, ht₁.2.le⟩ ⟨a, ⟨ha.1, ha0⟩, hae⟩
        have h2 : t₀ < p.last := by
          by_contra h2
          push_neg at h2
          have hmem : c.run p.last ∈ c.run '' Icc 0 t₀ := ⟨p.last, ⟨hlastI.1, h2⟩, rfl⟩
          rw [hcx] at hmem
          have hb := hR (show ((x : ℂ)) ∈ ((↑) : ℂ → Sph) ⁻¹' (c.run '' Icc 0 t₀) from hmem)
          rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hb
          linarith [le_abs_self x]
        linarith
      · have hpos : 0 < p.last := lt_of_le_of_lt hpc.1 hpc.2.1
        have hx0 : (0 : ℝ) < x := by linarith
        have h := hrec p.last t₁ x a hpos hlt ht₁.2 hcx hae.symm (mul_pos hx0 ha0)
        rw [abs_of_pos ha0, abs_of_pos hx0] at h
        linarith [ha.2]
  -- rational subarc times
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (max_lt hpc.2.1 ht₁l)
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn hq1b
  have hq1f : p.first < q1 := lt_of_le_of_lt (le_max_left _ _) hq1a
  have hq1t : t₁ < q1 := lt_of_le_of_lt (le_max_right _ _) hq1a
  have hq1one : (q1 : ℝ) < 1 := lt_of_lt_of_le (hq2a.trans hq2b) hpc.2.2.1
  have hIne : (realPt '' Icc (-M) (y - e)).Nonempty :=
    ⟨pt 0, 0, ⟨by linarith, by linarith⟩, hpt0⟩
  have htail : Disjoint (c.run '' Icc (q1 : ℝ) 1) (realPt '' Icc (-M) (y - e)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs1, rfl⟩ hsI
    have := ht₁max s ⟨(ht₁.1.trans hq1t.le).trans hs1.1, hs1.2⟩ hsI
    linarith [hs1.1]
  have hc1 : (N5_2.incidentClock .right y c).1 < q1 := by rw [hclk]; exact hq1f
  have hc2 : (q2 : ℝ) < (N5_2.incidentClock .right y c).2 := by rw [hclk]; exact hq2b
  exact ⟨q1, q2, hf, hbox e he0' heε', Set.disjoint_singleton_right.2 hyK0, hav, hc1, hq2a, hc2,
    (N6_3CoverSet.disjoint_tail_iff (hreal _ _) hIne hq1one c).1 htail⟩

/-- **Almost every chord of a legal word lies in a piece of the cover.** -/
theorem ae_mem_cover {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) {M : ℝ} (hM0 : 0 < M) :
    ∀ᵐ c ∂chordal k w, ∃ m j : ℕ, ∃ q1 q2 : ℚ,
      c ∈ N6_3CoverSet.coverSet M (M + 4 + m) (N6_3.rad (j + 1)) q1 q2 := by
  have hr := N5_2.ready_of_legal hw
  have hy : ∀ᵐ c ∂chordal k w, ∀ m : ℕ, realPt (M + 4 + m) ∉ c.trace := by
    rw [ae_all_iff]
    intro m
    refine N5_3.ae_ordinary_word_polar ⟨hk.1, hk.2.le⟩ hw (side := .right) ?_
    show (0 : ℝ) < Side.sign .right * (M + 4 + m)
    simp only [Side.sign, one_mul]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  filter_upwards [N5_2.ae_chordal_simple_ready hk hr, N15_1.ae_start_ready hk.1 hr,
    N6_3.ae_finish_legal hk.1 hw, N3_2.ae_trace hk.1 hr.1, hy] with c h1 h2 h3 h4 h5
  exact mem_cover h1 h2 h3 h4 hM0 h5

/-- The piece of the cover indexed by `(m, j, q1, q2)`. -/
def coverPiece (M : ℝ) (q : ℕ × ℕ × ℚ × ℚ) : Set Curve :=
  N6_3CoverSet.coverSet M (M + 4 + q.1) (N6_3.rad (q.2.1 + 1)) q.2.2.1 q.2.2.2

/-- **The countable cover by merger couplings** for every legal word, from the completed-pocket
premise (advisor answer Q010), frozen n6_1 (`hcomp`) and the reversal identity `hrev`. -/
theorem cover_couplings (hC : N6_3PocketRecords.CompletedPocketLaw) {k : ℝ} (hk : flowing k)
    (h41 : N4_6.Launch41 k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    (hrev : ∀ w : Word, w.legal → (adjLaw k (w.total .left) (w.total .right)).map Curve.rev =
      N6_3.termRef k (w.total .right) (w.total .left)) :
    ∀ w : Word, w.legal → ∃ E : ℕ → Set Curve, (∀ n, MeasurableSet (E n)) ∧
      (∀ᵐ c ∂chordal k w, ∃ n, c ∈ E n) ∧ ∀ n, N6_3MergeAC.MergeCouplingAC k w (E n) := by
  intro w hw
  obtain ⟨B, hB⟩ := ((N4_1.marks_finite w).image (fun x => |x|)).bddAbove
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max B 0 + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMdef]; linarith [le_max_right B 0]
  have hM : ∀ x ∈ w.marks, |x| < M := fun x hx => by
    have := hB (mem_image_of_mem (fun x => |x|) hx)
    rw [hMdef]
    linarith [le_max_left B 0]
  refine ⟨fun n => coverPiece M (Denumerable.ofNat (ℕ × ℕ × ℚ × ℚ) n),
    fun n => N6_3CoverSet.measurableSet_coverSet _ _ _ _ _, ?_, fun n => ?_⟩
  · filter_upwards [ae_mem_cover hk hw hM0] with c hc
    obtain ⟨m, j, q1, q2, h⟩ := hc
    refine ⟨@Encodable.encode (ℕ × ℕ × ℚ × ℚ) Denumerable.toEncodable (m, j, q1, q2), ?_⟩
    show c ∈ coverPiece M (Denumerable.ofNat (ℕ × ℕ × ℚ × ℚ)
      (@Encodable.encode (ℕ × ℕ × ℚ × ℚ) Denumerable.toEncodable (m, j, q1, q2)))
    rw [Denumerable.ofNat_encode (α := ℕ × ℕ × ℚ × ℚ) (m, j, q1, q2)]
    exact h
  · show N6_3MergeAC.MergeCouplingAC k w (coverPiece M (Denumerable.ofNat (ℕ × ℕ × ℚ × ℚ) n))
    generalize Denumerable.ofNat (ℕ × ℕ × ℚ × ℚ) n = q
    obtain ⟨m, j, q1, q2⟩ := q
    show N6_3MergeAC.MergeCouplingAC k w
      (N6_3CoverSet.coverSet M (M + 4 + m) (N6_3.rad (j + 1)) q1 q2)
    have he0 : 0 < N6_3.rad (j + 1) := by unfold N6_3.rad; positivity
    have he1 : N6_3.rad (j + 1) < 1 := by
      unfold N6_3.rad; push_cast
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact N6_3PieceCoupling.cover_piece_coupling hC hk h41 hcomp hw (hrev w hw) hM
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) he0 he1

end IGBlueprint.Lib.N6_3CoverAll

import IGBlueprint.Lib.N62_6FinGst
import IGBlueprint.Lib.N62_6FinImm
import IGBlueprint.Lib.N62_6FinFlw

/-!
# Node 62.6: the lines of a field with two heights

`two l r`: the data `l` on the negative and `r` on the positive reals. `two_legal`: when its words are legal. `ae_facts`: what holds for almost every
field about the line from one root with a legal word: it is a chord, it avoids a given real point, and right after a landing off the marks the contacts of
the same side accumulate (6.2 below the threshold, 5.1 above it).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N5_3Fin (Good contacts)

variable {k φ x : ℝ} {b : Steps} {w : Word}

/-! ### The data -/

/-- The data `l` on the negative and `r` on the positive reals. -/
def two (l r : ℝ) : Steps := ⟨fun y => if y < 0 then l else r, {0}⟩

theorem two_valid (l r : ℝ) : (two l r).valid := by
  intro y hy
  have h0 : y ≠ 0 := by simpa [two] using hy
  rcases h0.lt_or_gt with h | h
  · filter_upwards [Iio_mem_nhds h] with z hz
    show (if z < 0 then l else r) = if y < 0 then l else r
    rw [ite_eq_left (show z < 0 from hz), ite_eq_left h]
  · filter_upwards [Ioi_mem_nhds h] with z hz
    show (if z < 0 then l else r) = if y < 0 then l else r
    rw [ite_eq_right (not_lt.2 (le_of_lt (show 0 < z from hz))), ite_eq_right (not_lt.2 h.le)]

theorem two_limR (l r y : ℝ) : N5_2Fin.limR (two l r).value y = if y < 0 then l else r := by
  refine N5_2Fin.limR_eq ?_
  by_cases h : y < 0
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with z hz
    show (if z < 0 then l else r) = _
    rw [ite_eq_left (show z < 0 from hz), ite_eq_left h]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    show (if z < 0 then l else r) = _
    rw [ite_eq_right h, ite_eq_right (not_lt.2 ((not_lt.1 h).trans (le_of_lt (show y < z from hz))))]

theorem two_limL (l r y : ℝ) : N5_2Fin.limL (two l r).value y = if y ≤ 0 then l else r := by
  refine N5_2Fin.limL_eq ?_
  by_cases h : y ≤ 0
  · filter_upwards [self_mem_nhdsWithin] with z hz
    show (if z < 0 then l else r) = _
    rw [ite_eq_left ((show z < y from hz).trans_le h), ite_eq_left h]
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.1 h))] with z hz
    show (if z < 0 then l else r) = _
    rw [ite_eq_right h, ite_eq_right (not_lt.2 (le_of_lt (show 0 < z from hz)))]

/-- When a word of `two l r` is legal. -/
theorem two_legal (hk : 0 < k) {l r : ℝ} (hl : l + φ * chi k < lam k) (h0 : 0 < x → r + φ * chi k < lam k)
    (h1 : x < 0 → -lam k < l + φ * chi k) (h2 : -lam k < r + φ * chi k) : ((two l r).word k x φ).legal := by
  have hla := N9_5Fin.lam_pos hk
  have hb := two_valid l r
  refine ⟨N5_2.word_ordered _ _ _ _, fun s q hq => ?_⟩
  cases s with
  | right =>
    have h := N5_2Fin.cum_right_lim hk hb x φ hq
    rw [two_limR] at h
    have : -lam k < lam k * (1 + ((two l r).word k x φ).cum .right q) := by
      rw [h]; split_ifs with h3
      · exact h1 (by linarith)
      · exact h2
    by_contra hn
    nlinarith [not_lt.1 hn]
  | left =>
    have h := N5_2Fin.cum_left_lim hk hb x φ hq
    rw [two_limL] at h
    have : -lam k * (1 + ((two l r).word k x φ).cum .left q) < lam k := by
      rw [h]; split_ifs with h3
      · exact hl
      · exact h0 (by linarith [not_le.1 h3])
    by_contra hn
    nlinarith [not_lt.1 hn]

/-! ### From the law of the pair to the field -/

/-- An almost sure property of a path and its field, for the line of a root. -/
theorem line_ae (hk : flowing k) (hb : b.valid) {Q : Curve × HField → Prop} (h : ∀ᵐ p ∂paired k (b.word k x φ), Q p) :
    ∀ᵐ h ∂b.law, Q (chd b k x φ h, mvf k x φ h) := by
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := φ) (N27_4Fin.gff_law hb)
  obtain ⟨h', hT, -, hA⟩ := N5_2Fin.flow_path hk.1 hF (A := fun ω => completedTrace (Γ ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have h1 := N6_3Fin.ae_graph hk.1 (N5_2.word_ordered b k x φ) hA
  rw [← hA.2] at h
  filter_upwards [h1, ae_of_ae_map hA.1 h] with h h1 h2
  have h3 : mvf k x φ h = h' h := N27_4Fin.translate_eq (hT h)
  unfold chd
  rw [h3, h1]; exact h2

/-! ### One line -/

/-- Off the marks the cumulative is constant near a point. -/
theorem flat_near (hw : w.ordered) {τ : Side} {y : ℝ} (hy : 0 < τ.sign * y) (hm : y ∉ w.marks) : ∀ᶠ z in 𝓝 y, w.cum τ |z| = w.cum τ |y| := by
  have h : ∀ i : Fin (w.atSide τ).length, ∀ᶠ z in 𝓝 y, (|((w.atSide τ).get i).1| ≤ |z| ↔ |((w.atSide τ).get i).1| ≤ |y|) := by
    intro i
    have hne : |((w.atSide τ).get i).1| ≠ |y| := by
      intro e
      refine hm (N6_4Fin.mem_marks.2 (.inr ?_))
      cases τ with
      | right =>
        have h0 : 0 ≤ ((w.right).get i).1 := hw.2.2.2 i
        have hy' : 0 < y := by simpa [Side.sign] using hy
        have e' : |((w.right).get i).1| = |y| := e
        rw [abs_of_nonneg h0, abs_of_pos hy'] at e'
        exact .inr ⟨_, List.get_mem _ i, e'⟩
      | left =>
        have h0 : ((w.left).get i).1 ≤ 0 := hw.2.1 i
        have hy' : y < 0 := by simpa [Side.sign] using hy
        have e' : |((w.left).get i).1| = |y| := e
        rw [abs_of_nonpos h0, abs_of_neg hy', neg_inj] at e'
        exact .inl ⟨_, List.get_mem _ i, e'⟩
    rcases hne.lt_or_gt with h1 | h1
    · filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h1)] with z hz using ⟨fun _ => h1.le, fun _ => le_of_lt hz⟩
    · filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h1)] with z hz using
        ⟨fun h => absurd h (not_le.2 hz), fun h => absurd h (not_le.2 h1)⟩
  filter_upwards [eventually_all.2 h] with z hz
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => if_congr (hz i) rfl rfl

/-- Almost surely there is no contact off the marks where the weight is at least `avoid k`. -/
theorem ae_clear (hk : flowing k) (hw : w.legal) :
    ∀ᵐ p ∂paired k w, ∀ (τ : Side) (y : ℝ), 0 < τ.sign * y → y ∉ w.marks → avoid k ≤ w.cum τ |y| → y ∉ p.1.realTrace := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have h1 : ∀ (τ : Side) (p q : ℚ), ∀ᵐ c ∂chordal k w, ∀ r, avoid k ≤ r → OpenReading w τ (Ioo (p:ℝ) q) r → Disjoint c.realTrace (Ioo (p:ℝ) q) := by
    intro τ p q
    by_cases h : ∃ r, avoid k ≤ r ∧ OpenReading w τ (Ioo (p:ℝ) q) r
    · obtain ⟨r, h1, h2⟩ := h
      exact (N5_1Full.n5_1_full k w τ _ r ho (N5_2.ready_of_legal hw) h2 h1).mono fun c hc _ _ _ => hc
    · exact Eventually.of_forall fun c r h1 h2 => absurd ⟨r, h1, h2⟩ h
  have h2 : ∀ᵐ c ∂chordal k w, ∀ (τ : Side) (p q : ℚ), ∀ r, avoid k ≤ r → OpenReading w τ (Ioo (p:ℝ) q) r → Disjoint c.realTrace (Ioo (p:ℝ) q) := by
    have : Countable Side := Finite.to_countable
    exact ae_all_iff.2 fun τ => ae_all_iff.2 fun p => ae_all_iff.2 fun q => h1 τ p q
  rw [← N15_6.paired_fst hk.1 hw.1] at h2
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with p hp τ y hy hm hc hin
  have hopen : IsOpen {z : ℝ | 0 < τ.sign * z} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨u, v, ⟨hu, hv⟩, huv⟩ := (mem_nhds_iff_exists_Ioo_subset (a := y)).1 (inter_mem (hopen.mem_nhds hy) (flat_near hw.1 hy hm))
  obtain ⟨p', hp1, hp2⟩ := exists_rat_btwn hu
  obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hv
  refine Set.disjoint_left.1 (hp τ p' q' _ hc ⟨isOpen_Ioo, isConnected_Ioo (hp2.trans hq1), fun z hz => ?_, fun z hz => ?_⟩) hin ⟨hp2, hq1⟩
  · exact (huv ⟨hp1.trans hz.1, hz.2.trans hq2⟩).1
  · exact (huv ⟨hp1.trans hz.1, hz.2.trans hq2⟩).2

/-- **The line of one root.** -/
theorem ae_facts (hk : flowing k) (hb : b.valid) (hw : (b.word k x φ).legal) :
    ∀ᵐ h ∂b.law, Good (chd b k x φ h) ∧ Rgt (chd b k x φ h) (fun y => y ∉ (b.word k x φ).marks) := by
  refine line_ae hk hb (Q := fun p => Good p.1 ∧ Rgt p.1 (fun y => y ∉ (b.word k x φ).marks)) ?_
  filter_upwards [ae_right hk hw, ae_clear hk hw] with p h1 h2
  refine ⟨h1.1, fun τ s y hs hsy hy hm hl => ?_⟩
  by_cases hc : (b.word k x φ).cum τ |y| < avoid k
  · exact h1.2 τ s y hs hsy hy hm hc hl
  · exact absurd ⟨s, ⟨hs.1.le, hs.2.le⟩, hsy⟩ (h2 τ y hy hm (not_lt.1 hc))

/-- The line avoids a given real point. -/
theorem ae_miss (hk : flowing k) (hb : b.valid) (hw : (b.word k x φ).legal) {y : ℝ} (hy : y ≠ 0) :
    ∀ᵐ h ∂b.law, realPt y ∉ (chd b k x φ h).trace := by
  refine line_ae hk hb (Q := fun p => realPt y ∉ p.1.trace) ?_
  have h1 : ∀ᵐ c ∂chordal k (b.word k x φ), realPt y ∉ c.trace := by
    show ∀ᵐ c ∂(stageLaw k (b.word k x φ)).map Stage.path, _
    refine (ae_map_iff (PathMeasurable.aemeasurable_path hk.1 hw.1) ?_).2 (N63_6Fin.ae_avoid hk hw hy)
    simpa only [disjoint_singleton_right] using N19_1Rep.meas_miss (isClosed_singleton (x := realPt y))
  rw [← N15_6.paired_fst hk.1 hw.1] at h1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

end IGBlueprint.Lib.N62_6Fin

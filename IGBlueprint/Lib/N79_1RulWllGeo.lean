import IGBlueprint.Lib.N79_1RulWllPts
import IGBlueprint.Lib.N79_1RulWllCrv
import IGBlueprint.Lib.N79_1GwgCrv
import IGBlueprint.Lib.N40_4FinHc

/-!
# Step 1b of 79.1, `WallStep` and `EnterPinch`: one field

* `exists_comes`: each line which enters `D` is an initial piece of a line up to the first visit of a high level.
* `onward_prefix`: then the same holds for the rests of the two lines from the entrance on.
* `agree_field`: with the track and the equality of the track and the chord, the rest of the line and the chord agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWll

open IGBlueprint N79_1Rul N79_1RulMov
open IGBlueprint.Lib.N29_8Fin (hcurve)
open IGBlueprint.Lib.N60_4Fin (part_all part_start part_finish part_tr)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {h : Fld I.window}

/-- The heights `re` along a line. -/
theorem re_cont (hI : I.marked) {L : Curve} (hL : I.lineBefore p h second L) : ContinuousOn (fun t => (value (L.run t)).re) (Icc 0 1) :=
  Complex.continuous_re.comp_continuousOn (N79_1Gwg.run_contOn hI.2.2.2.1 hL.2.2.2.1)

theorem re_start {L : Curve} (hL : I.lineBefore p h second L) : (value (L.run 0)).re = 0 := by
  have h1 : L.run 0 = pt (((if second then I.force else I.driver : ℝ) : ℂ) * Complex.I) := hL.2.1
  rw [h1]
  show (((if second then I.force else I.driver : ℝ) : ℂ) * Complex.I).re = 0
  simp

/-- **The rest of an initial piece.** -/
theorem onward_prefix {L M : Curve} (hM : M.Simple) (hL : L.Simple) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (e : L = M.part 0 r) (he : D.enter ∈ L.trace)
    (hf : L.finish ≠ D.enter) : ∃ s ∈ Ioc (0 : ℝ) 1, onward D L = (onward D M).part 0 s := by
  obtain ⟨hf1, hf2⟩ := N17_2Step.firstTime_spec he
  set f := D.first L with hfd
  have hf1 : f ∈ Icc (0 : ℝ) 1 := hf1
  have hf2 : L.run f = D.enter := hf2
  have hf3 : f < 1 := lt_of_le_of_ne hf1.2 fun h1 => hf (by rw [← hf2, h1]; rfl)
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hrf : r * f ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hr.1.le hf1.1, by nlinarith [hr.2, hf1.1, hf1.2]⟩
  have h1 : M.run (r * f) = D.enter := by rw [← hf2, e, N48_3Fin.part_run M hrI hf1]
  have h2 : D.first M = r * f := by
    show M.firstTime {D.enter} = _
    rw [← h1]; exact first_eq hM hrf
  have h3 : onward D L = M.part (r * f) r := by
    show L.part f 1 = _
    rw [e, N50_2Fin.TailE.part_part M hrI hf1 i1, mul_one]
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ Ioc (0 : ℝ) 1, r * f + (1 - r * f) * b = r := by
    have h4 : r * f < r := by nlinarith [hr.1]
    have h5 : 0 < 1 - r * f := by linarith [hr.2]
    exact ⟨(r - r * f) / (1 - r * f), ⟨div_pos (by linarith) h5, (div_le_one h5).2 (by linarith [hr.2])⟩, by rw [mul_div_cancel₀ _ h5.ne']; ring⟩
  obtain ⟨κ, k0, -, -, km, -, hk⟩ := N63_1Fin.sub_clock M (r * f) 1
  have h6 := hk 0 b le_rfl hb.1.le hb.2
  rw [k0, hb', mul_zero, add_zero] at h6
  have h7 : onward D L = (onward D M).part 0 (κ b) := by
    rw [h3, ← h6]; show _ = (M.part (D.first M) 1).part 0 (κ b); rw [h2]
  have hκ := km ⟨hb.1.le, hb.2⟩
  refine ⟨κ b, ⟨lt_of_le_of_ne hκ.1 fun h0 => ?_, hκ.2⟩, h7⟩
  have h8 : L.run f = L.run 1 := by
    have a1 := congrArg Curve.start h7
    have a2 := congrArg Curve.finish h7
    rw [part_start] at a1
    rw [part_finish, ← h0] at a2
    have a3 : (L.part f 1).start = (L.part f 1).finish := a1.trans a2.symm
    rwa [part_start, part_finish] at a3
  exact hf3.ne (hL hf1 i1 h8)

/-- **Each line which enters `D` is an initial piece of a line up to a high level.** -/
theorem exists_comes (hI : I.marked)
    (hl : ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ L, I.lineBefore p h second L ∧ ∃ w, L.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1))
    (hn : ∀ L M, I.lineBefore p h second L → I.lineBefore p h second M → L.Prefix M ∨ M.Prefix L)
    {L : Curve} (hL : I.lineBefore p h second L) (he : D.enter ∈ L.trace) (hf : L.finish ≠ D.enter) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus ∧ ∃ M, Comes p I second D n h M ∧ ∃ s ∈ Ioc (0 : ℝ) 1, onward D L = (onward D M).part 0 s := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, i0⟩ (re_cont hI hL)
  have hvM : (value (L.run v)).re < I.modulus := (N79_1Gwg.run_left hM hL.2.2.2.1 hv).1.2
  obtain ⟨n, hn1⟩ := exists_nat_one_div_lt (lt_min hM (sub_pos.2 hvM))
  have hnM : 1 / ((n : ℝ) + 1) < I.modulus := hn1.trans_le (min_le_left _ _)
  set l := I.modulus - 1 / ((n : ℝ) + 1) with hld
  have hl0 : 0 < l := sub_pos.2 hnM
  have hlM : l < I.modulus := sub_lt_self _ (by positivity)
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, (value (L.run t)).re < l := fun t ht => by
    have h1 : (value (L.run t)).re ≤ (value (L.run v)).re := hmax ht
    have h2 := hn1.trans_le (min_le_right _ _)
    linarith
  -- the first visit of the level
  obtain ⟨M₀, hM₀, w₀, hw₀, hwl⟩ := hl n hnM
  have hc := re_cont hI hM₀
  have hend : (value (M₀.run 1)).re = l := by
    have : M₀.run 1 = pt w₀ := hw₀
    rw [this]; exact hwl
  set S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (value (M₀.run t)).re = l} with hS
  have hSc : IsCompact S := by
    have : IsClosed (Icc (0 : ℝ) 1 ∩ (fun t => (value (M₀.run t)).re) ⁻¹' {l}) := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    exact isCompact_Icc.of_isClosed_subset this fun t ht => ht.1
  obtain ⟨T, ⟨hT, hTl⟩, hTm⟩ := hSc.exists_isLeast ⟨1, i1, hend⟩
  have hbef : ∀ t ∈ Ico (0 : ℝ) T, (value (M₀.run t)).re < l := fun t ht => by
    by_contra h1
    have h2 : l ∈ (fun t => (value (M₀.run t)).re) '' Icc 0 t :=
      intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc le_rfl (ht.2.le.trans hT.2))) ⟨by rw [re_start hM₀]; exact hl0.le, not_lt.1 h1⟩
    obtain ⟨r, hr, hr'⟩ := h2
    exact absurd (hTm ⟨⟨hr.1, hr.2.trans (ht.2.le.trans hT.2)⟩, hr'⟩) (not_le.2 (hr.2.trans_lt ht.2))
  have hT0 : 0 < T := lt_of_le_of_ne hT.1 fun h0 => by rw [← h0, re_start hM₀] at hTl; exact hl0.ne hTl
  have hTr := N79_1Gwg.run_left hM hM₀.2.2.2.1 hT
  have hM1 : I.lineBefore p h second (M₀.part 0 T) := by
    rcases hT.2.lt_or_eq with h1 | h1
    · exact line_part hM₀ ⟨hT0, h1⟩ ⟨_, ⟨hTl ▸ hl0, hTr.1.2⟩, hTr.2⟩
    · rw [h1, part_all]; exact hM₀
  have hMf : (M₀.part 0 T).finish = pt (value (M₀.run T)) := by rw [part_finish, hTr.2]
  -- the given line is an initial piece
  obtain ⟨r, hr, hrL⟩ : L.Prefix (M₀.part 0 T) := by
    refine (hn _ _ hL hM1).resolve_right ?_
    rintro ⟨r, hr, e⟩
    have h1 := congrArg Curve.finish e
    rw [part_finish, hMf] at h1
    have h2 := hlow r hr
    rw [h1] at h2
    exact h2.ne hTl
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun h0 => by
    have h1 : L.run 0 = L.run 1 := by
      have a1 := congrArg Curve.start hrL
      have a2 := congrArg Curve.finish hrL
      rw [part_start] at a1
      rw [part_finish, ← h0] at a2
      exact a1.symm.trans a2
    exact zero_ne_one (hL.1 i0 i1 h1)
  have heM : D.enter ∈ (M₀.part 0 T).trace := by
    rw [← hrL, part_tr _ le_rfl hr.1 hr.2] at he
    obtain ⟨t, ht, e⟩ := he
    exact ⟨t, ⟨ht.1, ht.2.trans hr.2⟩, e⟩
  refine ⟨n, hnM, M₀.part 0 T, ⟨hM1, ⟨_, hMf, hTl⟩, fun t ht => ?_, heM, fun h1 => ?_⟩,
    onward_prefix hM1.1 hL.1 ⟨hr0, hr.2⟩ hrL.symm he hf⟩
  · rw [N48_3Fin.part_run M₀ hT ⟨ht.1, ht.2.le⟩]
    exact hbef _ ⟨mul_nonneg hT0.le ht.1, by nlinarith [ht.2]⟩
  · obtain ⟨t, ht, e⟩ := he
    have h2 := hlow t ht
    rw [e, ← h1, hMf] at h2
    exact h2.ne hTl

/-- The curve of a half path is in the closed half-plane. -/
theorem upTo_half {X : HalfPath} (hX : X.valid) {c : ℝ≥0∞} : (upTo X c).trace ⊆ closure half := by
  have hc : ending c ∈ Icc (0 : ℝ) 1 := by
    unfold ending
    split_ifs
    · exact i1
    · have h0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
      exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  have h1 : (hcurve X).trace ⊆ closure half := by
    obtain ⟨r, h1, h2⟩ := N40_4Fin.hc_raw hX
    rw [h1, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    rw [h2]
    unfold N40_4Fin.hcf
    split_ifs
    · exact N59_2Fin.pt_mem_closure (hX.2.2.1 _)
    · exact N1_1.pole_mem_closure_half
  unfold upTo
  rw [part_tr _ le_rfl hc.1 hc.2]
  rintro _ ⟨t, ht, rfl⟩
  exact h1 ⟨t, ⟨ht.1, ht.2.trans hc.2⟩, rfl⟩

/-- **The track stays off the bad points.** -/
theorem safe_of_tracks (hp : p.good) (hI : I.marked) {w : Word} (hD : D ∈ complete I A second ∨ IsLast I A second D) (hw : rightWord p I A second D w)
    {n : ℕ} {X : HalfPath} (hX : X.valid) {c : ℝ≥0∞} (hT : Tracks p I second D n h X c) (hc : 0 < c) (s : Side) {r : ℝ} (hr : 0 ≤ r)
    (hm : realPt (s.sign * r) ∈ (upTo X c).trace) : -2 < w.cum s r := by
  rcases hD with hD | hD
  · rw [hw.2.1 hD]; exact cum_word hp s hr
  · rw [(hw.2.2 hD).2.1 s r hr ?_]
    · exact cum_word hp s hr
    · have hdm : D.marked := hD.1.2.1
      obtain ⟨L, hL⟩ : ∃ L, Comes p I second D n h L := by
        by_contra h0; exact hc.ne' (hT.2 h0)
      obtain ⟨-, t, ht, -, e⟩ := hT.1 L hL
      obtain ⟨-, -, m3⟩ := N7_4Fin.map_facts' ((chart_cont hdm).mono (upTo_half hX (c := c)))
      have h1 : D.chart (realPt (s.sign * r)) ∈ (onward D L).trace := by
        have h2 : D.chart (realPt (s.sign * r)) ∈ ((onward D L).part 0 t).trace := by rw [e, m3]; exact mem_image_of_mem _ hm
        rw [part_tr _ le_rfl ht.1.le ht.2] at h2
        obtain ⟨x, hx, hx'⟩ := h2
        exact ⟨x, ⟨hx.1, hx.2.trans ht.2⟩, hx'⟩
      have hf : D.first L ∈ Icc (0 : ℝ) 1 := N15_3G1Cut.firstTime_mem L {D.enter}
      unfold onward at h1
      rw [part_tr L hf.1 hf.2 le_rfl] at h1
      obtain ⟨x, hx, hx'⟩ := h1
      have h3 := N79_1Gwg.run_left hI.2.2.2.1 hL.1.2.2.2.1 (show x ∈ Icc (0 : ℝ) 1 from ⟨hf.1.trans hx.1, hx.2⟩)
      rintro ⟨z, hz, hz'⟩
      rw [← hx', ← h3.2] at hz'
      have h4 : z = value (L.run x) := OnePoint.coe_injective hz'
      have h5 := h3.1.2
      rw [← h4] at h5
      exact h5.ne hz

/-- **One field: the rest of the line and the chord agree.** -/
theorem agree_field (hI : I.marked) {Γ : Curve} (hD : D.marked) (hΓ : Γ.trace ⊆ closure half)
    (hl : ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ L, I.lineBefore p h second L ∧ ∃ w, L.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1))
    (hn : ∀ L M, I.lineBefore p h second L → I.lineBefore p h second M → L.Prefix M ∨ M.Prefix L)
    (hT : ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ (X : HalfPath) (c : ℝ≥0∞), Tracks p I second D n h X c ∧
      (0 < c → ∃ u ∈ Ioc (0 : ℝ) 1, (c = ⊤ → u = 1) ∧ upTo X c = Γ.part 0 u))
    {L : Curve} (hL : I.lineBefore p h second L) (he : D.enter ∈ L.trace) (hf : L.finish ≠ D.enter) : Agree (onward D L) (Γ.map D.chart) := by
  obtain ⟨n, hnM, M, hM, s, hs, e⟩ := exists_comes hI hl hn hL he hf
  obtain ⟨X, c, h1, h2⟩ := hT n hnM
  obtain ⟨hc, t, ht, h3, h4⟩ := h1.1 M hM
  obtain ⟨u, hu, h5, h6⟩ := h2 hc
  rw [e]
  refine agree_prefix (agree_of_map (chart_cont hD) hΓ ?_ ht hu (h3.imp id h5) h4 h6) hs
  have hfm : D.first M ∈ Icc (0 : ℝ) 1 := N15_3G1Cut.firstTime_mem M {D.enter}
  have hlt : D.first M < 1 := lt_of_le_of_ne hfm.2 fun h7 => hM.2.2.2.2 (by
    have h8 := (N17_2Step.firstTime_spec hM.2.2.2.1).2
    rw [← h8]; show M.run 1 = M.run (D.first M); rw [h7])
  exact N4_5B.simple_part hM.1.1 hfm.1 hlt le_rfl

end IGBlueprint.Lib.N79_1RulWll

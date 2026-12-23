import IGBlueprint.Lib.N79_1RulPstSet
import IGBlueprint.Lib.N79_1RulPstTop
import IGBlueprint.Lib.N79_1PosFin

/-!
# `PairLocStep`: the held line and the stopped line are a local set

`stop_same`: if two fields agree off a compact set which the stopped line of the first does not meet, they have the same stopped line.
`pairLocStep_of : MoverStep → PairLocStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Loc
open IGBlueprint.Lib.N79_1RulWll (re_cont re_start line_part)
open IGBlueprint.Lib.N79_1Clo (FollowsNear)
open IGBlueprint.Lib.N60_4Fin (part_all part_start part_finish part_tr run_cont)

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {n : ℕ}

/-- What the moving line of one field must have. -/
def Runs (p : PairParameters) (I : AnnularCut) (second : Bool) (n : ℕ) (h : Fld I.window) : Prop :=
  Reach p I second n h (mover p I second n h) ∧
  (∃ M, I.lineBefore p h second M ∧ (∃ w, M.finish = pt w ∧ w.re = I.modulus - 1 / (((n + 1 : ℕ) : ℝ) + 1)) ∧ FollowsNear p I h second M) ∧
  ∀ L M, I.lineBefore p h second L → I.lineBefore p h second M → L.Prefix M ∨ M.Prefix L

/-- A line which comes to a level and is not there before has only smaller levels before. -/
theorem below_of_first (hI : I.marked) {h : Fld I.window} {L : Curve} (hL : I.lineBefore p h second L) {l : ℝ} (hl : 0 < l)
    (hf : L.firstTime (pt '' {z : ℂ | z.re = l}) = 1) : ∀ t ∈ Ico (0 : ℝ) 1, (value (L.run t)).re < l := fun t ht => by
  by_contra h1
  have hc := re_cont hI hL
  obtain ⟨r, hr, hr'⟩ : l ∈ (fun t => (value (L.run t)).re) '' Icc 0 t :=
    intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc le_rfl ht.2.le)) ⟨by rw [re_start hL]; exact hl.le, not_lt.1 h1⟩
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ht.2.le⟩
  have h2 := (N79_1Cross.firstTime_eq_one L _).1 hf r hr1 ⟨value (L.run r), hr', (N79_1Gwg.run_left hI.2.2.2.1 hL.2.2.2.1 hr1).2⟩
  exact (hr.2.trans_lt ht.2).ne h2

theorem runs_ae (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated) (second : Bool)
    (hn : 1 / ((n : ℝ) + 1) < I.modulus) : ∀ᵐ h ∂I.gaussian p, Runs p I second n h := by
  obtain ⟨-, l2, -, l4, -, -⟩ := hL I hI hs
  have hn' : 1 / (((n + 1 : ℕ) : ℝ) + 1) < I.modulus := lt_trans (by push_cast; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)) hn
  filter_upwards [l2 second n hn, l4, N79_1.nearLines p I hp hL hI hs second (n + 1) hn'] with h ⟨A, h1, h2, h3⟩ h4 h5
  exact ⟨mover_reach ⟨A, h1, h2, below_of_first hI h1 (sub_pos.2 hn) h3⟩, h5, h4 second⟩

theorem base_off (hI : I.marked) {K : Set ℂ} (hKU : K ⊆ points I.window) {w : ℂ} (hw : I.logPoint w ∈ pt '' K) : 0 < w.re := by
  obtain ⟨z, hz, e⟩ := hw
  exact (strip_of_region hI (e ▸ interior_subset (s := pt ⁻¹' I.region) (hKU hz) : I.logPoint w ∈ I.region)).1

/-- **A line of the first field is, a little beyond the part off `K`, a line of the second.** -/
theorem line_beyond (hI : I.marked) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points I.window) {x y : Fld I.window}
    (e : restrictField (N79_1Clo.off I K) x = restrictField (N79_1Clo.off I K) y) {M : Curve} (hM : I.lineBefore p x second M)
    (hF : FollowsNear p I x second M) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) (hoff : ∀ t ∈ Icc (0 : ℝ) T, I.logPoint (value (M.run t)) ∉ pt '' K) :
    ∃ T' ∈ Ioo T 1, I.lineBefore p y second (M.part 0 T') := by
  have hm := hI.2.2.2.1
  have hstr := hM.2.2.2.1
  have hc := N79_1Clo.read_contOn hI hstr
  have hre := re_cont hI hM
  have hend : 0 < (value (M.run 1)).re := by
    obtain ⟨w, hw, h1⟩ := hM.2.2.1
    have : M.run 1 = pt w := h1.symm
    rw [this]; exact hw.1
  -- the first time on `K`, or the end
  obtain ⟨β, hβ, hTβ, hβ0, hβoff⟩ : ∃ β ∈ Icc (0 : ℝ) 1, T < β ∧ 0 < (value (M.run β)).re ∧
      ∀ t ∈ Ico (0 : ℝ) β, I.logPoint (value (M.run t)) ∉ pt '' K := by
    by_cases hne : ∃ t ∈ Icc (0 : ℝ) 1, I.logPoint (value (M.run t)) ∈ pt '' K
    · have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ (fun t => I.logPoint (value (M.run t))) ⁻¹' (pt '' K)) :=
        hc.preimage_isClosed_of_isClosed isClosed_Icc (hK.image OnePoint.continuous_coe).isClosed
      obtain ⟨β, ⟨hβ, hβK⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isLeast hne
      refine ⟨β, hβ, not_le.1 fun h => hoff β ⟨hβ.1, h⟩ hβK, base_off hI hKU hβK, fun t ht h => ?_⟩
      exact (hmin ⟨⟨ht.1, ht.2.le.trans hβ.2⟩, h⟩).not_gt ht.2
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hT.2, hend, fun t ht h => hne ⟨t, ⟨ht.1, ht.2.le⟩, h⟩⟩
  obtain ⟨T', hT', hT0⟩ : ∃ T' ∈ Ioo T β, 0 < (value (M.run T')).re := by
    have h1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] β, 0 < (value (M.run t)).re := (hre β hβ).eventually (lt_mem_nhds hβ0)
    have h2 : ∀ᶠ t in 𝓝[<] β, t ∈ Ioo T β := Ioo_mem_nhdsLT hTβ
    have h3 : ∀ᶠ t in 𝓝[<] β, 0 < (value (M.run t)).re := by
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, h2] with t ht ht2
      exact ht ⟨hT.1.trans ht2.1.le, ht2.2.le.trans hβ.2⟩
    obtain ⟨t, h4, h5⟩ := (h2.and h3).exists
    exact ⟨t, h4, h5⟩
  have hT1 : T' ∈ Ioo (0 : ℝ) 1 := ⟨hT.1.trans_lt hT'.1, hT'.2.trans_le hβ.2⟩
  have hrun := N79_1Gwg.run_left hm hstr (Ioo_subset_Icc_self hT1)
  refine ⟨T', ⟨hT'.1, hT1.2⟩, N4_5B.simple_part hM.1 le_rfl hT1.1 hT1.2.le, ?_, ?_, ?_,
    N79_1Clo.follows_move hI hK e hM.1 hF hstr hT1 fun t ht => hβoff t ⟨ht.1, ht.2.trans_lt hT'.2⟩⟩
  · rw [part_start]; exact hM.2.1
  · rw [part_finish, ← hrun.2]; exact ⟨_, ⟨hT0, hrun.1.2⟩, rfl⟩
  · rw [part_tr M le_rfl hT1.1.le hT1.2.le]
    exact (image_mono (Icc_subset_Icc le_rfl hT1.2.le)).trans hstr

/-- **The same stopped line.** -/
theorem stop_same (hI : I.marked) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points I.window) {x y : Fld I.window} (hx : Runs p I second n x)
    (hy : Runs p I second n y) (e : restrictField (N79_1Clo.off I K) x = restrictField (N79_1Clo.off I K) y) (i : ℕ)
    (hoff : ∀ v ∈ (stopAt p I second n i x).trace, I.logPoint (value v) ∉ pt '' K) : stopAt p I second n i y = stopAt p I second n i x := by
  obtain ⟨hL, ⟨M, hM, ⟨w, hw, hw'⟩, hF⟩, hpre⟩ := hx
  obtain ⟨hL', -, hpre'⟩ := hy
  unfold stopAt at hoff ⊢
  set L := mover p I second n x
  set L' := mover p I second n y
  set l : ℝ := I.modulus - 1 / ((n : ℝ) + 1) with hl
  have hlt : l < w.re := by
    rw [hw', hl]; push_cast
    have : 1 / ((n : ℝ) + 1 + 1) < 1 / ((n : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  obtain ⟨v, hv, hv'⟩ := hL.2.1
  have hend : (value (L.run 1)).re = l := by have : L.run 1 = pt v := hv; rw [this]; exact hv'
  have hMend : (value (M.run 1)).re = w.re := by have : M.run 1 = pt w := hw; rw [this]; rfl
  -- the line is an initial piece of the longer one
  obtain ⟨T, hT, hTL⟩ : L.Prefix M := (hpre L M hL.1 hM).resolve_right fun ⟨t, ht, h1⟩ => by
    have h2 : M.run 1 = L.run t := by have := congrArg Curve.finish h1; rw [part_finish] at this; exact this.symm
    rw [h2] at hMend
    rcases ht.2.lt_or_eq with h3 | h3
    · have := hL.2.2 t ⟨ht.1, h3⟩; rw [hMend] at this; exact absurd this (not_lt.2 hlt.le)
    · rw [h3, hend] at hMend; exact hlt.ne hMend
  have hLrun : ∀ t ∈ Icc (0 : ℝ) 1, L.run t = M.run (T * t) := fun t ht => by rw [← hTL, N48_3Fin.part_run M hT ht]
  have hTl : (value (M.run T)).re = l := by rw [← hend, hLrun 1 ⟨zero_le_one, le_rfl⟩, mul_one]
  have hT1 : T < 1 := lt_of_le_of_ne hT.2 fun h => by rw [h, hMend] at hTl; exact hlt.ne' hTl
  have hr := first_mem L (ball i)
  set r := L.firstTime (ball i) with hrd
  have hTr : T * r ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg hT.1 hr.1, by nlinarith [hT.1, hr.2]⟩
  obtain ⟨T', hT', hN⟩ := line_beyond hI hK hKU e hM hF hTr fun t ht => by
    rw [through_trace] at hoff
    rcases hr.1.eq_or_lt with h0 | h0
    · have h1 : t = 0 := le_antisymm (by have := ht.2; rwa [← h0, mul_zero] at this) ht.1
      rw [h1, ← mul_zero T, ← hLrun 0 ⟨le_rfl, zero_le_one⟩]
      exact hoff _ ⟨0, ⟨le_rfl, hr.1⟩, rfl⟩
    · rcases hT.1.eq_or_lt with h2 | h2
      · have h1 : t = 0 := le_antisymm (by have := ht.2; rwa [← h2, zero_mul] at this) ht.1
        rw [h1, ← mul_zero T, ← hLrun 0 ⟨le_rfl, zero_le_one⟩]
        exact hoff _ ⟨0, ⟨le_rfl, hr.1⟩, rfl⟩
      · have h3 : t / T ∈ Icc 0 r := ⟨div_nonneg ht.1 h2.le, (div_le_iff₀' h2).2 ht.2⟩
        rw [← mul_div_cancel₀ t h2.ne', ← hLrun _ ⟨h3.1, h3.2.trans hr.2⟩]
        exact hoff _ ⟨_, h3, rfl⟩
  have hT0 : 0 < T' := hTr.1.trans_lt hT'.1
  have hTI : T' ∈ Icc (0 : ℝ) 1 := ⟨hT0.le, hT'.2.le⟩
  have hbelow : ∀ t ∈ Ico (0 : ℝ) T, (value (M.run t)).re < l := fun t ht => by
    have hT2 : 0 < T := ht.1.trans_lt ht.2
    have h3 : t / T ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT2.le, (div_lt_one hT2).2 ht.2⟩
    have := hL.2.2 _ h3
    rwa [hLrun _ ⟨h3.1, h3.2.le⟩, mul_div_cancel₀ t hT2.ne'] at this
  obtain ⟨v₂, hv₂, hv₂'⟩ := hL'.2.1
  have hend' : (value (L'.run 1)).re = l := by have : L'.run 1 = pt v₂ := hv₂; rw [this]; exact hv₂'
  rcases hpre' _ L' hN hL'.1 with ⟨q, hq, h1⟩ | ⟨q, hq, h1⟩
  · -- the piece is an initial piece of the second line
    have hrun : ∀ t ∈ Icc (0 : ℝ) 1, M.run (T' * t) = L'.run (q * t) := fun t ht => by
      rw [← N48_3Fin.part_run M hTI ht, ← h1, N48_3Fin.part_run L' hq ht]
    by_cases hhit : L.run r ∈ ball i
    · have hu : T * r / T' ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hTr.1 hT0.le, (div_le_one hT0).2 hT'.1.le⟩
      have hMr : M.run (T * r) ∈ ball i := by rw [← hLrun r hr]; exact hhit
      have e1 : (M.part 0 T').through (ball i) = M.through (ball i) := through_part (isClosed_ball i) hTI ⟨hTr.1, hT'.1.le⟩ hMr
      have e2 : L.through (ball i) = M.through (ball i) := by
        rw [← hTL]; exact through_part (isClosed_ball i) hT ⟨hTr.1, mul_le_of_le_one_right hT.1 hr.2⟩ hMr
      have e3 : (L'.part 0 q).through (ball i) = L'.through (ball i) := by
        refine through_part (isClosed_ball i) hq (u := q * (T * r / T')) ⟨mul_nonneg hq.1 hu.1, mul_le_of_le_one_right hq.1 hu.2⟩ ?_
        rw [← hrun _ hu, mul_div_cancel₀ _ hT0.ne']; exact hMr
      rw [← e3, h1, e1, e2]
    · -- the ball is not met: then the piece passes the level
      exfalso
      have hr1 : r = 1 := by
        by_contra h2
        refine hhit ?_
        have h3 : ∃ t ∈ Icc (0 : ℝ) 1, L.run t ∈ ball i := by
          by_contra h4
          push Not at h4
          exact h2 ((N79_1Cross.firstTime_eq_one L _).2 fun t ht h5 => absurd h5 (h4 t ht))
        obtain ⟨t, ht, h4⟩ := h3
        exact (first_hit (isClosed_ball i) ht h4).1
      rw [hr1, mul_one] at hT'
      have hu : T / T' ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hT.1 hT0.le, (div_lt_one hT0).2 hT'.1⟩
      have h2 := hrun _ ⟨hu.1, hu.2.le⟩
      rw [mul_div_cancel₀ _ hT0.ne'] at h2
      have h3 := hL'.2.2 (q * (T / T')) ⟨mul_nonneg hq.1 hu.1, by nlinarith [hq.2, hu.1, hu.2, hq.1]⟩
      rw [← h2, hTl] at h3
      exact lt_irrefl _ h3
  · -- the second line is an initial piece: both end at the first visit of the level
    have h2 : L' = M.part 0 (T' * q) := by
      rw [← h1, N50_2Fin.TailE.part_part M hTI ⟨le_rfl, zero_le_one⟩ hq, mul_zero]
    have hs : T' * q ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hT0.le hq.1, by nlinarith [hq.2, hTI.2, hT0]⟩
    have hrun' : ∀ t ∈ Icc (0 : ℝ) 1, L'.run t = M.run (T' * q * t) := fun t ht => by rw [h2, N48_3Fin.part_run M hs ht]
    have h3 : (value (M.run (T' * q))).re = l := by rw [← hend', hrun' 1 ⟨zero_le_one, le_rfl⟩, mul_one]
    have h4 : T ≤ T' * q := not_lt.1 fun h => (hbelow _ ⟨hs.1, h⟩).ne h3
    have h5 : T' * q ≤ T := by
      by_contra h
      have h6 := not_le.1 h
      have h7 : 0 < T' * q := hT.1.trans_lt h6
      have h8 : T / (T' * q) ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hT.1 h7.le, (div_lt_one h7).2 h6⟩
      have h9 := hL'.2.2 _ h8
      rw [hrun' _ ⟨h8.1, h8.2.le⟩, mul_div_cancel₀ _ h7.ne', hTl] at h9
      exact lt_irrefl _ h9
    rw [h2, le_antisymm h5 h4, hTL]

/-- **The held line and the stopped line are a local set.** -/
theorem pairLocStep_of (hMov : MoverStep) : PairLocStep := by
  intro p hp hL I hI hs hma second n i hn E hE
  have hlin := hL I hI hs
  have hℓ : AEMeasurable (line p I second) (I.gaussian p) := aemeasurable_line hlin
  have hS : AEMeasurable (stopAt p I second n i) (I.gaussian p) :=
    (N37_3.measurable_through (isClosed_ball i)).comp_aemeasurable (hMov p hp hL I hI hs hma second n hn)
  have hfine : ∀ᵐ h ∂I.gaussian p, Fine p I second h ∧ Runs p I second n h := by
    filter_upwards [line_alt hlin second, nearGraphs_of N79_1.nearLines p I hp hL hI hs, hlin.2.2.2.2.1, runs_ae hp hL hI hs second hn] with h h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  refine localMean_of_same hp hI ((measurable_seenTwo hI second hE).comp_aemeasurable (hℓ.prodMk hS)) (fun h => seenTwo_le E _ _) hfine
    fun {K} hK hKU {x y} hx hy e hw => ?_
  show seenTwo I second E (line p I second y) (stopAt p I second n i y) = seenTwo I second E (line p I second x) (stopAt p I second n i x)
  by_cases h1 : (line p I second x, stopAt p I second n i x) ∈ E ∧ line p I second x ∈ Law.lands I second
  · have h2 : seenTwo I second E (line p I second x) (stopAt p I second n i x) = offTwo I (line p I second x) (stopAt p I second n i x) := ite_eq_left h1
    have hw : K ⊆ points (seenTwo I second E (line p I second x) (stopAt p I second n i x)) := hw
    rw [h2] at hw
    have hout : ∀ v ∈ (line p I second x).trace ∪ (stopAt p I second n i x).trace, I.logPoint (value v) ∉ pt '' K := by
      rintro v hv ⟨z, hz, e'⟩
      exact (interior_subset (s := pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' ((line p I second x).trace ∪ (stopAt p I second n i x).trace)))
        (hw hz)).2 ⟨v, hv, e'.symm⟩
    have hG := graph_of_lands hI hx.1.1 h1.2
    have hG' := graph_move hI hK e hG (hx.1.2.1 _ _ hG) fun t ht => hout _ (Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
    have hy' : I.graphAt p y (!second) (line p I second y) := hy.1.1.resolve_right fun h => h.2 _ hG'
    rw [hy.1.2.2 _ _ _ hy' hG', stop_same hI hK hKU hx.2 hy.2 e i fun v hv => hout v (Or.inr hv)]
  · have h2 : seenTwo I second E (line p I second x) (stopAt p I second n i x) = ⊥ := ite_eq_right h1
    have hw : K ⊆ points (seenTwo I second E (line p I second x) (stopAt p I second n i x)) := hw
    rw [h2] at hw
    obtain rfl : K = ∅ := subset_empty_iff.1 hw
    rw [eq_of_restrict_empty e]

end IGBlueprint.Lib.N79_1RulPst

import IGBlueprint.Lib.PrintedP4UnionLaw

/-!
# The two stops of a line near a point

The first stop is a fixed rational time. The second is the first later time at which the line is at
a given distance from a given point. Both are cut at the lifetime. Both are read from the past of
the line, both are measurable, and between them the line stays in a closed disk.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal NNRat

namespace IGBlueprint.PrintedIV.BdryTip

open IGBlueprint IGBlueprint.PrintedIV

variable {Ω : Type} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} {q0 : ℚ≥0} {c : ℂ} {r : ℝ} {ω : Ω}

/-- The fixed time, cut at the lifetime. -/
def tipStart (q0 : ℚ≥0) (ζ : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ := min ((q0 : ℝ≥0) : ℝ≥0∞) (ζ ω)

/-- The times after the fixed time at which the line is at distance at least `r` from `c`. -/
def farTimes (q0 : ℚ≥0) (c : ℂ) (r : ℝ) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : Set ℝ≥0 :=
  {s | (q0 : ℝ≥0) ≤ s ∧ (s : ℝ≥0∞) ≤ ζ ω ∧ r ≤ dist (η ω s) c}

/-- The first of those times, cut at the lifetime. -/
def tipExit (q0 : ℚ≥0) (c : ℂ) (r : ℝ) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  min (ζ ω) (sInf ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' farTimes q0 c r η ζ ω))

/-- The test on rational times which says that the line was far enough before time `t`. -/
def FarRat (q0 : ℚ≥0) (c : ℂ) (r : ℝ) (p : ℚ≥0 → ℂ) (t : ℝ≥0∞) : Prop :=
  ((q0 : ℝ≥0) : ℝ≥0∞) ≤ t ∧ ∀ m : ℕ, ∃ q : ℚ≥0, (q0 : ℝ≥0) ≤ (q : ℝ≥0) ∧
    ((q : ℝ≥0) : ℝ≥0∞) ≤ t ∧ r - 1 / (m + 1) < dist (p q) c

theorem tipStart_le : tipStart q0 ζ ω ≤ ζ ω := min_le_right _ _

theorem tipExit_le : tipExit q0 c r η ζ ω ≤ ζ ω := min_le_left _ _

theorem tipStart_le_tipExit : tipStart q0 ζ ω ≤ tipExit q0 c r η ζ ω := by
  refine le_min (min_le_right _ _) (le_sInf ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact (min_le_left _ _).trans (ENNReal.coe_le_coe.2 hs.1)

theorem tipExit_le_of_mem {s : ℝ≥0} (hs : s ∈ farTimes q0 c r η ζ ω) :
    tipExit q0 c r η ζ ω ≤ s :=
  (min_le_right _ _).trans (sInf_le ⟨s, hs, rfl⟩)

/-- Before the lifetime the second stop has passed exactly when a far time has passed. -/
theorem tipExit_le_iff (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ ω) :
    tipExit q0 c r η ζ ω ≤ t ↔ ∃ s ∈ farTimes q0 c r η ζ ω, s ≤ t := by
  refine ⟨fun h => ?_, fun ⟨s, hs, hst⟩ => (tipExit_le_of_mem hs).trans (ENNReal.coe_le_coe.2 hst)⟩
  have hI : sInf ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' farTimes q0 c r η ζ ω) ≤ t := by
    rcases min_le_iff.1 h with h1 | h1
    · exact absurd h1 (not_le.2 ht)
    · exact h1
  obtain ⟨t', htt', ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htt : t < t' := ENNReal.coe_lt_coe.1 htt'
  have hsub : Icc (q0 : ℝ≥0) t' ⊆ {s | (s : ℝ≥0∞) ≤ ζ ω} := fun s hs =>
    (ENNReal.coe_le_coe.2 hs.2).trans ht'.le
  set K : Set ℝ≥0 := Icc (q0 : ℝ≥0) t' ∩ (fun s => dist (η ω s) c) ⁻¹' Ici r with hK
  have hKc : IsCompact K := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    have hd : ContinuousOn (fun s => dist (η ω s) c) (Icc (q0 : ℝ≥0) t') := fun s hs =>
      ((hc.mono hsub) s hs).dist continuousWithinAt_const
    exact hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hfar : ∀ s ∈ farTimes q0 c r η ζ ω, s ≤ t' → s ∈ K := fun s hs h' =>
    ⟨⟨hs.1, h'⟩, hs.2.2⟩
  have hne : K.Nonempty := by
    obtain ⟨u, ⟨s, hs, rfl⟩, hu⟩ := sInf_lt_iff.1 (hI.trans_lt htt')
    exact ⟨s, hfar s hs (ENNReal.coe_lt_coe.1 hu).le⟩
  obtain ⟨m, hm⟩ := hKc.exists_isLeast hne
  have hmI : (m : ℝ≥0∞) ≤ sInf ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' farTimes q0 c r η ζ ω) := by
    refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s t' with h' | h'
    · exact ENNReal.coe_le_coe.2 (hm.2 (hfar s hs h'))
    · exact ENNReal.coe_le_coe.2 (hm.1.1.2.trans h')
  exact ⟨m, ⟨hm.1.1.1, hsub hm.1.1, hm.1.2⟩, ENNReal.coe_le_coe.1 (hmI.trans hI)⟩

/-- A far time has passed exactly when the test on rational times succeeds. -/
theorem exists_far_iff (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ ω) :
    (∃ s ∈ farTimes q0 c r η ζ ω, s ≤ t) ↔
      FarRat q0 c r (fun q => η ω ((q : ℝ≥0))) (t : ℝ≥0∞) := by
  have hsub : Icc (q0 : ℝ≥0) t ⊆ {s | (s : ℝ≥0∞) ≤ ζ ω} := fun s hs =>
    (ENNReal.coe_le_coe.2 hs.2).trans ht.le
  have hcd : ContinuousOn (fun s => dist (η ω s) c) (Icc (q0 : ℝ≥0) t) :=
    fun s hs => ((hc.mono hsub) s hs).dist continuousWithinAt_const
  constructor
  · rintro ⟨s, ⟨hqs, _, hfar⟩, hst⟩
    refine ⟨ENNReal.coe_le_coe.2 (hqs.trans hst), fun m => ?_⟩
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    rcases hqs.eq_or_lt with h0 | h0
    · refine ⟨q0, le_rfl, ENNReal.coe_le_coe.2 (hqs.trans hst), ?_⟩
      show r - 1 / ((m : ℝ) + 1) < dist (η ω ((q0 : ℝ≥0))) c
      rw [h0]
      linarith
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 (hcd s ⟨hqs, hst⟩) _ hm
    have h0' : (((q0 : ℝ≥0)) : ℝ) < s := NNReal.coe_lt_coe.2 h0
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn
      (max_lt h0' (sub_lt_self (s : ℝ) hδ))
    have hu0 : (0 : ℝ) ≤ u :=
      ((q0 : ℝ≥0).coe_nonneg.trans (le_max_left _ _)).trans hu1.le
    have hcast : ((((Rat.toNNRat u : ℚ≥0)) : ℝ≥0) : ℝ) = u := by
      have h1 : ((Rat.toNNRat u : ℚ≥0) : ℚ) = u :=
        Rat.coe_toNNRat u (by exact_mod_cast hu0)
      have h2 := map_nnratCast NNReal.toRealHom (Rat.toNNRat u)
      rw [← Rat.cast_nnratCast, h1] at h2
      exact h2
    have hq0u : (q0 : ℝ≥0) ≤ ((Rat.toNNRat u : ℚ≥0) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, hcast]
      exact (le_max_left _ _).trans hu1.le
    have hus : ((Rat.toNNRat u : ℚ≥0) : ℝ≥0) ≤ s := by
      rw [← NNReal.coe_le_coe, hcast]
      exact hu2.le
    refine ⟨Rat.toNNRat u, hq0u, ENNReal.coe_le_coe.2 (hus.trans hst), ?_⟩
    have hd : dist (((Rat.toNNRat u : ℚ≥0)) : ℝ≥0) s < δ := by
      rw [NNReal.dist_eq, hcast, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu2.le)]
      have := (le_max_right _ _).trans_lt hu1
      linarith
    have h2 := hδc ⟨hq0u, hus.trans hst⟩ hd
    rw [Real.dist_eq, abs_lt] at h2
    linarith [h2.1]
  · rintro ⟨hqt, hall⟩
    have hqt' : (q0 : ℝ≥0) ≤ t := ENNReal.coe_le_coe.1 hqt
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hqt') hcd
    refine ⟨s, ⟨hs.1, hsub hs, ?_⟩, hs.2⟩
    by_contra hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
    obtain ⟨q, hq0, hqt2, hq⟩ := hall m
    have h1 : dist (η ω (q : ℝ≥0)) c ≤ dist (η ω s) c :=
      hmax ⟨hq0, ENNReal.coe_le_coe.1 hqt2⟩
    linarith

/-- The set of pasts at time `t` for which the first stop has passed. -/
def startSet (q0 : ℚ≥0) (t : ℝ≥0∞) : Set (ℝ≥0∞ × (ℚ≥0 → ℂ)) :=
  {p | ((q0 : ℝ≥0) : ℝ≥0∞) ≤ t ∨ p.1 ≤ t}

/-- The set of pasts at time `t` for which the second stop has passed. -/
def exitSet (q0 : ℚ≥0) (c : ℂ) (r : ℝ) (t : ℝ≥0∞) : Set (ℝ≥0∞ × (ℚ≥0 → ℂ)) :=
  {p | p.1 ≤ t ∨ FarRat q0 c r p.2 t}

theorem measurableSet_startSet (t : ℝ≥0∞) : MeasurableSet (startSet q0 t) :=
  (MeasurableSet.const _).union (measurableSet_le measurable_fst measurable_const)

theorem measurableSet_farRat {X : Type*} [MeasurableSpace X] (p : X → ℚ≥0 → ℂ)
    (hp : ∀ q, Measurable fun x => p x q) (t : ℝ≥0∞) :
    MeasurableSet {x | FarRat q0 c r (p x) t} := by
  unfold FarRat
  simp only [setOf_and, setOf_forall, setOf_exists]
  refine (MeasurableSet.const _).inter ?_
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => ?_
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  exact measurableSet_lt measurable_const ((hp q).dist measurable_const)

theorem measurableSet_exitSet (t : ℝ≥0∞) : MeasurableSet (exitSet q0 c r t) :=
  (measurableSet_le measurable_fst measurable_const).union
    (measurableSet_farRat Prod.snd (fun q => (measurable_pi_apply q).comp measurable_snd) t)

theorem tipStart_le_iff_past (t : ℝ≥0∞) :
    tipStart q0 ζ ω ≤ t ↔ linePast η ζ t ω ∈ startSet q0 t := by
  have h1 : (linePast η ζ t ω).1 ≤ t ↔ ζ ω ≤ t := by
    simp only [linePast]
    split_ifs with h
    · exact Iff.rfl
    · exact ⟨fun h' => le_trans le_top h', fun h' => absurd h' h⟩
  simp only [tipStart, startSet, mem_setOf_eq, min_le_iff, h1]

theorem tipExit_le_iff_past (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) (t : ℝ≥0∞) :
    tipExit q0 c r η ζ ω ≤ t ↔ linePast η ζ t ω ∈ exitSet q0 c r t := by
  by_cases hζ : ζ ω ≤ t
  · refine iff_of_true (tipExit_le.trans hζ) (Or.inl ?_)
    simp only [linePast, if_pos hζ]
    exact hζ
  have ht : t ≠ ⊤ := fun h => hζ (h ▸ le_top)
  obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.1 ht
  change tipExit q0 c r η ζ ω ≤ (s : ℝ≥0∞) ↔ _
  have hs : (s : ℝ≥0∞) < ζ ω := not_le.1 hζ
  rw [tipExit_le_iff hc hs, exists_far_iff hc hs]
  have h1 : ¬ (linePast η ζ (s : ℝ≥0∞) ω).1 ≤ (s : ℝ≥0∞) := by
    intro h
    have h' : (if ζ ω ≤ (s : ℝ≥0∞) then ζ ω else ⊤) ≤ (s : ℝ≥0∞) := h
    rw [if_neg (not_le.2 hs), top_le_iff] at h'
    exact ENNReal.coe_ne_top h'
  have h2 : ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ (s : ℝ≥0∞) →
      (linePast η ζ (s : ℝ≥0∞) ω).2 q = η ω (q : ℝ≥0) := by
    intro q hq
    simp only [linePast, min_eq_left hq, min_eq_left (hq.trans hs.le), ENNReal.toNNReal_coe]
  have h3 : FarRat q0 c r (fun q => η ω (q : ℝ≥0)) (s : ℝ≥0∞) ↔
      FarRat q0 c r (linePast η ζ (s : ℝ≥0∞) ω).2 (s : ℝ≥0∞) := by
    refine and_congr_right fun _ => forall_congr' fun m => exists_congr fun q =>
      and_congr_right fun _ => and_congr_right fun hq => ?_
    rw [h2 q hq]
  exact h3.trans ⟨Or.inr, fun h => h.resolve_left h1⟩

/-- The second stop from the test at rational times. -/
theorem tipExit_eq_iInf (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) :
    tipExit q0 c r η ζ ω = min (ζ ω) (⨅ u : ℚ≥0,
      if FarRat q0 c r (fun q => η ω (q : ℝ≥0)) ((u : ℝ≥0) : ℝ≥0∞) ∧
          ((u : ℝ≥0) : ℝ≥0∞) < ζ ω then ((u : ℝ≥0) : ℝ≥0∞) else ⊤) := by
  have key : ∀ u : ℚ≥0, ((u : ℝ≥0) : ℝ≥0∞) < ζ ω →
      (tipExit q0 c r η ζ ω ≤ ((u : ℝ≥0) : ℝ≥0∞) ↔
        FarRat q0 c r (fun q => η ω (q : ℝ≥0)) ((u : ℝ≥0) : ℝ≥0∞)) := fun u hu =>
    (tipExit_le_iff hc hu).trans (exists_far_iff hc hu)
  refine le_antisymm (le_min tipExit_le (le_iInf fun u => ?_)) ?_
  · split_ifs with h
    · exact (key u h.2).2 h.1
    · exact le_top
  · by_contra hlt
    obtain ⟨v, hv0, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
    have hcast : (((Rat.toNNRat v : ℚ≥0)) : ℝ≥0) = Real.toNNReal (v : ℝ) := by
      have h3 : ((Rat.toNNRat v : ℚ≥0) : ℚ) = v := Rat.coe_toNNRat v hv0
      apply NNReal.eq
      have h4 := map_nnratCast NNReal.toRealHom (Rat.toNNRat v)
      rw [← Rat.cast_nnratCast, h3] at h4
      rw [Real.coe_toNNReal _ (by exact_mod_cast hv0)]
      exact h4
    rw [← hcast] at h1 h2
    have hu := h2.trans_le (min_le_left _ _)
    have h4 := (key _ hu).1 h1.le
    exact absurd (h2.trans_le ((min_le_right _ _).trans (iInf_le _ (Rat.toNNRat v))))
      (by rw [if_pos ⟨h4, hu⟩]; exact lt_irrefl _)

theorem aemeasurable_tipExit [MeasurableSpace Ω] {P : Measure Ω} (hζ : Measurable ζ)
    (η' : Ω → ℝ≥0 → ℂ) (hη' : ∀ t, Measurable fun ω => η' ω t)
    (heq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω → η' ω s = η ω s)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) :
    AEMeasurable (tipExit q0 c r η ζ) P := by
  set g : Ω → ℝ≥0∞ := fun ω => min (ζ ω) (⨅ u : ℚ≥0,
    if FarRat q0 c r (fun q => η' ω (q : ℝ≥0)) ((u : ℝ≥0) : ℝ≥0∞) ∧
        ((u : ℝ≥0) : ℝ≥0∞) < ζ ω then ((u : ℝ≥0) : ℝ≥0∞) else ⊤) with hg
  have hgm : Measurable g := by
    refine hζ.min (Measurable.iInf fun u => ?_)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_farRat (fun ω q => η' ω (q : ℝ≥0)) (fun q => hη' _) _).inter
      (measurableSet_lt measurable_const hζ)
  refine ⟨g, hgm, ?_⟩
  filter_upwards [heq, hc] with ω hω hcω
  rw [tipExit_eq_iInf hcω, hg]
  refine congrArg (min (ζ ω)) (iInf_congr fun u => if_congr ?_ rfl rfl)
  refine and_congr_left fun hu => and_congr_right fun _ => forall_congr' fun m =>
    exists_congr fun q => and_congr_right fun _ => and_congr_right fun hq => ?_
  dsimp only
  rw [hω _ (hq.trans hu.le)]

/-- Up to the second stop the line is either before the first stop or in the closed disk. -/
theorem le_tipStart_or_mem_closedBall (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω})
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ tipExit q0 c r η ζ ω) :
    (s : ℝ≥0∞) ≤ tipStart q0 ζ ω ∨ η ω s ∈ closedBall c r := by
  by_cases h0 : (s : ℝ≥0∞) ≤ tipStart q0 ζ ω
  · exact Or.inl h0
  refine Or.inr ?_
  have hsζ : (s : ℝ≥0∞) ≤ ζ ω := hs.trans tipExit_le
  have hq0s : (q0 : ℝ≥0) < s := by
    refine ENNReal.coe_lt_coe.1 (not_le.1 fun h => h0 (le_min h hsζ))
  have hsub : Icc (q0 : ℝ≥0) s ⊆ {u | (u : ℝ≥0∞) ≤ ζ ω} := fun u hu =>
    (ENNReal.coe_le_coe.2 hu.2).trans hsζ
  have hin : ∀ u ∈ Ico (q0 : ℝ≥0) s, dist (η ω u) c ≤ r := by
    intro u hu
    refine (not_le.1 fun h => ?_).le
    have h1 := hs.trans (tipExit_le_of_mem (q0 := q0) (c := c) (r := r) (η := η) (ζ := ζ) (ω := ω)
      (s := u) ⟨hu.1, hsub ⟨hu.1, hu.2.le⟩, h⟩)
    exact (not_lt.2 (ENNReal.coe_le_coe.1 h1)) hu.2
  have hcl : closure (Ico (q0 : ℝ≥0) s) = Icc (q0 : ℝ≥0) s := closure_Ico hq0s.ne
  have h2 : ContinuousOn (fun u => dist (η ω u) c) (closure (Ico (q0 : ℝ≥0) s)) := by
    rw [hcl]
    exact fun u hu => ((hc.mono hsub) u hu).dist continuousWithinAt_const
  exact le_on_closure hin h2 continuousOn_const (hcl ▸ right_mem_Icc.2 hq0s.le)

end IGBlueprint.PrintedIV.BdryTip

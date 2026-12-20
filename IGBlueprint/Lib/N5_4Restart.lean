import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N15_1RetD
import IGBlueprint.Lib.N6_3Past
import IGBlueprint.Lib.N17_2Window

/-!
# Node 5.4, (R2): the reduction to an unforced launch

IG.tex 2199-2216: "In general take a small half-disk in the tube and launch neighborhood …
both support gaps are positive by zero occupation. Unzip there. This gives an unforced launch
… Apply the preceding result in the new chart conditionally on this prefix and integrate."

* `CLQ`: a countable (hence measurable) form of a confined landing, squeezed between the
  confined landings of a smaller and of a larger corridor (`clq_of`, `confinedLanding_of_clq`).
* `smallEvent`: positive gaps, a small driver and marks near their start at a fixed time; a past
  event of positive probability at arbitrarily small rational times (`exists_smallEvent_pos`).
* `RestartTransfer`: the deterministic step of the new chart (a confined landing of the
  restarted path in a shrunken corridor is one of the whole path).
* `fixedCorridor_of_unforced`: (R2), the right side for every ready word from the unforced
  words and `RestartTransfer`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4

open IGBlueprint IGBlueprint.Lib.StageMarkov

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### Real points from rational ones -/

/-- A closed condition holding at the rational times of `(s, b)` holds at `s`. -/
theorem mem_of_rat_above {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    {F : Set X} (hF : IsClosed F) {s b : ℝ} (hsb : s < b)
    (h : ∀ r : ℚ, s < r → (r : ℝ) < b → f r ∈ F) : f s ∈ F := by
  set S : Set ℝ := Ioo s b ∩ range ((↑) : ℚ → ℝ) with hS
  have hcl : s ∈ closure S := by
    have h1 : Ioo s b ⊆ closure S := Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
    have h2 : s ∈ closure (Ioo s b) := by
      rw [closure_Ioo hsb.ne]
      exact ⟨le_rfl, hsb.le⟩
    exact closure_minimal h1 isClosed_closure h2
  have hmem := hf.continuousAt.continuousWithinAt.mem_closure_image hcl
  refine closure_minimal ?_ hF hmem
  rintro _ ⟨x, ⟨hx, r, rfl⟩, rfl⟩
  exact h r hx.1 hx.2

/-! ### A countable form of a confined landing -/

/-- A countable form of a confined landing in the closed landing set `K` and the closed tube
`FT`, with real visits before the landing in the open set `U₀`. -/
def CLQ (K FT U₀ : Set Sph) (c : Curve) : Prop :=
  ∃ m : ℕ, ∀ j : ℕ, ∃ q : ℚ, 1 / ((m : ℝ) + 1) ≤ q ∧ (q : ℝ) ≤ 1 ∧
    infDist (c.run q) K < 1 / ((j : ℝ) + 1) ∧
    (∀ s : ℚ, 0 ≤ (s : ℝ) → (s : ℝ) ≤ q → c.run s ∈ FT) ∧
    (halfᶜ \ U₀ = ∅ ∨ ∀ n : ℕ, ∃ k : ℕ, ∀ s : ℚ, 1 / ((n : ℝ) + 1) < s →
      (s : ℝ) < q - 1 / ((n : ℝ) + 1) → 1 / ((k : ℝ) + 1) ≤ infDist (c.run s) (halfᶜ \ U₀))

theorem measurableSet_CLQ (K FT U₀ : Set Sph) (hFT : IsClosed FT) :
    MeasurableSet {c : Curve | CLQ K FT U₀ c} := by
  have hd : ∀ (G : Set Sph) (s : ℝ), Measurable fun c : Curve => infDist (c.run s) G :=
    fun G s => (continuous_infDist_pt G).measurable.comp (N1_1.measurable_run s)
  have hm : ∀ s : ℝ, Measurable fun c : Curve => c.run s ∈ FT := fun s =>
    measurableSet_setOf.1 (N1_1.measurable_run s hFT.measurableSet)
  refine measurableSet_setOf.2 ?_
  unfold CLQ
  refine Measurable.exists fun m : ℕ => Measurable.forall fun j : ℕ =>
    Measurable.exists fun q : ℚ => measurable_const.and (measurable_const.and
      ((measurableSet_setOf.1 (measurableSet_lt (hd K q) measurable_const)).and
      ((Measurable.forall fun s : ℚ => measurable_const.imp (measurable_const.imp (hm s))).and
      (measurable_const.or (Measurable.forall fun n : ℕ => Measurable.exists fun k : ℕ =>
        Measurable.forall fun s : ℚ => measurable_const.imp (measurable_const.imp
          (measurableSet_setOf.1 (measurableSet_le measurable_const (hd _ s)))))))))

theorem isClosed_bad {U₀ : Set Sph} (hU₀ : IsOpen U₀) : IsClosed (halfᶜ \ U₀) :=
  (N17_2Far.isOpen_half.isClosed_compl).inter hU₀.isClosed_compl

/-- **A countable landing is a confined landing.** -/
theorem confinedLanding_of_clq {K FT U₀ : Set Sph} {J : Set ℝ} {T U : Region}
    (hK : IsClosed K) (hKne : K.Nonempty) (hKJ : K ⊆ realPt '' J) (hFT : IsClosed FT)
    (hFTT : FT ⊆ T) (hU₀ : IsOpen U₀) (hUU : U₀ ⊆ U) {c : Curve} (h : CLQ K FT U₀ c) :
    ConfinedLanding c J T U False := by
  obtain ⟨m, hm⟩ := h
  choose q hq1 hq2 hqK hqT hqU using hm
  have hc := N17_2Window.continuous_run c
  have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨t, ht, φ, hφ, hlim⟩ := (isCompact_Icc (a := 1 / ((m : ℝ) + 1)) (b := 1)).tendsto_subseq
    (x := fun j => (q j : ℝ)) fun j => ⟨hq1 j, hq2 j⟩
  have ht0 : 0 < t := hm0.trans_le ht.1
  have hrun : Tendsto (fun j => c.run (q (φ j))) atTop (𝓝 (c.run t)) :=
    (hc.tendsto t).comp hlim
  -- the landing point
  have hland : c.run t ∈ K := by
    have hd : Tendsto (fun j => infDist (c.run (q (φ j))) K) atTop (𝓝 (infDist (c.run t) K)) :=
      ((continuous_infDist_pt K).tendsto _).comp hrun
    have hz : Tendsto (fun j => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hle : infDist (c.run t) K ≤ 0 :=
      le_of_tendsto_of_tendsto' hd hz fun j => (hqK (φ j)).le
    exact (hK.mem_iff_infDist_zero hKne).2 (le_antisymm hle infDist_nonneg)
  have hev : ∀ s < t, ∀ᶠ j in atTop, s < q (φ j) := fun s hs =>
    hlim.eventually (eventually_gt_nhds hs)
  refine ⟨t, ⟨ht0, ht.2⟩, hKJ hland, ?_, fun s hs hn => ?_, fun h => h.elim⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine hFTT ?_
    rcases hs.2.lt_or_eq with hst | rfl
    · obtain ⟨j, hj⟩ := (hev s hst).exists
      exact mem_of_rat_above hc hFT hj fun r hr1 hr2 =>
        hqT (φ j) r (hs.1.trans hr1.le) hr2.le
    · exact hFT.mem_of_tendsto hrun (Eventually.of_forall fun j =>
        hqT (φ j) (q (φ j)) (hm0.le.trans (hq1 _)) le_rfl)
  · refine hUU ?_
    by_contra hU
    have hbad : c.run s ∈ halfᶜ \ U₀ := ⟨hn, hU⟩
    obtain ⟨n, hn1⟩ := exists_nat_one_div_lt (lt_min hs.1 (half_pos (sub_pos.2 hs.2)))
    have hn1s : 1 / ((n : ℝ) + 1) < s := hn1.trans_le (min_le_left _ _)
    have hn1t : 1 / ((n : ℝ) + 1) < (t - s) / 2 := hn1.trans_le (min_le_right _ _)
    obtain ⟨j, hj⟩ := (hev (s + (t - s) / 2) (by linarith [hs.2])).exists
    rcases hqU (φ j) with he | hall
    · rw [he] at hbad
      exact hbad
    obtain ⟨k, hk⟩ := hall n
    have hF : IsClosed {y : Sph | 1 / ((k : ℝ) + 1) ≤ infDist y (halfᶜ \ U₀)} :=
      isClosed_le continuous_const (continuous_infDist_pt _)
    have hs' := mem_of_rat_above hc hF (b := q (φ j) - 1 / ((n : ℝ) + 1)) (by linarith)
      fun r hr1 hr2 => hk r (hn1s.trans hr1) hr2
    have h0 : infDist (c.run s) (halfᶜ \ U₀) = 0 := infDist_zero_of_mem hbad
    simp only [mem_ofPred_eq, h0] at hs'
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

/-- **A confined landing in a smaller corridor is a countable landing.** -/
theorem clq_of {K FT U₀ : Set Sph} {J : Set ℝ} {T U : Region} {d : Prop}
    (hJK : realPt '' J ⊆ K) (hTF : T ⊆ FT) (hUU : U ⊆ U₀) (hU₀ : IsOpen U₀) {c : Curve}
    (h : ConfinedLanding c J T U d) : CLQ K FT U₀ c := by
  obtain ⟨t, ht, hland, hT, hU, -⟩ := h
  have hc := N17_2Window.continuous_run c
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos ht.1)
  refine ⟨m, fun j => ?_⟩
  have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  have hg : ContinuousAt (fun s => infDist (c.run s) K) t :=
    ((continuous_infDist_pt K).comp hc).continuousAt
  have hgt : infDist (c.run t) K = 0 := infDist_zero_of_mem (hJK hland)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hg _ hj
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (half_lt_self ht.1) (sub_lt_self t hδ))
  have hqt2 : t / 2 < q := (le_max_left _ _).trans_lt hq1
  have hqd : t - δ < q := (le_max_right _ _).trans_lt hq1
  refine ⟨q, hm.le.trans hqt2.le, hq2.le.trans ht.2, ?_, fun s hs0 hsq => ?_, ?_⟩
  · have := hδg (show dist (q : ℝ) t < δ by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hq2)]; linarith)
    rw [hgt, Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at this
    exact this
  · exact hTF (hT ⟨s, ⟨hs0, hsq.trans hq2.le⟩, rfl⟩)
  · by_cases he : halfᶜ \ U₀ = ∅
    · exact Or.inl he
    right
    intro n
    have hG : IsClosed (halfᶜ \ U₀) := isClosed_bad hU₀
    have hGne : (halfᶜ \ U₀).Nonempty := nonempty_iff_ne_empty.2 he
    by_cases hI : 1 / ((n : ℝ) + 1) ≤ q
    · obtain ⟨s₀, hs₀, hmin⟩ := (isCompact_Icc (a := 1 / ((n : ℝ) + 1)) (b := (q : ℝ))).exists_isMinOn
        (nonempty_Icc.2 hI) (((continuous_infDist_pt _).comp hc).continuousOn)
      have hpos : 0 < infDist (c.run s₀) (halfᶜ \ U₀) := by
        refine (hG.notMem_iff_infDist_pos hGne).1 fun hb => hb.2 ?_
        have hs0 : 0 < s₀ := lt_of_lt_of_le (by positivity) hs₀.1
        exact hUU (hU s₀ ⟨hs0, hs₀.2.trans_lt hq2⟩ hb.1)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      refine ⟨k, fun s hs1 hs2 => hk.le.trans (hmin ⟨hs1.le, ?_⟩)⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · refine ⟨0, fun s hs1 hs2 => ?_⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exfalso
      linarith [not_le.1 hI]

/-! ### The small past event -/

/-- The data condition at the restart time: positive gaps and right marks within `m` of their
start. -/
def smallA (w : Word) (m : ℝ) : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)) :=
  {p | (∀ i, p.2.1 i < p.1) ∧ ∀ j, p.1 < p.2.2 j ∧ |p.2.2 j - p.1 - w.xR j| < m}

theorem measurableSet_smallA (w : Word) (m : ℝ) : MeasurableSet (smallA w m) := by
  have e : smallA w m =
      (⋂ i, {p : ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) | p.2.1 i < p.1}) ∩
        ⋂ j, ({p : ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) | p.1 < p.2.2 j} ∩
          {p | |p.2.2 j - p.1 - w.xR j| < m}) := by
    ext p
    simp [smallA, forall_and]
  have hL : ∀ i : Fin w.left.length, Measurable fun p :
      ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) => p.2.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hR : ∀ j : Fin w.right.length, Measurable fun p :
      ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) => p.2.2 j := fun j =>
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  rw [e]
  refine (MeasurableSet.iInter fun i => measurableSet_lt (hL i) measurable_fst).inter
    (MeasurableSet.iInter fun j => (measurableSet_lt measurable_fst (hR j)).inter ?_)
  exact measurableSet_lt (((hR j).sub measurable_fst).sub measurable_const).abs measurable_const

/-- **The small past event** at the rational time `q`: alive at `q`, positive gaps, right marks
within `m` of their start, and a driver bounded by `ε` at the rational times of `[0, q]`. -/
def smallEvent (w : Word) (q : ℚ) (ε m : ℝ) : Set Stage :=
  {a | (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life ∧
    (a.W (q : ℝ).toNNReal, fun i => a.toDrive.left w i (q : ℝ).toNNReal,
      fun j => a.toDrive.right w j (q : ℝ).toNNReal) ∈ smallA w m} ∩
  ⋂ r : ℚ, {a | 0 ≤ (r : ℝ) → (r : ℝ) ≤ q → (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life →
    |a.W (r : ℝ).toNNReal| ≤ ε}

theorem past_gen (w : Word) {t r : ℝ≥0} (hr : r ≤ t)
    {A : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ))} (hA : MeasurableSet A) :
    PastMeasurable w t {a | (r : ℝ≥0∞) < a.life ∧ (a.W r, fun i => a.toDrive.left w i r,
      fun j => a.toDrive.right w j r) ∈ A} :=
  MeasurableSpace.measurableSet_generateFrom ⟨r, hr, A, hA, rfl⟩

theorem pastMeasurable_smallEvent (w : Word) (q : ℚ) (ε m : ℝ) :
    PastMeasurable w (q : ℝ).toNNReal (smallEvent w q ε m) := by
  refine (past_gen w le_rfl (measurableSet_smallA w m)).inter
    (MeasurableSet.iInter fun r => ?_)
  by_cases hr : 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ q
  · have hle : (r : ℝ).toNNReal ≤ (q : ℝ).toNNReal := Real.toNNReal_le_toNNReal hr.2
    have hA : MeasurableSet {p : ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) |
        |p.1| ≤ ε} := measurableSet_le measurable_fst.abs measurable_const
    have e : {a : Stage | 0 ≤ (r : ℝ) → (r : ℝ) ≤ q →
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life → |a.W (r : ℝ).toNNReal| ≤ ε} =
        {a | (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life ∧ (a.W (r : ℝ).toNNReal,
          fun i => a.toDrive.left w i (r : ℝ).toNNReal,
          fun j => a.toDrive.right w j (r : ℝ).toNNReal) ∈
          {p : ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) | |p.1| ≤ ε}} ∪
        {a | (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life ∧ (a.W (r : ℝ).toNNReal,
          fun i => a.toDrive.left w i (r : ℝ).toNNReal,
          fun j => a.toDrive.right w j (r : ℝ).toNNReal) ∈ (univ : Set (ℝ ×
            (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)))}ᶜ := by
      ext a
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_univ, and_true]
      tauto
    rw [e]
    exact (past_gen w hle hA).union (past_gen w hle MeasurableSet.univ).compl
  · have e : {a : Stage | 0 ≤ (r : ℝ) → (r : ℝ) ≤ q →
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life → |a.W (r : ℝ).toNNReal| ≤ ε} = univ := by
      ext a
      simp only [mem_setOf_eq, mem_univ, iff_true]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hr
    rw [e]
    exact MeasurableSet.univ

theorem measurableSet_of_pastW {w : Word} {t : ℝ≥0} {B : Set Stage} (hB : PastMeasurable w t B) :
    MeasurableSet B :=
  measurableSet_of_past (X := id)
    (N2_1.adapted_const (X := fun s (a : Stage) => a.W s) PathMeasurable.measurable_life
      fun s => stW s)
    (fun i => N2_1.adapted_const PathMeasurable.measurable_life fun s => stV .left i.val s)
    (fun j => N2_1.adapted_const PathMeasurable.measurable_life fun s => stV .right j.val s) hB

/-- Pathwise, the small event holds at some small rational time. -/
theorem exists_small_of_path {w : Word} {a : Stage} {b : ℝ≥0 → ℝ} {K : ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath K w.xL w.xR w.ρL w.ρR (fun s => a.W s)
      (fun i s => a.toDrive.left w i s) (fun i s => a.toDrive.right w i s) b a.life)
    (hfr : a.toDrive.frozen w) (hl : 0 < a.life) {ε m τ : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hτ : 0 < τ) : ∃ q : ℚ, 0 < q ∧ (q : ℝ) ≤ τ ∧ a ∈ smallEvent w q ε m := by
  obtain ⟨hpW0, -, hpR0, -, -, -, -, hLw, hwR, -, -, -, -, -, -, hcL, hcR, -⟩ := hp
  have hW : Continuous a.W := hfr.1
  have hV : ∀ s i, Continuous (a.V s i) := hfr.2.1
  have hWr : Continuous fun r : ℝ => a.W r.toNNReal := hW.comp continuous_real_toNNReal
  have hVr : ∀ j : Fin w.right.length, Continuous fun r : ℝ =>
      a.toDrive.right w j r.toNNReal - a.W r.toNNReal - w.xR j := fun j =>
    (((hV .right j.val).comp continuous_real_toNNReal).sub hWr).sub continuous_const
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), |a.W r.toNNReal| < ε := by
    have := hWr.continuousAt (x := 0)
    have h0 : a.W (0 : ℝ).toNNReal = 0 := by simpa using hpW0
    rw [ContinuousAt, h0] at this
    exact this.eventually (Metric.ball_mem_nhds 0 hε) |>.mono fun r hr => by
      simpa [Real.dist_eq] using hr
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j : Fin w.right.length,
      |a.toDrive.right w j r.toNNReal - a.W r.toNNReal - w.xR j| < m := by
    refine eventually_all.2 fun j => ?_
    have := (hVr j).continuousAt (x := 0)
    have h0 : a.toDrive.right w j (0 : ℝ).toNNReal - a.W (0 : ℝ).toNNReal - w.xR j = 0 := by
      have e1 : a.toDrive.right w j 0 = w.xR j := hpR0 j
      have e2 : a.W 0 = 0 := hpW0
      simp only [Real.toNNReal_zero]
      rw [e1, e2]
      ring
    rw [ContinuousAt, h0] at this
    exact this.eventually (Metric.ball_mem_nhds 0 hm) |>.mono fun r hr => by
      simpa [Real.dist_eq] using hr
  have h3 : ∀ᶠ r in 𝓝 (0 : ℝ), ((r.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := by
    have hc : Continuous fun r : ℝ => ((r.toNNReal : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp continuous_real_toNNReal
    have := hc.continuousAt (x := 0)
    rw [ContinuousAt, Real.toNNReal_zero, ENNReal.coe_zero] at this
    exact this.eventually (eventually_lt_nhds hl)
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  set s₂ : ℝ := min (δ / 2) τ with hs₂
  have hs₂0 : 0 < s₂ := lt_min (half_pos hδ) hτ
  have hs₂δ : s₂ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlife : ((s₂.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life :=
    (hall (show dist s₂ 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hs₂0]; exact hs₂δ)).2.2
  obtain ⟨q, hq0, hqs, hgap⟩ := N15_1.exists_rat_gap (w := w) hW hV hcL hcR le_rfl hs₂0 hlife
  have hqδ : dist (q : ℝ) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hq0]; linarith
  obtain ⟨-, hVq, -⟩ := hall hqδ
  refine ⟨q, by exact_mod_cast hq0, hqs.le.trans (min_le_right _ _), ⟨hgap.1, ?_, ?_⟩, ?_⟩
  · intro i
    exact lt_of_le_of_ne (hLw _ hgap.1 i) (hgap.2.1 i)
  · intro j
    exact ⟨lt_of_le_of_ne (hwR _ hgap.1 j) (hgap.2.2 j).symm, hVq j⟩
  · refine mem_iInter.2 fun r => ?_
    intro hr0 hrq _
    have hrδ : dist (r : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0]; linarith
    exact (hall hrδ).1.le

/-- **Zero occupation**: the small event has positive probability at arbitrarily small rational
times. -/
theorem exists_smallEvent_pos {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ready) {ε m τ : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hτ : 0 < τ) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) ≤ τ ∧ 0 < stageLaw K w (smallEvent w q ε m) := by
  by_contra hcon
  push_neg at hcon
  haveI := StageLaw.isProbabilityMeasure_stageLaw hK hw.1
  obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw.1)
  have e1 : stageLaw K w = e.law.map X := hmap.symm
  have hmeas : ∀ q : ℚ, MeasurableSet (smallEvent w q ε m) := fun q =>
    measurableSet_of_pastW (pastMeasurable_smallEvent w q ε m)
  set S : Set Stage := ⋃ q : ℚ, ⋃ (_ : 0 < q ∧ (q : ℝ) ≤ τ), smallEvent w q ε m with hS
  have hSm : MeasurableSet S :=
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => hmeas q
  have h0 : stageLaw K w S = 0 :=
    measure_iUnion_null fun q => measure_iUnion_null fun hq =>
      le_antisymm (hcon q hq.1 hq.2) bot_le
  have h1 : stageLaw K w Sᶜ = 0 := by
    rw [e1, Measure.map_apply hR.1 hSm.compl]
    obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
    have hae' : ∀ᵐ ω ∂e.law, X ω ∈ S := by
      filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg
      have hl := N6_2Runs.life_pos hp hw.2
      obtain ⟨q, hq0, hqτ, hq⟩ := exists_small_of_path hp hfg.1 hl hε hm hτ
      exact mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨⟨hq0, hqτ⟩, hq⟩⟩
    exact ae_iff.1 hae'
  have := (prob_compl_eq_zero_iff hSm).1 h1
  rw [h0] at this
  exact zero_ne_one this

/-! ### The restarted word -/

theorem cum_right_reword {w : Word} {a : Stage} {t : ℝ≥0} {x : ℝ}
    (h : ∀ j : Fin w.right.length, (|w.xR j| ≤ x ↔ |a.toDrive.right w j t - a.W t| ≤ x)) :
    (a.reword w t).cum .right x = w.cum .right x := by
  have e1 : (a.reword w t).cum .right x = ∑ j : Fin (a.reword w t).right.length,
      if |(a.reword w t).xR j| ≤ x then (a.reword w t).ρR j else 0 := rfl
  have e2 : w.cum .right x = ∑ j : Fin w.right.length,
      if |w.xR j| ≤ x then w.ρR j else 0 := rfl
  rw [e1, e2]
  refine Fintype.sum_equiv (finCongr N15_1M.length_right_rw) _ _ fun j => ?_
  rw [N15_1M.xR_rw, N15_1M.ρR_rw, finCongr_apply]
  exact if_congr (h _).symm rfl rfl

/-- On the small event, a right mark of `w` off `[x₀ - 3η, x₀ + 3η]` stays on its side of
`(x₀ - 2η, x₀ + 2η)` after the restart. -/
theorem restart_mark_far {w : Word} {a : Stage} {q : ℚ} {ε η x₀ : ℝ}
    (ha : a ∈ smallEvent w q ε η) {j : Fin w.right.length}
    (hj : w.xR j ∉ Icc (x₀ - 3 * η) (x₀ + 3 * η)) :
    (w.xR j < x₀ - 3 * η ∧ a.toDrive.right w j (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal <
      x₀ - 2 * η) ∨
    (x₀ + 3 * η < w.xR j ∧ x₀ + 2 * η < a.toDrive.right w j (q : ℝ).toNNReal -
      a.W (q : ℝ).toNNReal) := by
  have hm := (ha.1.2.2 j).2
  rw [abs_lt] at hm
  rcases not_and_or.1 (show ¬ (x₀ - 3 * η ≤ w.xR j ∧ w.xR j ≤ x₀ + 3 * η) from hj) with h | h
  · left
    exact ⟨not_le.1 h, by linarith⟩
  · right
    exact ⟨not_le.1 h, by linarith⟩

/-- **The restarted corridor reading.** -/
theorem openReading_reword {w : Word} {a : Stage} {q : ℚ} {ε η x₀ r : ℝ} {J : Set ℝ}
    (hw : w.ordered) (hJ : OpenReading w .right J r) (hj : Disjoint J w.marks)
    (hIJ : Icc (x₀ - 3 * η) (x₀ + 3 * η) ⊆ J) (hη : 0 < η) (hx : 3 * η < x₀)
    (ha : a ∈ smallEvent w q ε η) :
    OpenReading (a.reword w (q : ℝ).toNNReal) .right (Ioo (x₀ - η) (x₀ + η)) r ∧
      Disjoint (Ioo (x₀ - η) (x₀ + η)) (a.reword w (q : ℝ).toNNReal).marks := by
  have hfar : ∀ j : Fin w.right.length, w.xR j ∉ Icc (x₀ - 3 * η) (x₀ + 3 * η) := fun j h =>
    Set.disjoint_left.1 hj (hIJ h) (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩))
  refine ⟨⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun y hy => ?_, fun y hy => ?_⟩, ?_⟩
  · show 0 < Side.sign .right * y
    simp only [Side.sign, one_mul]
    linarith [hy.1]
  · have hy0 : 0 < y := by linarith [hy.1]
    rw [abs_of_pos hy0, cum_right_reword fun j => ?_]
    · have := hJ.2.2.2 y (hIJ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      rwa [abs_of_pos hy0] at this
    have hxR : 0 ≤ w.xR j := hw.2.2.2 j
    have hgap := (ha.1.2.2 j).1
    rw [abs_of_nonneg hxR, abs_of_pos (sub_pos.2 hgap)]
    rcases restart_mark_far ha (hfar j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => by linarith [hy.1], fun _ => by linarith [hy.1]⟩
    · exact ⟨fun h => by linarith [hy.2], fun h => by linarith [hy.2]⟩
  · refine Set.disjoint_left.2 fun y hy hm => ?_
    rcases hm with rfl | ⟨i, hi⟩ | ⟨j, hj'⟩
    · linarith [hy.1]
    · rw [N15_1M.xL_rw] at hi
      have := ha.1.2.1 (Fin.cast N15_1M.length_left_rw i)
      linarith [hy.1]
    · rw [N15_1M.xR_rw] at hj'
      rcases restart_mark_far ha (hfar (Fin.cast N15_1M.length_right_rw j)) with
        ⟨-, h2⟩ | ⟨-, h2⟩
      · linarith [hy.1]
      · linarith [hy.2]

/-! ### Curves of a crosscut -/

theorem pole_notMem_trace {a : Curve} (ha : Crosscut half a) (h0 : a.start = pt 0) {x : ℝ}
    (h1 : a.finish = realPt x) : pole ∉ a.trace := by
  rintro ⟨u, hu, hpole⟩
  rcases hu.1.eq_or_lt with rfl | hu0
  · exact OnePoint.infty_ne_coe (0 : ℂ) (hpole.symm.trans h0)
  rcases hu.2.eq_or_lt with rfl | hu1
  · exact OnePoint.infty_ne_coe (x : ℂ) (hpole.symm.trans h1)
  obtain ⟨z, -, hz⟩ := ha.2.1 ⟨u, ⟨hu0, hu1⟩, rfl⟩
  exact OnePoint.infty_ne_coe z (hpole.symm.trans hz.symm)

theorem trace_eq_image {a : Curve} (hp : pole ∉ a.trace) : pt '' (pt ⁻¹' a.trace) = a.trace := by
  refine image_preimage_eq_of_subset fun y hy => ?_
  induction y using OnePoint.rec with
  | infty => exact absurd hy hp
  | coe z => exact ⟨z, rfl⟩

theorem isCompact_trace (a : Curve) : IsCompact a.trace :=
  isCompact_Icc.image (N17_2Window.continuous_run a)

theorem isCompact_preimage_trace {a : Curve} (hp : pole ∉ a.trace) :
    IsCompact (pt ⁻¹' a.trace) := by
  have h := (isCompact_trace a).isClosed
  rw [← trace_eq_image hp] at h
  exact (OnePoint.isClosed_image_coe.1 h).2

/-- The driver bound at the rational times of `[0, q]` holds at all times of `[0, q]`. -/
theorem abs_W_le {w : Word} {a : Stage} {q : ℚ} {ε η : ℝ} (hW : Continuous a.W)
    (ha : a ∈ smallEvent w q ε η) (hq : 0 < q) :
    ∀ r : ℝ≥0, r ≤ (q : ℝ).toNNReal → |a.W r| ≤ ε := by
  have hb := mem_iInter.1 ha.2
  have hl := ha.1.1
  have hrat : ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ q → |a.W (r : ℝ).toNNReal| ≤ ε := by
    intro r h0 hr
    refine hb r h0 hr (lt_of_le_of_lt ?_ hl)
    exact_mod_cast Real.toNNReal_le_toNNReal hr
  intro r hr
  have hrq : (r : ℝ) ≤ q := by
    have := NNReal.coe_le_coe.2 hr
    rwa [Real.coe_toNNReal _ (by exact_mod_cast hq.le)] at this
  have hc : Continuous fun s : ℝ => a.W s.toNNReal := hW.comp continuous_real_toNNReal
  have hF : IsClosed {y : ℝ | |y| ≤ ε} := isClosed_le continuous_abs continuous_const
  rcases hrq.lt_or_eq with hlt | heq
  · have := mem_of_rat_above hc hF hlt fun s hs1 hs2 =>
      hrat s (r.coe_nonneg.trans hs1.le) hs2.le
    simpa using this
  · have := hrat q (by exact_mod_cast hq.le) le_rfl
    rw [← heq, Real.toNNReal_coe] at this
    exact this

/-! ### (R2): the reduction to an unforced launch -/

/-- **(R2)(c), the new chart, deterministically** (IG.tex 2207-2214). After a short prefix with
a small driver (`|W| ≤ ε` on `[0, t]`, `√t ≤ ε`), the hull lies within `C ε` of `0` and the
mapping-out function moves points by at most `C ε`. So a confined landing of the restarted path
(in a landing set `L`, a tube `F`, with real visits in the `ε`-disk) is a confined landing of
the whole path in any corridor `(J, T, U)` that contains the `C ε`-neighborhoods of `L`, of
`F` and of `0`. -/
def RestartTransfer : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (w : Word) (b : Stage) (t : ℝ≥0) (ε : ℝ), b.generated →
    b.toDrive.frozen w → b.W 0 = 0 → 0 < t → (t : ℝ≥0∞) < b.life → Real.sqrt t ≤ ε →
    (∀ r : ℝ≥0, r ≤ t → |b.W r| ≤ ε) →
    ∀ (L J : Set ℝ) (F T U : Region),
      (∀ x ∈ L, C * ε < x ∧ ∀ y, |y - x| ≤ C * ε → y ∈ J) →
      (∀ z : ℂ, pt z ∈ F → ∀ y : ℂ, ‖y - z‖ ≤ C * ε → pt y ∈ T) → pole ∉ F →
      (∀ z : ℂ, ‖z‖ ≤ C * ε → pt z ∈ U ∧ pt z ∈ T) →
      ConfinedLanding (rpath w t b) L F (pt '' ball 0 ε) False →
      ConfinedLanding b.path J T U False

/-- **(R1)**: the right side for unforced words. -/
def UnforcedRight (k : ℝ) : Prop :=
  ∀ w : Word, w.ready → (∀ e, w.cum e 0 = 0) → FixedCorridor k w .right

/-- **(R2)**: the right side for every ready word, from the unforced words and the new chart. -/
theorem fixedCorridor_of_unforced {k : ℝ} (hk : flowing k) (h1 : UnforcedRight k)
    (hTr : RestartTransfer) {w : Word} (hw : w.ready) : FixedCorridor k w .right := by
  intro J r hJ hj hr a ha h0 hfin T U hT ht hU
  by_cases hu : ∀ e, w.cum e 0 = 0
  · exact h1 w hw hu J r hJ hj hr a ha h0 hfin T U hT ht hU
  obtain ⟨C, hC, htr⟩ := hTr
  have hk0 : 0 < k := hk.1
  obtain ⟨x₀, hx₀J, hx₀⟩ := hfin
  have hx₀0 : 0 < x₀ := by
    have := hJ.2.2.1 hx₀J
    simpa [Side.ray, Side.sign] using this
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hJ.1 x₀ hx₀J
  set η : ℝ := min (ε₁ / 4) (x₀ / 4) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ ε₁ / 4 := min_le_left _ _
  have hη2 : η ≤ x₀ / 4 := min_le_right _ _
  have hηx : 3 * η < x₀ := by linarith
  have hIJ : Icc (x₀ - 3 * η) (x₀ + 3 * η) ⊆ J := fun y hy => hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2])
  -- the trace
  have hpole : pole ∉ a.trace := pole_notMem_trace ha h0 hx₀.symm
  set A : Set ℂ := pt ⁻¹' a.trace with hA
  have hAc : IsCompact A := isCompact_preimage_trace hpole
  have hAimg : pt '' A = a.trace := trace_eq_image hpole
  have hst : pt 0 ∈ a.trace := by
    rw [← h0]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hA0 : (0 : ℂ) ∈ A := hst
  have hV : IsOpen (pt ⁻¹' T) := hT.preimage OnePoint.continuous_coe
  obtain ⟨δ₃, hδ₃, hδV⟩ := hAc.exists_cthickening_subset_open hV fun z hz => ht hz
  set δ : ℝ := δ₃ / 3 with hδdef
  have hδ : 0 < δ := by positivity
  have h3δ : 3 * δ = δ₃ := by rw [hδdef]; ring
  -- the launch neighborhood
  have hUT : pt ⁻¹' (U ∩ T) ∈ 𝓝 (0 : ℂ) :=
    OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (inter_mem hU (hT.mem_nhds (ht hst)))
  obtain ⟨ρ₀, hρ₀, hρ⟩ := Metric.mem_nhds_iff.1 hUT
  -- the scale
  set μ₀ : ℝ := min (min η δ) ρ₀ with hμ₀
  have hμ0 : 0 < μ₀ := lt_min (lt_min hη hδ) hρ₀
  set ε : ℝ := μ₀ / (2 * C) with hεdef
  have hε : 0 < ε := by positivity
  have hCε : C * ε = μ₀ / 2 := by rw [hεdef]; field_simp
  have hμη : μ₀ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hμδ : μ₀ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hμρ : μ₀ ≤ ρ₀ := min_le_right _ _
  have hCη : C * ε < η := by rw [hCε]; linarith
  have hCδ : C * ε < δ := by rw [hCε]; linarith
  have hCρ : C * ε < ρ₀ := by rw [hCε]; linarith
  have hCε0 : 0 ≤ C * ε := by positivity
  -- the restarted corridor
  set L : Set ℝ := Icc (x₀ - η) (x₀ + η) with hL
  set K : Set Sph := realPt '' L with hK
  set F : Set Sph := pt '' cthickening δ A with hF
  set T'' : Set Sph := pt '' thickening δ A with hT''
  set U'' : Set Sph := pt '' ball (0 : ℂ) ε with hU''
  set M : Set Curve := {c | CLQ K F U'' c} with hM
  have hKc : IsClosed K := (isCompact_Icc.image N15_1.continuous_realPt).isClosed
  have hKne : K.Nonempty := ⟨_, x₀, ⟨by linarith, by linarith⟩, rfl⟩
  have hFc : IsClosed F := ((hAc.cthickening (r := δ)).image OnePoint.continuous_coe).isClosed
  have hU''o : IsOpen U'' := OnePoint.isOpenMap_coe _ isOpen_ball
  have hT''o : IsOpen T'' := OnePoint.isOpenMap_coe _ isOpen_thickening
  have hT''F : T'' ⊆ F := image_mono (thickening_subset_cthickening δ A)
  have hJ''K : realPt '' Ioo (x₀ - η) (x₀ + η) ⊆ K := image_mono Ioo_subset_Icc_self
  have hMm : MeasurableSet M := measurableSet_CLQ K F U'' hFc
  -- the original corridor, shrunk
  set K₀ : Set Sph := realPt '' Icc (x₀ - 3 * η) (x₀ + 3 * η) with hK₀
  set FT₀ : Set Sph := pt '' cthickening (3 * δ) A with hFT₀
  set U₀ : Set Sph := pt '' ball (0 : ℂ) ρ₀ with hU₀
  set J₀ : Set ℝ := Ioo (x₀ - 2 * η) (x₀ + 2 * η) with hJ₀
  set T₀ : Set Sph := pt '' thickening (2 * δ) A with hT₀
  set M₀ : Set Curve := {c | CLQ K₀ FT₀ U₀ c} with hM₀
  have hK₀c : IsClosed K₀ := (isCompact_Icc.image N15_1.continuous_realPt).isClosed
  have hK₀ne : K₀.Nonempty := ⟨_, x₀, ⟨by linarith, by linarith⟩, rfl⟩
  have hFT₀c : IsClosed FT₀ :=
    ((hAc.cthickening (r := 3 * δ)).image OnePoint.continuous_coe).isClosed
  have hU₀o : IsOpen U₀ := OnePoint.isOpenMap_coe _ isOpen_ball
  have hK₀J : K₀ ⊆ realPt '' J := image_mono hIJ
  have hFT₀T : FT₀ ⊆ T := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h3δ] at hz
    exact hδV hz
  have hU₀U : U₀ ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hρ hz).1
  have hJ₀K₀ : realPt '' J₀ ⊆ K₀ :=
    image_mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hT₀FT₀ : T₀ ⊆ FT₀ :=
    image_mono ((thickening_subset_cthickening _ A).trans (cthickening_mono (by linarith) A))
  have hM₀m : MeasurableSet M₀ := measurableSet_CLQ K₀ FT₀ U₀ hFT₀c
  -- the small event
  obtain ⟨q, hq0, hqτ, hpos⟩ := exists_smallEvent_pos hk0 hw (ε := ε) (m := η)
    (τ := ε ^ 2) hε hη (by positivity)
  set t : ℝ≥0 := (q : ℝ).toNNReal with htdef
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have ht0 : 0 < t := Real.toNNReal_pos.2 hq0'
  have htq : (t : ℝ) = q := Real.coe_toNNReal _ hq0'.le
  set S : Set Stage := smallEvent w q ε η with hS
  have hSm : MeasurableSet S := measurableSet_of_pastW (pastMeasurable_smallEvent w q ε η)
  -- the restarted chord lands with positive probability
  have hposa : ∀ b ∈ S, (b.reword w t).ready → 0 < chordal k (b.reword w t) M := by
    intro b hb hrd
    have hunf : ∀ e, (b.reword w t).cum e 0 = 0 :=
      N15_1.cum_reword_zero (fun i => (hb.1.2.1 i).ne) fun j => (hb.1.2.2 j).1.ne'
    obtain ⟨hOR, hDis⟩ := openReading_reword hw.1 hJ hj hIJ hη hηx hb
    obtain ⟨B, -, hBsub, hBpos⟩ := h1 _ hrd hunf _ r hOR hDis hr a ha h0
      ⟨x₀, ⟨by linarith, by linarith⟩, hx₀⟩ T'' U'' hT''o
      (by rw [← hAimg]; exact image_mono (self_subset_thickening hδ A))
      (hU''o.mem_nhds ⟨0, mem_ball_self hε, rfl⟩)
    refine hBpos.trans_le (measure_mono fun c hc => ?_)
    exact clq_of hJ''K hT''F subset_rfl hU''o (hBsub hc)
  set S' : Set Stage := {b | b ∈ S ∧ (t : ℝ≥0∞) < b.life} with hS'
  have hS'm : MeasurableSet S' :=
    hSm.inter (measurableSet_lt measurable_const PathMeasurable.measurable_life)
  set g : Stage → ℝ≥0∞ := fun b => N6_3.rker hk0 w t b M with hg
  have hgm : Measurable g := Kernel.measurable_coe _ hMm
  have hae : ∀ᵐ b ∂stageLaw k w, b ∈ S' → chordal k (b.reword w t) M = g b ∧ 0 < g b := by
    filter_upwards [N15_1M.ae_ready_reword hk0 hw.1 t, N6_3.ae_rker hk0 hw.1 ht0] with b hrd hrk hb
    have e : chordal k (b.reword w t) = N6_3.rker hk0 w t b := hrk hb.2
    refine ⟨by rw [e], ?_⟩
    show 0 < N6_3.rker hk0 w t b M
    rw [← e]
    exact hposa b hb.1 (hrd hb.2)
  have hint : 0 < ∫⁻ b in S', chordal k (b.reword w t) M ∂stageLaw k w := by
    rw [setLIntegral_congr_fun_ae hS'm (hae.mono fun b hb h => (hb h).1),
      lintegral_pos_iff_support hgm, Measure.restrict_apply (measurableSet_support hgm)]
    refine hpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hae] with b hb hbS
    have hbS' : b ∈ S' := ⟨hbS, hbS.1.1⟩
    exact ⟨(hb hbS').2.ne', hbS'⟩
  have hmk := stage_markov_restart hk0 hw.1 ht0 (pastMeasurable_smallEvent w q ε η) hMm
  set Q : Set Stage := {b | b ∈ S ∧ (t : ℝ≥0∞) < b.life ∧ rpath w t b ∈ M} with hQ
  have hQpos : 0 < stageLaw k w Q := by
    rw [hmk]
    exact hint
  -- on the runs
  obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk0 hw.1)
  have e1 : stageLaw k w = e.law.map X := hmap.symm
  have hQm : MeasurableSet Q :=
    hSm.inter ((measurableSet_lt measurable_const PathMeasurable.measurable_life).inter
      (N6_3.measurable_rpath w t hMm))
  have hQpos' : 0 < e.law (X ⁻¹' Q) := by
    rw [← Measure.map_apply hR.1 hQm, ← e1]
    exact hQpos
  have hpath : AEMeasurable Stage.path (e.law.map X) := by
    rw [← e1]
    exact PathMeasurable.aemeasurable_path hk0 hw.1
  have hchord : chordal k w M₀ = e.law ((Stage.path ∘ X) ⁻¹' M₀) := by
    show (stageLaw k w).map Stage.path M₀ = _
    rw [e1, AEMeasurable.map_map_of_aemeasurable hpath hX,
      Measure.map_apply_of_aemeasurable (hpath.comp_aemeasurable hX) hM₀m]
  have hsub : X ⁻¹' Q ≤ᵐ[e.law] (Stage.path ∘ X) ⁻¹' M₀ := by
    obtain ⟨-, ⟨F', B', hEv⟩, hae'⟩ := hR
    filter_upwards [hEv.2.2.2.2.2, hae'] with ω hp hfg hω
    have hW0 : (X ω).W 0 = 0 := hp.1
    have hω' : X ω ∈ Q := hω
    have hsq : Real.sqrt t ≤ ε := by
      rw [htq, ← Real.sqrt_sq hε.le]
      exact Real.sqrt_le_sqrt hqτ
    have hland := confinedLanding_of_clq (J := L) (T := F) (U := U'') hKc hKne subset_rfl hFc
      subset_rfl hU''o subset_rfl hω'.2.2
    have hLc : ∀ x ∈ L, C * ε < x ∧ ∀ y, |y - x| ≤ C * ε → y ∈ J₀ := by
      intro x hx
      refine ⟨by linarith [hx.1], fun y hy => ?_⟩
      rw [abs_le] at hy
      exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have hFcnd : ∀ z : ℂ, pt z ∈ F → ∀ y : ℂ, ‖y - z‖ ≤ C * ε → pt y ∈ T₀ := by
      intro z hz y hy
      obtain ⟨z', hz', hzz⟩ := hz
      have hzz' : z' = z := OnePoint.coe_injective hzz
      subst hzz'
      refine ⟨y, ?_, rfl⟩
      have h1' : y ∈ cthickening (C * ε) (cthickening δ A) :=
        mem_cthickening_of_dist_le y z' _ _ hz' (by rw [dist_eq_norm]; exact hy)
      have h2 := cthickening_cthickening_subset hCε0 hδ.le A h1'
      exact cthickening_subset_thickening' (by positivity) (by linarith) A h2
    have hpF : pole ∉ F := by
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    have hUc : ∀ z : ℂ, ‖z‖ ≤ C * ε → pt z ∈ U₀ ∧ pt z ∈ T₀ := fun z hz =>
      ⟨⟨z, mem_ball_zero_iff.2 (by linarith), rfl⟩,
        ⟨z, mem_thickening_iff.2 ⟨0, hA0, by rw [dist_zero_right]; linarith⟩, rfl⟩⟩
    have hres := htr w (X ω) t ε hfg.2 hfg.1 hW0 ht0 hω'.2.1 hsq
      (abs_W_le hfg.1.1 hω'.1 hq0) L J₀ F T₀ U₀ hLc hFcnd hpF hUc hland
    exact clq_of hJ₀K₀ hT₀FT₀ subset_rfl hU₀o hres
  refine ⟨M₀, hM₀m, fun c hc => ?_, ?_⟩
  · exact confinedLanding_mono subset_rfl subset_rfl subset_rfl (fun h => hu h)
      (confinedLanding_of_clq hK₀c hK₀ne hK₀J hFT₀c hFT₀T hU₀o hU₀U hc)
  · rw [hchord]
    exact hQpos'.trans_le (measure_mono_ae hsub)

/-- **The right side** from (R1) and the new chart. -/
theorem right_side_of (h1 : ∀ k, flowing k → UnforcedRight k) (hTr : RestartTransfer) :
    ∀ k w, flowing k → w.ready → FixedCorridor k w .right := fun _ _ hk hw =>
  fixedCorridor_of_unforced hk (h1 _ hk) hTr hw

/-- **Node 5.4** from (R1) and the new chart, with the frozen argument list. -/
theorem n5_4_of_unforced (h1 : ∀ k, flowing k → UnforcedRight k) (hTr : RestartTransfer)
    (k : ℝ) (w : Word) (hk : flowing k) (hw : w.ready)
    (s : Side) (J : Set ℝ) (r : ℝ) (hJ : OpenReading w s J r) (hj : Disjoint J w.marks)
    (hr : r ∈ Ioo (crit k) (avoid k))
    (a : Curve) (ha : Crosscut half a) (h0 : a.start = pt 0) (h1' : a.finish ∈ realPt '' J)
    (T U : Region) (hT : IsOpen T) (ht : a.trace ⊆ T) (hU : U ∈ 𝓝 (pt 0)) :
    Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)} :=
  n5_4_of_right (right_side_of h1 hTr) k w hk hw s J r hJ hj hr a ha h0 h1' T U hT ht hU

end IGBlueprint.Lib.N5_4

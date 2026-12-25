import IGBlueprint.Lib.PrintedP8eSegment
import IGBlueprint.Lib.N22_1FinMeas

/-!
# IG IV, Theorem 1.7 (arXiv 1302.4738), last sentence: a boundary line up to its first hit of a segment

`boundary_line_law_stopped` gives the law of the field given a flow line from the real line up to a stopping
time. Here: the first time the line hits a closed set agrees, before the lifetime, with a stopping time of that
kind, and so the same law holds at the first hit.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV.Segment

/-- The first time at which the path `g` is in `F`, or `⊤` if there is none. -/
def hitTime (g : ℝ≥0 → ℂ) (F : Set ℂ) : ℝ≥0∞ :=
  ⨅ s : ℝ≥0, ⨅ _ : g s ∈ F, (s : ℝ≥0∞)

/-- The rational times. -/
def ratTime (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

theorem exists_ratTime (s : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : ∃ q : ℚ, ratTime q ≤ s ∧ dist (ratTime q) s < δ := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨0, by simp [ratTime], by simpa [ratTime] using hδ⟩
  have hs' : (0 : ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 hs
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - δ) < s from max_lt hs' (by linarith))
  have h0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans h1.le
  have hq : (ratTime q : ℝ) = q := Real.coe_toNNReal _ h0
  refine ⟨q, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, hq]; exact h2.le
  · have h3 := (le_max_right 0 ((s : ℝ) - δ)).trans_lt h1
    rw [NNReal.dist_eq, hq, abs_lt]
    constructor <;> linarith

/-- Uniform continuity of the values at the rational times up to `s`. -/
def RatUC (g : ℝ≥0 → ℂ) (s : ℝ≥0) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ a b : ℚ, ratTime a ≤ s → ratTime b ≤ s →
    dist (ratTime a) (ratTime b) < 1 / ((m : ℝ) + 1) → dist (g (ratTime a)) (g (ratTime b)) ≤ 1 / ((n : ℝ) + 1)

/-- The path has come arbitrarily close to `F` at rational times up to `t`, while staying uniformly continuous. -/
def Near (F : Set ℂ) (g : ℝ≥0 → ℂ) (t : ℝ≥0) : Prop :=
  ∀ n : ℕ, ∃ q : ℚ, ratTime q ≤ t ∧ RatUC g (ratTime q) ∧
    g (ratTime q) ∈ Metric.thickening (1 / ((n : ℝ) + 1)) F

/-- The first time of `Near`. -/
def nearTime (F : Set ℂ) (g : ℝ≥0 → ℂ) : ℝ≥0∞ :=
  ⨅ t : ℝ≥0, ⨅ _ : Near F g t, (t : ℝ≥0∞)

theorem RatUC.congr {g g' : ℝ≥0 → ℂ} {s : ℝ≥0} (h : ∀ q : ℚ, ratTime q ≤ s → g (ratTime q) = g' (ratTime q)) :
    RatUC g s ↔ RatUC g' s := by
  refine forall_congr' fun n => exists_congr fun m => forall₂_congr fun a b => ?_
  refine imp_congr_right fun ha => imp_congr_right fun hb => ?_
  rw [h a ha, h b hb]

theorem Near.congr {F : Set ℂ} {g g' : ℝ≥0 → ℂ} {t : ℝ≥0}
    (h : ∀ q : ℚ, ratTime q ≤ t → g (ratTime q) = g' (ratTime q)) : Near F g t ↔ Near F g' t := by
  refine forall_congr' fun n => exists_congr fun q => and_congr_right fun hq => ?_
  rw [RatUC.congr fun a ha => h a (ha.trans hq), h q hq]

theorem Near.mono {F : Set ℂ} {g : ℝ≥0 → ℂ} {t u : ℝ≥0} (h : Near F g t) (htu : t ≤ u) : Near F g u := fun n =>
  let ⟨q, hq, h'⟩ := h n
  ⟨q, hq.trans htu, h'⟩

theorem near_of_forall_gt {F : Set ℂ} {g : ℝ≥0 → ℂ} {t : ℝ≥0} (h : ∀ s, t < s → Near F g s) : Near F g t := by
  intro n
  by_cases hr : ∃ r : ℚ, t < ratTime r ∧ RatUC g (ratTime r)
  swap
  · obtain ⟨q, -, hu, hm⟩ := h (t + 1) (lt_add_of_pos_right t one_pos) n
    exact ⟨q, not_lt.1 fun hlt => hr ⟨q, hlt, hu⟩, hu, hm⟩
  obtain ⟨r, htr, hu⟩ := hr
  obtain ⟨m, hm⟩ := hu (2 * n + 1)
  have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  set δ : ℝ≥0 := (1 / ((m : ℝ) + 1) / 2).toNNReal with hδ
  have hδr : (δ : ℝ) = 1 / ((m : ℝ) + 1) / 2 := Real.coe_toNNReal _ (by positivity)
  have hδ0 : 0 < δ := by rw [← NNReal.coe_pos, hδr]; positivity
  set s := min (ratTime r) (t + δ) with hs
  obtain ⟨q, hqs, hqu, hqm⟩ := h s (lt_min htr (lt_add_of_pos_right t hδ0)) (2 * n + 1)
  have hn : (1 : ℝ) / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 1) / 2 := by
    push_cast; field_simp; ring
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rcases le_or_gt (ratTime q) t with hqt | htq
  · exact ⟨q, hqt, hqu, Metric.thickening_mono (by rw [hn]; linarith) _ hqm⟩
  obtain ⟨p, hpt, hpd⟩ := exists_ratTime t (show (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 by positivity)
  have hqr : ratTime q ≤ ratTime r := hqs.trans (min_le_left _ _)
  have hpr : ratTime p ≤ ratTime r := hpt.trans htr.le
  have hqt : dist (ratTime q) t ≤ 1 / ((m : ℝ) + 1) / 2 := by
    have h1 : (ratTime q : ℝ) ≤ t + δ := by exact_mod_cast hqs.trans (min_le_right _ _)
    have h2 : (t : ℝ) < ratTime q := by exact_mod_cast htq
    rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have hd := hm p q hpr hqr (by
    have := dist_triangle_right (ratTime p) (ratTime q) t
    linarith)
  refine ⟨p, hpt, fun k => ?_, ?_⟩
  · obtain ⟨m', hm'⟩ := hu k
    exact ⟨m', fun a b ha hb => hm' a b (ha.trans hpr) (hb.trans hpr)⟩
  obtain ⟨z, hz, hzd⟩ := Metric.mem_thickening_iff.1 hqm
  refine Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩
  rw [hn] at hzd hd
  have := dist_triangle (g (ratTime p)) (g (ratTime q)) z
  linarith

theorem nearTime_le_iff {F : Set ℂ} {g : ℝ≥0 → ℂ} {t : ℝ≥0} : nearTime F g ≤ t ↔ Near F g t := by
  refine ⟨fun h => near_of_forall_gt fun s hs => ?_, fun h => iInf₂_le t h⟩
  have h' : nearTime F g < s := h.trans_lt (ENNReal.coe_lt_coe.2 hs)
  simp only [nearTime, iInf_lt_iff] at h'
  obtain ⟨u, hu, hus⟩ := h'
  exact hu.mono (ENNReal.coe_lt_coe.1 hus).le

theorem measurableSet_near {X : Type*} [MeasurableSpace X] (F : Set ℂ) (G : X → ℝ≥0 → ℂ)
    (hG : ∀ s, Measurable fun x => G x s) (t : ℝ≥0) : MeasurableSet {x | Near F (G x) t} := by
  have hUC : ∀ s, MeasurableSet {x | RatUC (G x) s} := fun s => by
    simp only [RatUC, setOf_forall, setOf_exists]
    exact .iInter fun n => .iUnion fun m => .iInter fun a => .iInter fun b => .iInter fun _ =>
      .iInter fun _ => .iInter fun _ => measurableSet_le ((hG _).dist (hG _)) measurable_const
  simp only [Near, setOf_forall, setOf_exists, setOf_and]
  exact .iInter fun n => .iUnion fun q =>
    (MeasurableSet.const _).inter ((hUC _).inter (hG _ Metric.isOpen_thickening.measurableSet))

theorem min_nearTime {F : Set ℂ} (hF : IsClosed F) {g : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hc : ContinuousOn g {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ}) :
    min (nearTime F g) ζ = min (hitTime g F) ζ := by
  have hsub : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → ContinuousOn g (Iic t) := fun t ht =>
    hc.mono fun s hs => (ENNReal.coe_le_coe.2 hs).trans ht
  have hK : ∀ t : ℝ≥0, IsCompact (Iic t) := fun t => by
    have h : Icc (⊥ : ℝ≥0) t = Iic t := Icc_bot
    exact h ▸ isCompact_Icc
  refine le_antisymm (le_min (le_iInf₂ fun s hs => ?_) (min_le_right _ _))
    (le_min (le_iInf₂ fun t ht => ?_) (min_le_right _ _))
  · rcases le_or_gt (s : ℝ≥0∞) ζ with h | h
    swap
    · exact (min_le_right _ _).trans h.le
    refine (min_le_left _ _).trans (nearTime_le_iff.2 fun n => ?_)
    have huc := (hK s).uniformContinuousOn_of_continuous (hsub s h)
    have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 (hsub s h s (show s ∈ Iic s from le_refl s)) _ hn0
    obtain ⟨q, hq, hqd⟩ := exists_ratTime s hδ
    refine ⟨q, hq, fun k => ?_, Metric.mem_thickening_iff.2 ⟨g s, hs, hd hq hqd⟩⟩
    obtain ⟨d, hd0, hd'⟩ := Metric.uniformContinuousOn_iff_le.1 huc (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd0
    exact ⟨m, fun a b ha hb hab => hd' _ (ha.trans hq) _ (hb.trans hq) (hab.le.trans hm.le)⟩
  · rcases le_or_gt (t : ℝ≥0∞) ζ with h | h
    swap
    · exact (min_le_right _ _).trans h.le
    by_contra hcon
    have hno : g '' Iic t ⊆ Fᶜ := by
      rintro w ⟨s, hs, rfl⟩ hw
      exact hcon ((min_le_left _ _).trans ((iInf₂_le s hw).trans (ENNReal.coe_le_coe.2 hs)))
    obtain ⟨δ, hδ, hsubK⟩ := ((hK t).image_of_continuousOn (hsub t h)).exists_thickening_subset_open
      hF.isOpen_compl hno
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨q, hq, -, hm⟩ := ht n
    obtain ⟨z, hz, hzd⟩ := Metric.mem_thickening_iff.1 hm
    refine hsubK (Metric.mem_thickening_iff.2 ⟨g (ratTime q), ⟨_, hq, rfl⟩, ?_⟩) hz
    rw [dist_comm]; exact hzd.trans hn

theorem min_hitTime_congr {F : Set ℂ} {g g' : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (h : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ → g s = g' s) : min (hitTime g F) ζ = min (hitTime g' F) ζ := by
  have key : ∀ g g' : ℝ≥0 → ℂ, (∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ → g s = g' s) →
      min (hitTime g F) ζ ≤ min (hitTime g' F) ζ := fun g g' h => by
    refine le_min (le_iInf₂ fun s hs => ?_) (min_le_right _ _)
    rcases le_or_gt (s : ℝ≥0∞) ζ with h1 | h1
    · exact (min_le_left _ _).trans (iInf₂_le s (by rw [h s h1]; exact hs))
    · exact (min_le_right _ _).trans h1.le
  exact le_antisymm (key g g' h) (key g' g fun s hs => (h s hs).symm)

theorem completedTrace_congr {g g' : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (h : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ → g s = g' s) : completedTrace g ζ = completedTrace g' ζ := by
  unfold completedTrace
  congr 1
  funext t
  split_ifs with h1 h2
  · rw [h _ (ENNReal.coe_toNNReal_le_self.trans (min_le_left _ _))]
  · rfl
  · rw [h _ ENNReal.coe_toNNReal_le_self]

/-- **The first hit of a closed set is a stopping time**, up to the values after `ζ`. The path is only assumed
continuous up to `ζ`. There is a stopping time of the observed path which agrees with the hitting time of `F`
when both are cut at `ζ`. -/
theorem hit_stop {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hm : ∀ s : ℝ≥0, AEMeasurable (fun ω => η ω s) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (η ω) {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ ω})
    (F : Set ℂ) (hF : IsClosed F) :
    ∃ τ : Ω → ℝ≥0∞,
      (∀ t : ℝ≥0, MeasurableSet[readSigma P (fun ω => fun s : Iic t => η ω s)] {ω | τ ω ≤ t}) ∧
      ∀ᵐ ω ∂P, min (τ ω) (ζ ω) = min (hitTime (η ω) F) (ζ ω) := by
  have hmk : ∀ s, Measurable fun ω => (hm s).mk (fun ω => η ω s) ω := fun s => (hm s).measurable_mk
  set η' : Ω → ℝ≥0 → ℂ := fun ω s => (hm s).mk (fun ω => η ω s) ω with hη'
  have hae : ∀ᵐ ω ∂P, ∀ q : ℚ, η ω (ratTime q) = η' ω (ratTime q) :=
    ae_all_iff.2 fun q => (hm (ratTime q)).ae_eq_mk
  refine ⟨fun ω => nearTime F (η' ω), fun t => ?_, ?_⟩
  · have hset : {ω | nearTime F (η' ω) ≤ t} = {ω | Near F (η' ω) t} :=
      Set.ext fun ω => nearTime_le_iff
    rw [hset]
    -- the same condition read from the observed values
    set G : (Iic t → ℂ) → ℝ≥0 → ℂ := fun f s => f ⟨min s t, show min s t ≤ t from min_le_right s t⟩ with hG
    refine MeasurableSpace.measurableSet_generateFrom ⟨measurableSet_near F η' hmk t,
      (fun ω => fun s : Iic t => η ω s) ⁻¹' {f | Near F (G f) t},
      ⟨_, measurableSet_near F G (fun s => measurable_pi_apply _) t, rfl⟩, ?_⟩
    filter_upwards [hae] with ω h
    refine (Near.congr fun q hq => ?_)
    simp only [hG, min_eq_left hq]
    exact (h q).symm
  · filter_upwards [hae, hc] with ω h hcω
    have h1 : nearTime F (η' ω) = nearTime F (η ω) :=
      iInf_congr fun t => iInf_congr_Prop (Near.congr fun q _ => (h q).symm) fun _ => rfl
    rw [h1]
    exact min_nearTime hF hcω

/-- **The field given a flow line from the real line up to its first hit of a closed set**, or up to its lifetime
if that comes first. For a closed segment of the real line away from the start this is the conditional law in the
last sentence of Theorem 1.7 with the segment in place of the second line. -/
theorem boundary_line_law_at_hit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (X : Ω → Curve) (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, X ω = completedTrace (η ω) (ζ ω))
    (F : Set ℂ) (hF : IsClosed F) :
    let last : Ω → ℝ≥0∞ := fun ω => min (hitTime (η ω) F) (ζ ω)
    let stop : Ω → ℝ≥0 → ℂ := fun ω s => η ω (min (s : ℝ≥0∞) (last ω)).toNNReal
    let seg : Ω → Set ℂ := fun ω => closure (range (stop ω))
    let rest : Ω → Set ℂ := fun ω => H \ seg ω
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P (fun ω => (stop ω, last ω))) h M rest ∧
      ∀ᵐ ω ∂P,
        let B := boundaryPassage k θ (X ω)
        (∀ r ∈ B.I, B.pos r ∈ η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < last ω} →
          BankedIn k (M ω) B (rest ω) r) ∧
        (∀ y : ℝ, (y : ℂ) ∉ seg ω → y ∉ b.changes →
          Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) := by
  intro last stop seg rest
  obtain ⟨-, Y, -, -, -, hY, -, hdr⟩ := flow_signed hk.1 hη
  set η' : Ω → ℝ≥0 → ℂ := fun ω s => (Y ω).η s + x with hη'def
  have hηm : ∀ s : ℝ≥0, Measurable fun ω => η' ω s := fun s => by
    have h1 : Measurable fun a : Stage => a.η s :=
      ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)).comp
        (comap_measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)))
    exact (h1.comp hY).add_const _
  have heq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω → η' ω s = η ω s := by
    filter_upwards [hdr] with ω ⟨_, _, _, ht⟩ s hs
    simp only [hη'def, ht s hs]
    ring
  have hc : ∀ᵐ ω ∂P, ContinuousOn (η' ω) {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ ω} := by
    filter_upwards [hdr] with ω ⟨_, hgen, hlife, _⟩
    have h1 := hgen.1.2.1
    rw [hlife] at h1
    exact h1.add continuousOn_const
  have hη' : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η' ζ := by
    obtain ⟨h'', 𝓕, W, VL, VR, B', c1, c2, c3⟩ := hη
    refine ⟨h'', 𝓕, W, VL, VR, B', c1, c2, ?_⟩
    filter_upwards [c3, heq] with ω c3 he
    refine ⟨?_, c3.2.1.congr fun t ht => ?_, fun t ht => ?_⟩
    · show η' ω 0 - (x : ℂ) = 0
      rw [he 0 (by simp)]
      exact c3.1
    · show η' ω t - (x : ℂ) = η ω t - x
      rw [he t ht]
    · have himg : (fun s => η' ω s - (x : ℂ)) '' Icc 0 t = (fun s => η ω s - (x : ℂ)) '' Icc 0 t :=
        image_congr fun s hs => by rw [he s ((ENNReal.coe_le_coe.2 hs.2).trans ht.le)]
      rw [himg]
      exact c3.2.2 t ht
  have hX' : ∀ᵐ ω ∂P, X ω = completedTrace (η' ω) (ζ ω) := by
    filter_upwards [hX, heq] with ω h1 he
    rw [h1]
    exact completedTrace_congr fun s hs => (he s hs).symm
  obtain ⟨τ, hτ, hmin⟩ := hit_stop P η' ζ (fun s => (hηm s).aemeasurable) hc F hF
  obtain ⟨M, m1, m2, m3⟩ :=
    boundary_line_law_stopped P k x θ hk b hb h hh hlaw η' ζ hη' X hXm hX' τ hτ
  have hlast : ∀ᵐ ω ∂P, min (τ ω) (ζ ω) = last ω := by
    filter_upwards [hmin, heq] with ω h1 he
    rw [h1]
    exact min_hitTime_congr he
  have hstop : ∀ᵐ ω ∂P, (fun s : ℝ≥0 => η' ω (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal) = stop ω := by
    filter_upwards [hlast, heq] with ω h1 he
    funext s
    rw [h1]
    exact he _ (ENNReal.coe_toNNReal_le_self.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrest : ∀ᵐ ω ∂P,
      H \ closure (range fun s : ℝ≥0 => η' ω (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal) = rest ω :=
    hstop.mono fun ω h => congrArg (fun g : ℝ≥0 → ℂ => H \ closure (range g)) h
  refine ⟨M, ?_, ?_, ?_⟩
  · filter_upwards [m1, hrest] with ω h1 hr
    rw [← hr]
    exact h1
  · have hG : readSigma P (fun ω =>
        ((fun s : ℝ≥0 => η' ω (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal), min (τ ω) (ζ ω))) =
        readSigma P (fun ω => (stop ω, last ω)) := by
      refine IGBlueprint.Lib.N22_1Fin.readSigma_congr ?_
      filter_upwards [hstop, hlast] with ω h1 h2
      exact Prod.ext h1 h2
    have m2' := hG ▸ m2
    refine ⟨m2'.1, m2'.2.1, fun φ => (m2'.2.2 φ).trans ?_⟩
    filter_upwards [hrest] with ω hr
    rw [← hr]
  · filter_upwards [m3, hrest, hlast, heq] with ω h3 hr hl he B
    obtain ⟨b1, b2⟩ := h3
    refine ⟨fun r hrI him => ?_, fun y hy hyj => ?_⟩
    · obtain ⟨t, ht, e⟩ := him
      rw [← hr]
      exact b1 r hrI ⟨t, hl.symm ▸ ht, (he t (ht.le.trans (min_le_right _ _))).trans e⟩
    · have hseg : (y : ℂ) ∉ closure (range fun s : ℝ≥0 =>
          η' ω (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal) := by
        intro hmem
        apply hy
        have : (fun s : ℝ≥0 => η' ω (min (s : ℝ≥0∞) (min (τ ω) (ζ ω))).toNNReal) = stop ω := by
          funext s
          rw [hl]
          exact he _ (ENNReal.coe_toNNReal_le_self.trans ((min_le_right _ _).trans (min_le_right _ _)))
        rwa [this] at hmem
      rw [← hr]
      exact b2 y hseg hyj

end IGBlueprint.PrintedIV.Segment

import IGBlueprint.Lib.N10_6Antichain
import IGBlueprint.Lib.N10_6Grow
import IGBlueprint.Lib.N27_4_CoupledPath
import IGBlueprint.Lib.N4_5StageFacts
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N37_3Uniq
import InteractingSLE.Spec.Sec7.R5FreshBase

/-!
# Node 10.6: the stop at the first good time

The path is stopped at the first time at which the two gaps are comparable and their sum lies between
the two radii. The segments up to these times form an antichain, and a closed part of it, which misses
little mass, gives a valid prefix rule.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N4_6PrefixGeom
open InteractingSLE.LocalExt InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12
open InteractingSLE.MartChar.RealFlow

/-! ### The first time at which a continuous function is not negative -/

/-- The first time at which `m` is not negative, infinite if there is none. -/
def firstHit (m : ℝ≥0 → ℝ) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : 0 ≤ m t), (t : ℝ≥0∞)

theorem firstHit_le {m : ℝ≥0 → ℝ} {t : ℝ≥0} (h : 0 ≤ m t) : firstHit m ≤ t := iInf₂_le t h

theorem firstHit_eq {m : ℝ≥0 → ℝ} {t : ℝ≥0} (h : 0 ≤ m t) (hs : ∀ s < t, m s < 0) :
    firstHit m = t :=
  le_antisymm (firstHit_le h) (le_iInf₂ fun s h1 => ENNReal.coe_le_coe.2 (by
    by_contra h2
    exact absurd h1 (not_le.2 (hs s (not_le.1 h2)))))

/-- A finite first time is attained. -/
theorem firstHit_spec {m : ℝ≥0 → ℝ} (hm : Continuous m) {T : ℝ≥0∞} (h : firstHit m < T) :
    ∃ t : ℝ≥0, firstHit m = t ∧ 0 ≤ m t ∧ ∀ s < t, m s < 0 := by
  have hne : {t : ℝ≥0 | 0 ≤ m t}.Nonempty := by
    by_contra hn
    have h1 : firstHit m = ⊤ := by
      exact iInf_eq_top.2 fun t => iInf_eq_top.2 fun ht => absurd ⟨t, ht⟩ hn
    rw [h1] at h
    exact not_top_lt h
  have hc : IsClosed {t : ℝ≥0 | 0 ≤ m t} := isClosed_le continuous_const hm
  have h1 : 0 ≤ m (sInf {t : ℝ≥0 | 0 ≤ m t}) := hc.csInf_mem hne (OrderBot.bddBelow _)
  have h2 : ∀ s < sInf {t : ℝ≥0 | 0 ≤ m t}, m s < 0 := fun s hs => by
    by_contra hn
    have h3 : s ∈ {t : ℝ≥0 | 0 ≤ m t} := not_lt.1 hn
    exact absurd (csInf_le (OrderBot.bddBelow {t : ℝ≥0 | 0 ≤ m t}) h3) (not_le.2 hs)
  exact ⟨_, firstHit_eq h1 h2, h1, h2⟩

theorem measurable_firstHit {X : Type} [MeasurableSpace X] {m : X → ℝ≥0 → ℝ}
    (hm : ∀ t, Measurable fun x => m x t) (hc : ∀ x, Continuous (m x)) :
    Measurable fun x => firstHit (m x) := by
  refine measurable_of_Iic fun c => ?_
  rcases eq_or_ne c ⊤ with rfl | hct
  · rw [Iic_top, preimage_univ]
    exact MeasurableSet.univ
  lift c to ℝ≥0 using hct
  have he : (fun x => firstHit (m x)) ⁻¹' Iic (c : ℝ≥0∞) = ⋂ n : ℕ, ⋃ i : ℕ,
      {x | -(1 / ((n : ℝ) + 1)) < m x (min (TopologicalSpace.denseSeq ℝ≥0 i) c)} := by
    ext x
    rw [mem_preimage, mem_Iic, mem_iInter]
    have hcm : Continuous fun s => m x (min s c) := (hc x).comp (continuous_id.min continuous_const)
    constructor
    · intro h n
      obtain ⟨t, ht, ht0, -⟩ := firstHit_spec (hc x) (h.trans_lt ENNReal.coe_lt_top)
      rw [ht] at h
      have htc : t ≤ c := ENNReal.coe_le_coe.1 h
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have ho : IsOpen {s | -(1 / ((n : ℝ) + 1)) < m x (min s c)} := isOpen_lt continuous_const hcm
      have h1 : t ∈ {s | -(1 / ((n : ℝ) + 1)) < m x (min s c)} := by
        change -(1 / ((n : ℝ) + 1)) < m x (min t c)
        rw [min_eq_left htc]
        linarith
      obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open ho ⟨t, h1⟩
      exact mem_iUnion.2 ⟨i, hi⟩
    · intro h
      obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (0 : ℝ≥0) c)
        ⟨0, left_mem_Icc.2 zero_le⟩ (hc x).continuousOn
      have h0 : 0 ≤ m x t := by
        by_contra hn
        obtain ⟨n, hn1⟩ := exists_nat_one_div_lt (neg_pos.2 (not_le.1 hn))
        obtain ⟨i, hi⟩ := mem_iUnion.1 (h n)
        have h1 : m x (min (TopologicalSpace.denseSeq ℝ≥0 i) c) ≤ m x t :=
          hmax ⟨zero_le, min_le_right _ _⟩
        have h2 : -(1 / ((n : ℝ) + 1)) < m x (min (TopologicalSpace.denseSeq ℝ≥0 i) c) := hi
        linarith
      exact (firstHit_le h0).trans (ENNReal.coe_le_coe.2 ht.2)
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (hm _)

/-! ### The margin of a good time -/

section Margin

variable {b lo hi ε : ℝ} {f g : ℝ≥0 → ℝ}

/-- This is not negative exactly when the gaps at `t` are comparable with sum in `[lo, hi]`. -/
def margin (b lo hi ε : ℝ) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  min (min (gapSum f b t - lo) (hi - gapSum f b t))
    (min (gapL f b t - ε * gapSum f b t) (gapR f b t - ε * gapSum f b t))

theorem margin_nonneg {t : ℝ≥0} : 0 ≤ margin b lo hi ε f t ↔
    lo ≤ gapSum f b t ∧ gapSum f b t ≤ hi ∧ ε * gapSum f b t ≤ gapL f b t ∧
      ε * gapSum f b t ≤ gapR f b t := by
  unfold margin
  rw [le_min_iff, le_min_iff, le_min_iff, sub_nonneg, sub_nonneg, sub_nonneg, sub_nonneg, and_assoc]

theorem continuous_gapSum (hf : Continuous f) (b : ℝ) : Continuous (gapSum f b) :=
  (continuous_gapL hf b).add (continuous_gapR hf b)

theorem continuous_margin (hf : Continuous f) : Continuous (margin b lo hi ε f) :=
  (((continuous_gapSum hf b).sub continuous_const).min
    (continuous_const.sub (continuous_gapSum hf b))).min
    (((continuous_gapL hf b).sub (continuous_const.mul (continuous_gapSum hf b))).min
      ((continuous_gapR hf b).sub (continuous_const.mul (continuous_gapSum hf b))))

theorem margin_congr (hf : Continuous f) (hg : Continuous g) {t : ℝ≥0} (h : ∀ s ≤ t, f s = g s) :
    margin b lo hi ε f t = margin b lo hi ε g t := by
  unfold margin gapSum
  rw [gapL_congr hf hg b h, gapR_congr hf hg b h]

theorem measurable_margin {X : Type} [MeasurableSpace X] {f : X → ℝ≥0 → ℝ}
    (hf : ∀ t, Measurable fun x => f x t) (hc : ∀ x, Continuous (f x)) (t : ℝ≥0) :
    Measurable fun x => margin b lo hi ε (f x) t := by
  have h1 : Measurable fun x => gapR (f x) b t := measurable_gapR hf hc b measurable_const
  have h2 : Measurable fun x => gapL (f x) b t :=
    measurable_gapR (f := fun x s => -f x s) (fun t => (hf t).neg) (fun x => (hc x).neg) b
      measurable_const
  have h3 : Measurable fun x => gapSum (f x) b t := h2.add h1
  exact ((h3.sub measurable_const).min (measurable_const.sub h3)).min
    ((h2.sub (measurable_const.mul h3)).min (h1.sub (measurable_const.mul h3)))

end Margin

/-! ### The first good time of a stage -/

section Hits

variable {b lo hi ε : ℝ} {a a' : Stage}

/-- The first good time, read from a Borel version of the driver. -/
def goodHit (b lo hi ε : ℝ) (a : Stage) : ℝ≥0∞ := firstHit (margin b lo hi ε (StageLaw.reg a.W))

/-- The segment up to the first good time. -/
def goodSeg (b lo hi ε : ℝ) (a : Stage) : Curve :=
  N42_1StageCurve.segment a (goodHit b lo hi ε a).toNNReal

/-- The generated stages with a good time before the lifetime. -/
def goodSet (b lo hi ε : ℝ) : Set Stage := {a | a ∈ Gen ∧ goodHit b lo hi ε a < a.life}

theorem measurable_goodHit : Measurable (goodHit b lo hi ε) := by
  have hWm : ∀ t, Measurable fun a : Stage => StageLaw.reg a.W t := fun t =>
    measurable_pi_iff.1 (StageLaw.measurable_reg (X := fun s (a : Stage) => a.W s) fun s =>
      (N2_3.measurable_drive_W_at s).comp N2_3.measurable_toDrive) t
  exact measurable_firstHit (measurable_margin hWm fun a => StageLaw.continuous_reg _)
    fun a => continuous_margin (StageLaw.continuous_reg _)

theorem measurable_segment_read {τ : Stage → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun a : Stage => N42_1StageCurve.segment a (τ a) :=
  Measurable.comp (g := fun p : Stage × ℝ≥0 => N42_1StageCurve.segment p.1 p.2)
    (f := fun a : Stage => (a, τ a)) N42_1StageCurve.measurable_segment (measurable_id.prodMk hτ)

theorem measurable_goodSeg : Measurable (goodSeg b lo hi ε) := by
  unfold goodSeg
  exact measurable_segment_read
    (measurable_goodHit (b := b) (lo := lo) (hi := hi) (ε := ε)).ennreal_toNNReal

theorem measurableSet_goodSet : MeasurableSet (goodSet b lo hi ε) :=
  measurableSet_gen.inter (measurableSet_lt measurable_goodHit PathMeasurable.measurable_life)

theorem gen_facts (ha : a ∈ Gen) : a.generated ∧ Continuous a.W ∧ a.W 0 = 0 :=
  ⟨generated_of_mem ha, ha.1.1.1, ha.1.2.1⟩

theorem goodHit_eq (hW : Continuous a.W) :
    goodHit b lo hi ε a = firstHit (margin b lo hi ε a.W) := by
  unfold goodHit
  rw [StageLaw.reg_eq hW]

theorem goodSet_spec (h : a ∈ goodSet b lo hi ε) : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧
    goodHit b lo hi ε a = t ∧ goodSeg b lo hi ε a = a.segment t ∧ 0 ≤ margin b lo hi ε a.W t ∧
      ∀ s < t, margin b lo hi ε a.W s < 0 := by
  obtain ⟨hg, hW, -⟩ := gen_facts h.1
  have h1 := h.2
  rw [goodHit_eq hW] at h1
  obtain ⟨t, ht, ht0, hs⟩ := firstHit_spec (continuous_margin hW) h1
  have h2 : goodHit b lo hi ε a = t := (goodHit_eq hW).trans ht
  refine ⟨t, ht ▸ h1, h2, ?_, ht0, hs⟩
  unfold goodSeg
  rw [h2, ENNReal.toNNReal_coe]
  exact N42_1StageCurve.segment_eq a t (N4_3Start.eta_continuous hg)

theorem fills (hg : a.generated) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) : N37_3Ed.Fills a t :=
  fun s hs => hg.1.2.2 s ((ENNReal.coe_le_coe.2 hs).trans_lt ht)

/-- A segment that agrees with a segment up to a first good time ends at a first good time. -/
theorem goodHit_of_segment (ha : a ∈ Gen) (ha' : a' ∈ goodSet b lo hi ε) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (h : a.segment t = goodSeg b lo hi ε a') :
    goodHit b lo hi ε a = t ∧ a ∈ goodSet b lo hi ε ∧ goodSeg b lo hi ε a = a.segment t := by
  obtain ⟨hg, hW, h0⟩ := gen_facts ha
  obtain ⟨hg', hW', h0'⟩ := gen_facts ha'.1
  obtain ⟨t', ht', -, hs', hm', hl'⟩ := goodSet_spec ha'
  rw [hs'] at h
  obtain ⟨rfl, hag⟩ := N37_3Ed.agree_of_segment (N4_3Start.eta_continuous hg)
    (N4_3Start.eta_continuous hg') hW hW' h0 h0' (fills hg ht) (fills hg' ht') h
  have hm : ∀ s ≤ t, margin b lo hi ε a.W s = margin b lo hi ε a'.W s := fun s hs =>
    margin_congr hW hW' fun r hr => (hag r (hr.trans hs)).2
  have h1 : goodHit b lo hi ε a = t := (goodHit_eq hW).trans
    (firstHit_eq ((hm t le_rfl).symm ▸ hm') fun s hs => (hm s hs.le).symm ▸ hl' s hs)
  refine ⟨h1, ⟨ha, h1 ▸ ht⟩, ?_⟩
  unfold goodSeg
  rw [h1, ENNReal.toNNReal_coe]
  exact N42_1StageCurve.segment_eq a t (N4_3Start.eta_continuous hg)

theorem not_path_prefix (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) : ¬ a.path.Prefix (a.segment t) := by
  intro hp
  obtain ⟨u, hu1, hu2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htu : t < u := ENNReal.coe_lt_coe.1 hu1
  have hL := clock_raw_pos_alive hg hW h0 (zero_le.trans_lt ht)
  have h1 : (a.segment u).trace ⊆ (a.segment t).trace :=
    (N2_3.trace_prefix (segment_prefix_path_alive hg hL u)).trans (N2_3.trace_prefix hp)
  rw [trace_segment_generated hg, trace_segment_generated hg] at h1
  have h2 : a.track u ⊆ a.track t := (Set.image_subset_image_iff pt_injective).1 h1
  have h3 : a.track t ⊆ a.track u := Set.image_mono (Icc_subset_Icc_right htu.le)
  exact htu.ne (time_eq_of_track_eq hg hW h0 ht hu2 (h3.antisymm h2))

/-- The segments up to the first good times form an antichain. -/
theorem antichain_goodSeg : Antichain (goodSeg b lo hi ε '' goodSet b lo hi ε) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ hp
  obtain ⟨hg', hW', h0'⟩ := gen_facts ha'.1
  obtain ⟨t', ht', -, hs', -, -⟩ := goodSet_spec ha'
  have hl : 0 < a'.life := zero_le.trans_lt ht'
  have hL := clock_raw_pos_alive hg' hW' h0' hl
  rw [hs'] at hp
  have hne : goodSeg b lo hi ε a ≠ a'.path := fun he =>
    not_path_prefix hg' hW' h0' ht' (he ▸ hp)
  obtain ⟨s, hs, hse⟩ := segment_of_prefix hg' hW' h0' hl
    (StrongMarkov.prefix_trans hp (segment_prefix_path_alive hg' hL t')) hne
  exact hse.symm.trans (goodHit_of_segment ha'.1 ha hs hse).2.2.symm

end Hits

/-! ### Closed images on the law of the stage -/

section Images

variable {Ω C : Type}

theorem exists_closed_image_cont [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [TopologicalSpace C] [T2Space C] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → C}
    (hX : Continuous X) {G : Set Ω} (hG : MeasurableSet G) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ K, IsClosed K ∧ K ⊆ X '' G ∧ P (G \ X ⁻¹' K) ≤ δ := by
  obtain ⟨Q, hQG, hQc, hQ⟩ := hG.exists_isCompact_lt_add (measure_ne_top P G) hδ
  refine ⟨X '' Q, (hQc.image hX).isClosed, image_mono hQG, ?_⟩
  calc P (G \ X ⁻¹' (X '' Q)) ≤ P (G \ Q) :=
        measure_mono (sdiff_subset_sdiff_right (subset_preimage_image X Q))
    _ = P G - P Q := measure_sdiff hQG hQc.isClosed.measurableSet.nullMeasurableSet
        (measure_ne_top P _)
    _ ≤ δ := tsub_le_iff_left.2 hQ.le

/-- The image of a measurable set contains a closed set that misses little mass. -/
theorem exists_closed_image [MeasurableSpace Ω] [StandardBorelSpace Ω] [TopologicalSpace C]
    [T2Space C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → C} (hX : Measurable X) {G : Set Ω} (hG : MeasurableSet G)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) : ∃ K, IsClosed K ∧ K ⊆ X '' G ∧ P (G \ X ⁻¹' K) ≤ δ := by
  letI := upgradeStandardBorel Ω
  obtain ⟨t', hle, hc, hpol⟩ := hX.exists_continuous
  have hb : @BorelSpace Ω t' _ :=
    ⟨(eq_borel_upgradeStandardBorel Ω).trans (@borel_eq_borel_of_le Ω t'
      (upgradeStandardBorel Ω).toTopologicalSpace hpol
      (upgradeStandardBorel Ω).toPolishSpace hle).symm⟩
  exact @exists_closed_image_cont Ω C t' hpol _ hb _ _ P _ X hc G hG δ hδ

variable {k : ℝ} {w : Word}

/-- The law of the stage is carried by a standard Borel space. -/
theorem exists_model_canon (hk : 0 < k) (hw : w.ordered)
    {π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens)}
    [IsProbabilityMeasure π] (hπ : CanonCond k (wdOf w) π) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (A : Ω → Stage), Measurable A ∧ P.map A = stageLaw k w := by
  haveI : StandardBorelSpace (ULift.{0} (XCode w.left.length w.right.length) ×
    LQGMetric.DistOn upperHalfPlaneOpens) := standardBorel_lift _ _
  haveI : IsProbabilityMeasure (liftμ.{0} π) := by unfold liftμ; infer_instance
  have hC := isOptionalHullCoupling_canon hk hπ
  let A : ULift.{0} (XCode w.left.length w.right.length) ×
      LQGMetric.DistOn upperHalfPlaneOpens → Stage :=
    stageOfC w (fun t p => Wl t p.1) (fun i t p => cvL p.1.down i t)
      (fun j t p => cvR p.1.down j t) (fun p => cζ p.1.down)
  have hAm : Measurable A := measurable_stageOfC hC
  have hJ : Measurable fun ω => ((A ω, (ω.2 : HField)) : Stage × HField) :=
    hAm.prodMk measurable_snd
  have hlaw : (liftμ.{0} π).map (fun ω => ((A ω, (ω.2 : HField)) : Stage × HField)) =
      coupled k w :=
    N2_3.isCoupledLaw_unique hk hw (isCoupledLaw_of_coupling hk hw hC) (N4_1.coupled_spec hk hw)
  refine ⟨ULift.{0} (XCode w.left.length w.right.length) ×
    LQGMetric.DistOn upperHalfPlaneOpens, inferInstance, inferInstance, liftμ.{0} π,
    inferInstance, A, hAm, ?_⟩
  rw [← N15_6.coupled_fst hk hw, ← hlaw, Measure.map_map measurable_fst hJ]
  rfl

theorem exists_closed_image_stage (hk : 0 < k) (hw : w.ordered) {X : Stage → Curve}
    (hX : Measurable X) {G : Set Stage} (hG : MeasurableSet G) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ K, IsClosed K ∧ K ⊆ X '' G ∧ stageLaw k w (G \ X ⁻¹' K) ≤ δ := by
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  obtain ⟨Ω, _, _, P, _, A, hA, hP⟩ := exists_model_canon hk hw hπ
  obtain ⟨K, hK, hKs, hKP⟩ := exists_closed_image (P := P) (hX.comp hA) (hA hG) hδ
  refine ⟨K, hK, hKs.trans ?_, ?_⟩
  · rintro _ ⟨ω, hω, rfl⟩
    exact ⟨A ω, hω, rfl⟩
  · rw [← hP, Measure.map_apply hA (hG.diff (hX hK.measurableSet))]
    exact hKP

end Images

/-! ### The words seen from the stop -/

section Words

variable {k : ℝ} {w : Word} {a : Stage}

/-- The almost sure properties of a stage used at the stop. -/
structure Fine (w : Word) (a : Stage) : Prop where
  gen : a ∈ Gen
  life : 0 < a.life
  ready : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (a.reword w t).ready
  trans : a.toDrive.transports w

theorem ae_fine (hk : ordinary k) (hw : w.ready) : ∀ᵐ a ∂stageLaw k w, Fine w a := by
  haveI : Nonempty HField := ⟨0⟩
  haveI := N4_1.isProbabilityMeasure_coupled hk.1 hw.1
  have h1 : ∀ᵐ a ∂stageLaw k w, a ∈ Gen := by
    rw [← N15_6.coupled_fst hk.1 hw.1]
    exact N22_1.ae_fst_pred (ae_gen_of_coupled (N4_1.coupled_spec hk.1 hw.1))
  have h2 : ∀ᵐ a ∂stageLaw k w, ∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life := by
    rw [← N15_6.coupled_fst hk.1 hw.1]
    exact N22_1.ae_fst_pred (A := fun a : Stage => ∃ B : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i)
        (fun j => a.toDrive.right w j) B a.life)
      (N27_4.ae_isIntegratedSLEPath_coupled hk.1 hw.1)
  have h3 : ∀ᵐ a ∂stageLaw k w, a.toDrive.transports w := by
    obtain ⟨e, X, h, ⟨hX, ⟨F, B, hC⟩, hfg⟩, -⟩ := N4_1.coupled_spec hk.1 hw.1
    exact (N4_5StageFacts.ae_stageFacts hk hw hC hX hfg).mono
      fun a ha => ha.2.2.2.2.1
  filter_upwards [h1, h2, h3] with a h4 h5 h6
  obtain ⟨B, hB⟩ := h5
  refine ⟨h4, pos_iff_ne_zero.2 fun h0 => ?_, fun t ht => N15_1M.ready_reword_of_path hB ht, h6⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h7, -⟩ := hB
  exact hw.2 (h7 h0)

theorem right_image (hW : Continuous a.W) (htr : a.toDrive.transports w) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (j : Fin w.right.length) :
    a.toDrive.right w j t = rightImg (fun s : ℝ => a.W s.toNNReal) (w.xR j) t := by
  obtain ⟨v, hv, he⟩ := (htr t ht).2 j
  rw [he ⟨zero_le, le_rfl⟩, (Certify2426.isRightForceImage_iff.1 hv).2.2.2]
  exact Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal) t.coe_nonneg
    (fun s hs => (N4_5ZH.stop_agree a t s hs).symm) _

theorem left_image (hW : Continuous a.W) (htr : a.toDrive.transports w) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (i : Fin w.left.length) :
    a.toDrive.left w i t = -rightImg (fun s : ℝ => -a.W s.toNNReal) (-w.xL i) t := by
  obtain ⟨v, hv, he⟩ := (htr t ht).1 i
  rw [he ⟨zero_le, le_rfl⟩, (Certify2426.isLeftForceImage_iff.1 hv).2.2.2]
  congr 1
  exact Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal).neg t.coe_nonneg
    (fun s hs => congrArg Neg.neg (N4_5ZH.stop_agree a t s hs).symm) _

theorem hasWeights_reword {l r : List ℝ} (h : w.hasWeights l r) (t : ℝ≥0) :
    (a.reword w t).hasWeights l r := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [← h1]
    change (List.ofFn fun i => (a.toDrive.left w i t - a.W t, w.ρL i)).map Prod.snd = _
    rw [List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get w.left, List.map_ofFn]
    rfl
  · rw [← h2]
    change (List.ofFn fun i => (a.toDrive.right w i t - a.W t, w.ρR i)).map Prod.snd = _
    rw [List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get w.right, List.map_ofFn]
    rfl

/-- Two images of points at distance at most `2 b` stay at distance at most `2 b`. -/
theorem image_near {u : ℝ → ℝ} (hu : Continuous u) {x b t : ℝ} (ht : 0 ≤ t) (hx : |x| ≤ b) :
    0 ≤ rightImg u b t - rightImg u x t ∧ rightImg u b t - rightImg u x t ≤ 2 * b := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have h3 := rightImg_mono_index hu ht h2
  have h4 := Sec7.R5Fresh.rightImg_le_add_index hu ht h2
  exact ⟨by linarith, by linarith⟩

/-- The record at a good time. -/
theorem near_of_margin {l r : List ℝ} {b lo hi ε : ℝ} (he : 0 < ε) (hlo : 0 < lo)
    (hw : w.hasWeights l r) (hb : ∀ x ∈ w.marks, |x| ≤ b) (hf : Fine w a) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hm : 0 ≤ margin b lo hi ε a.W t) :
    (a.reword w t).hasWeights l r ∧ (a.reword w t).ready ∧
      comparableGaps ε (gapL a.W b t) (gapR a.W b t) ∧ lo ≤ gapL a.W b t + gapR a.W b t ∧
      (∀ x ∈ (a.reword w t).sites .left, |x + gapL a.W b t| ≤ 2 * b) ∧
      (∀ x ∈ (a.reword w t).sites .right, |x - gapR a.W b t| ≤ 2 * b) := by
  obtain ⟨-, hW, -⟩ := gen_facts hf.gen
  have hWc : Continuous fun s : ℝ => a.W s.toNNReal := hW.comp continuous_real_toNNReal
  obtain ⟨h1, -, h2, h3⟩ := margin_nonneg.1 hm
  have h4 : 0 < ε * gapSum a.W b t := mul_pos he (hlo.trans_le h1)
  refine ⟨hasWeights_reword hw t, hf.ready t ht, ⟨h4.trans_le h2, h4.trans_le h3, h2, h3⟩, h1,
    ?_, ?_⟩
  · rintro x ⟨β, hx⟩
    obtain ⟨i, hi⟩ := List.mem_ofFn.1
      (show (x, β) ∈ List.ofFn fun i => (a.toDrive.left w i t - a.W t, w.ρL i) from hx)
    have hx1 : a.toDrive.left w i t - a.W t = x := congrArg Prod.fst hi
    have h5 : |-w.xL i| ≤ b := by
      rw [abs_neg]
      exact hb _ (Or.inr (Or.inl ⟨i, rfl⟩))
    obtain ⟨h6, h7⟩ := image_near (u := fun s : ℝ => -a.W s.toNNReal) hWc.neg t.coe_nonneg h5
    have h8 : x + gapL a.W b t = rightImg (fun s : ℝ => -a.W s.toNNReal) b t -
        rightImg (fun s : ℝ => -a.W s.toNNReal) (-w.xL i) t := by
      rw [← hx1, left_image hW hf.trans ht i]
      change _ + (rightImg (fun s : ℝ => -a.W s.toNNReal) b t - -a.W t) = _
      ring
    rw [h8, abs_of_nonneg h6]
    exact h7
  · rintro x ⟨β, hx⟩
    obtain ⟨i, hi⟩ := List.mem_ofFn.1
      (show (x, β) ∈ List.ofFn fun i => (a.toDrive.right w i t - a.W t, w.ρR i) from hx)
    have hx1 : a.toDrive.right w i t - a.W t = x := congrArg Prod.fst hi
    obtain ⟨h6, h7⟩ := image_near (u := fun s : ℝ => a.W s.toNNReal) hWc t.coe_nonneg (hb (w.xR i) (Or.inr (Or.inr ⟨i, rfl⟩)))
    have h8 : gapR a.W b t - x = rightImg (fun s : ℝ => a.W s.toNNReal) b t -
        rightImg (fun s : ℝ => a.W s.toNNReal) (w.xR i) t := by
      rw [← hx1, right_image hW hf.trans ht i]
      change (rightImg (fun s : ℝ => a.W s.toNNReal) b t - a.W t) - _ = _
      ring
    rw [abs_sub_comm, h8, abs_of_nonneg h6]
    exact h7

end Words

/-! ### The rule -/

section Rule

variable {a : Stage} {b lo hi ε ρ : ℝ} {K : Set Curve}

/-- Before the outer radius the rule stops exactly the stages whose first good segment is in `K`. -/
theorem before_iff (hK : IsClosed K) (hKs : K ⊆ goodSeg b lo hi ε '' goodSet b lo hi ε)
    (hρ : ∀ c ∈ goodSet b lo hi ε, (goodSeg b lo hi ε c).finiteTrace ⊆ Metric.ball (0 : ℂ) ρ)
    (ha : a ∈ Gen) (hl : 0 < a.life) :
    (a ∈ (antichainStop K).before ρ ↔ a ∈ goodSet b lo hi ε ∧ goodSeg b lo hi ε a ∈ K) ∧
      (a ∈ (antichainStop K).before ρ →
        ((antichainStop K).time a : ℝ≥0∞) = goodHit b lo hi ε a) := by
  have hanti : Antichain K := fun c hc d hd => antichain_goodSeg c (hKs hc) d (hKs hd)
  have hV := antichainStop_valid hK hanti
  obtain ⟨hg, hW, h0⟩ := gen_facts ha
  have h1 : a ∈ (antichainStop K).before ρ →
      (a ∈ goodSet b lo hi ε ∧ goodSeg b lo hi ε a ∈ K) ∧
        ((antichainStop K).time a : ℝ≥0∞) = goodHit b lo hi ε a := by
    intro h
    obtain ⟨c, hc, hcp, hcut, hne⟩ := antichainStop_live hanti h.1
    obtain ⟨t, ht, hts⟩ := segment_of_prefix hg hW h0 hl hcp hne
    obtain ⟨a', ha', hac⟩ := hKs hc
    obtain ⟨h2, h3, h4⟩ := goodHit_of_segment ha ha' ht (hts.trans hac.symm)
    refine ⟨⟨h3, ?_⟩, ?_⟩
    · rw [h4, hts]
      exact hc
    · rw [h2, time_eq hg hW h0 ht (hts.trans hcut.symm)]
  refine ⟨⟨fun h => (h1 h).1, ?_⟩, fun h => (h1 h).2⟩
  rintro ⟨h2, h3⟩
  have h5 := hρ a h2
  obtain ⟨t, ht, -, hs, -, -⟩ := goodSet_spec h2
  rw [hs] at h3 h5
  obtain ⟨h6, h7⟩ := antichainStop_self hanti h3
  exact (before_of_segment hV hg hW h0 ht h6 h7 h5).1

end Rule

/-! ### The outer radius -/

section Radii

variable {a : Stage} {b R ε : ℝ}

theorem two_lt_rpow (hR : 16 < R) : 2 < R ^ ((1 : ℝ) / 4) := by
  have h1 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h1]
  exact Real.rpow_lt_rpow (by norm_num) hR (by norm_num)

/-- The first good time is positive. -/
theorem goodHit_pos (hb : 0 < b) (hR : 16 < R)
    (h : a ∈ goodSet b (b * R ^ ((1 : ℝ) / 4)) (b * Real.sqrt R) ε) {t : ℝ≥0}
    (ht : goodHit b (b * R ^ ((1 : ℝ) / 4)) (b * Real.sqrt R) ε a = t) : 0 < t := by
  obtain ⟨-, hW, h0⟩ := gen_facts h.1
  obtain ⟨t', -, h1, -, h2, -⟩ := goodSet_spec h
  have h3 : t' = t := ENNReal.coe_injective (h1.symm.trans ht)
  subst h3
  refine pos_iff_ne_zero.2 fun h4 => ?_
  rw [h4] at h2
  have h5 := (margin_nonneg.1 h2).1
  rw [gapSum_zero hW h0 hb.le] at h5
  nlinarith [two_lt_rpow hR]

/-- Up to the first good time the trace stays in the ball of radius `R b`. -/
theorem goodSeg_ball (hb : 0 < b) (hR : 16 < R)
    (h : a ∈ goodSet b (b * R ^ ((1 : ℝ) / 4)) (b * Real.sqrt R) ε) :
    (goodSeg b (b * R ^ ((1 : ℝ) / 4)) (b * Real.sqrt R) ε a).finiteTrace ⊆
      Metric.ball (0 : ℂ) (R * b) := by
  obtain ⟨hg, hW, h0⟩ := gen_facts h.1
  obtain ⟨t, ht, h1, h2, h3, -⟩ := goodSet_spec h
  rw [h2, finiteTrace_segment hg]
  refine (track_subset_closedBall hg hW h0 hb.le (goodHit_pos hb hR h h1) ht).trans
    (Metric.closedBall_subset_ball ?_)
  have h4 := (margin_nonneg.1 h3).2.1
  have h5 : 4 < Real.sqrt R := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) hR
  have h6 : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
  have h7 : 7 / 4 * Real.sqrt R < R := by nlinarith
  nlinarith

end Radii

/-! ### The stop -/

/-- The empty rule. -/
def noStop : PrefixStop := ⟨∅, id⟩

theorem noStop_valid : noStop.Valid := ⟨MeasurableSet.empty, measurable_id, fun _ h => h.elim⟩

theorem noStop_before (ρ : ℝ) : noStop.before ρ = ∅ :=
  eq_empty_of_forall_notMem fun _ h => h.1.1.elim

theorem hit_margin {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) {b R ε : ℝ} (hb : 0 ≤ b)
    {t : ℝ≥0} (h : Hit106 a b R ε t) :
    0 ≤ margin b (b * R ^ ((1 : ℝ) / 4)) (b * Real.sqrt R) ε a.W t := by
  have h1 : a.W t - a.imageOf .left (-b) t = gapL a.W b t := by
    rw [imageOf_left hW h0 hb]
    change _ = rightImg (fun s : ℝ => -a.W s.toNNReal) b t - -a.W t
    ring
  have h2 : a.imageOf .right b t - a.W t = gapR a.W b t := by
    rw [imageOf_right hW h0 hb]
    rfl
  obtain ⟨-, h3, h4, h5⟩ := h
  rw [h1, h2] at h3 h4 h5
  exact margin_nonneg.2 ⟨h3, h4, h5.2.2.1, h5.2.2.2⟩

/-- For a large radius the closed part of the first good segments gives the stop. -/
theorem exists_stop {k : ℝ} (hk : ordinary k) {l r : List ℝ} {ε C c : ℝ} (he : 0 < ε)
    (hE : Errors106 k l r ε C c) {w : Word} (hw : Input106 k l r w) {b R : ℝ}
    (hb : Radius106 w b R) (hR : 16 < R) :
    ∃ S, Cut106 k l r w b R ε ((C + 1) * R ^ (-c)) S := by
  have hR0 : 0 < R := by linarith
  haveI := StageLaw.isProbabilityMeasure_stageLaw hk.1 hw.2.1.1
  set lo : ℝ := b * R ^ ((1 : ℝ) / 4) with hlo
  set hi : ℝ := b * Real.sqrt R with hhi
  have hlo0 : 0 < lo := mul_pos hb.1 (Real.rpow_pos_of_pos hR0 _)
  have hp : 0 < R ^ (-c) := Real.rpow_pos_of_pos hR0 _
  obtain ⟨K, hK, hKs, hKm⟩ := exists_closed_image_stage hk.1 hw.2.1.1
    (measurable_goodSeg (b := b) (lo := lo) (hi := hi) (ε := ε)) measurableSet_goodSet
    (ENNReal.ofReal_pos.2 hp).ne'
  have hanti : Antichain K := fun c hc d hd => antichain_goodSeg c (hKs hc) d (hKs hd)
  have hfine := ae_fine hk hw.2.1
  have hiff : ∀ᵐ a ∂stageLaw k w, a ∈ (antichainStop K).before (R * b) ↔
      a ∈ goodSet b lo hi ε ∩ goodSeg b lo hi ε ⁻¹' K := hfine.mono fun a ha =>
    (before_iff hK hKs (fun c hc => goodSeg_ball hb.1 hR hc) ha.gen ha.life).1
  have hN : NullMeasurableSet ((antichainStop K).before (R * b)) (stageLaw k w) :=
    (measurableSet_goodSet.inter (measurable_goodSeg hK.measurableSet)).nullMeasurableSet.congr
      (Filter.eventuallyEqSet_iff.2 (hiff.mono fun a ha => ha.symm))
  refine ⟨antichainStop K, antichainStop_valid hK hanti, hN, ?_, ?_⟩
  · have h1 : stageLaw k w {a | a.life = ⊤ ∧ a ∉ (antichainStop K).before (R * b)} ≤
        stageLaw k w ({a | a.life = ⊤ ∧ ¬ ∃ t, Hit106 a b R ε t} ∪
          (goodSet b lo hi ε \ goodSeg b lo hi ε ⁻¹' K)) := by
      refine measure_mono_ae ?_
      filter_upwards [hiff, hfine] with a h2 h3 h4
      obtain ⟨-, hW, h0⟩ := gen_facts h3.gen
      by_cases h5 : ∃ t, Hit106 a b R ε t
      · obtain ⟨t, ht⟩ := h5
        have h6 : a ∈ goodSet b lo hi ε := by
          refine ⟨h3.gen, ?_⟩
          rw [goodHit_eq hW, h4.1]
          exact (firstHit_le (hit_margin hW h0 hb.1.le ht)).trans_lt ENNReal.coe_lt_top
        exact Or.inr ⟨h6, fun h7 => h4.2 (h2.2 ⟨h6, h7⟩)⟩
      · exact Or.inl ⟨h4.1, h5⟩
    have h2 : (stageLaw k w).real {a | a.life = ⊤ ∧ a ∉ (antichainStop K).before (R * b)} ≤
        (stageLaw k w).real ({a | a.life = ⊤ ∧ ¬ ∃ t, Hit106 a b R ε t} ∪
          (goodSet b lo hi ε \ goodSeg b lo hi ε ⁻¹' K)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) h1
    have h3 : (stageLaw k w).real (goodSet b lo hi ε \ goodSeg b lo hi ε ⁻¹' K) ≤ R ^ (-c) :=
      ENNReal.toReal_le_of_le_ofReal hp.le hKm
    calc _ ≤ _ := h2
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ C * R ^ (-c) + R ^ (-c) := add_le_add (hE w hw b R hb) h3
      _ = (C + 1) * R ^ (-c) := by ring
  · refine (ae_restrict_iff'₀ hN).2 ?_
    filter_upwards [hfine] with a ha h1
    obtain ⟨-, hW, h0⟩ := gen_facts ha.gen
    obtain ⟨h2, h3⟩ := before_iff hK hKs (fun c hc => goodSeg_ball hb.1 hR hc) ha.gen ha.life
    have h4 := (h2.1 h1).1
    obtain ⟨t, ht, h5, -, h6, -⟩ := goodSet_spec h4
    have h7 : (antichainStop K).time a = t := ENNReal.coe_injective ((h3 h1).trans h5)
    refine ⟨h7 ▸ goodHit_pos hb.1 hR h4 h5, ?_⟩
    rw [extremes_eq _ hW h0 hb.1.le, h7]
    exact near_of_margin he hlo0 hw.1 hb.2.1 ha ht h6

/-- A stop at a good time exists, up to a polynomially small loss. -/
theorem stop106 (k : ℝ) (hk : ordinary k) (l r : List ℝ)
    (ε C c : ℝ) (he : 0 < ε) (hC : 0 < C) (hc : 0 < c)
    (hw : Errors106 k l r ε C c) :
    ∃ A : ℝ, 0 < A ∧ ∀ w, Input106 k l r w → ∀ b R, Radius106 w b R →
      ∃ S, Cut106 k l r w b R ε (A*R^(-c)) S := by
  refine ⟨max (C + 1) (16 ^ c), lt_max_of_lt_left (by linarith), fun w hi b R hb => ?_⟩
  have hR0 : 0 < R := by linarith [hb.2.2]
  have hp : 0 < R ^ (-c) := Real.rpow_pos_of_pos hR0 _
  rcases lt_or_ge 16 R with hR | hR
  · obtain ⟨S, h1, h2, h3, h4⟩ := exists_stop hk he hw hi hb hR
    exact ⟨S, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le), h4⟩
  · haveI := StageLaw.isProbabilityMeasure_stageLaw hk.1 hi.2.1.1
    refine ⟨noStop, noStop_valid, ?_, ?_, ?_⟩
    · rw [noStop_before]
      exact MeasurableSet.empty.nullMeasurableSet
    · refine measureReal_le_one.trans ?_
      have h1 : R ^ c ≤ 16 ^ c := Real.rpow_le_rpow hR0.le hR hc.le
      have h2 : R ^ c * R ^ (-c) = 1 := by rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
      calc (1 : ℝ) = R ^ c * R ^ (-c) := h2.symm
        _ ≤ max (C + 1) (16 ^ c) * R ^ (-c) :=
          mul_le_mul_of_nonneg_right (h1.trans (le_max_right _ _)) hp.le
    · rw [noStop_before, Measure.restrict_empty]
      exact ae_zero.symm ▸ Filter.eventually_bot

end IGBlueprint.Lib.N10_6

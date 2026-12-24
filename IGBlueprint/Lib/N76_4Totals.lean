import IGBlueprint.Lib.N76_4Poisson
import IGBlueprint.Lib.N76_1Readings

/-! Node 76.4, the side lengths of the beads in a time window: their law is the density of the
wedge, shifted windows have the same law, and the densities satisfy the Chapman-Kolmogorov
equation at every point. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_4Poisson

/-- The length of one side of a bead with field `k`. -/
def fieldLength (γ : ℝ) (s : Side) (k : Fld quantumStrip) : ℝ≥0∞ :=
  stripLengthLimit γ (stripShore k s) univ

theorem measurable_fieldLength (γ : ℝ) (s : Side) : Measurable (fieldLength γ s) :=
  (Measure.measurable_coe MeasurableSet.univ).comp
    ((IGBlueprint.Lib.N76_1Readings.measurable_stripLengthLimit γ).comp
      (IGBlueprint.Lib.N76_1Readings.measurable_stripShore s))

/-- The total length of one side of the beads of a point measure. -/
def mass (γ : ℝ) (s : Side) (m : Measure (ℝ × Fld quantumStrip)) : ℝ≥0∞ :=
  ∫⁻ p, fieldLength γ s p.2 ∂m

def totals (γ : ℝ) (m : Measure (ℝ × Fld quantumStrip)) : ℝ × ℝ :=
  ((mass γ .left m).toReal, (mass γ .right m).toReal)

/-- The beads with time in `J`, as a point measure. -/
def part (J : Set ℝ) (D : BeadSequence) : Measure (ℝ × Fld quantumStrip) :=
  (beadMeasure D).restrict (J ×ˢ univ)

theorem measurable_mass (γ : ℝ) (s : Side) : Measurable (mass γ s) :=
  Measure.measurable_lintegral ((measurable_fieldLength γ s).comp measurable_snd)

theorem measurable_totals (γ : ℝ) : Measurable (totals γ) :=
  (measurable_mass γ .left).ennreal_toReal.prodMk (measurable_mass γ .right).ennreal_toReal

theorem measurable_part {J : Set ℝ} (hJ : MeasurableSet J) : Measurable (part J) :=
  (measurable_restrict (hJ.prod MeasurableSet.univ)).comp measurable_beadMeasure

theorem config_part (t : ℝ) (D : BeadSequence) :
    bridgeConfiguration t D = part (Ioo 0 t) D :=
  configuration_eq t D

theorem mass_part (γ : ℝ) (s : Side) (D : BeadSequence) {J : Set ℝ} (hJ : MeasurableSet J) :
    mass γ s (part J D) = sideMass γ D s J := by
  have hf : Measurable fun p : ℝ × Fld quantumStrip => fieldLength γ s p.2 :=
    (measurable_fieldLength γ s).comp measurable_snd
  unfold mass part beadMeasure sideMass
  rw [Measure.restrict_sum _ (hJ.prod MeasurableSet.univ), lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [restrict_dirac' (hJ.prod MeasurableSet.univ)]
  by_cases h : (D n).1 ∈ J
  · rw [if_pos (show ((D n).1, (D n).2.field) ∈ J ×ˢ univ from ⟨h, mem_univ _⟩), if_pos h,
      lintegral_dirac' _ hf]
    rfl
  · rw [if_neg (fun h' => h h'.1), if_neg h, lintegral_zero_measure]

theorem totals_part (γ : ℝ) (D : BeadSequence) {J : Set ℝ} (hJ : MeasurableSet J) :
    totals γ (part J D) = beadTotals γ D J := by
  unfold totals beadTotals
  rw [mass_part γ .left D hJ, mass_part γ .right D hJ]

theorem measurable_beadTotals (γ : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable fun D => beadTotals γ D J := by
  have e : (fun D => beadTotals γ D J) = totals γ ∘ part J :=
    funext fun D => (totals_part γ D hJ).symm
  rw [e]
  exact (measurable_totals γ).comp (measurable_part hJ)

theorem part_union {J K : Set ℝ} (hK : MeasurableSet K) (h : Disjoint J K) (D : BeadSequence) :
    part (J ∪ K) D = part J D + part K D := by
  unfold part
  rw [union_prod, Measure.restrict_union (h.set_prod_left _ _) (hK.prod MeasurableSet.univ)]

theorem mass_add (γ : ℝ) (s : Side) (a b : Measure (ℝ × Fld quantumStrip)) :
    mass γ s (a + b) = mass γ s a + mass γ s b :=
  lintegral_add_measure _ _ _

theorem totals_add (γ : ℝ) {a b : Measure (ℝ × Fld quantumStrip)}
    (ha : ∀ s, mass γ s a ≠ ⊤) (hb : ∀ s, mass γ s b ≠ ⊤) :
    totals γ (a + b) = totals γ a + totals γ b := by
  unfold totals
  rw [mass_add, mass_add, ENNReal.toReal_add (ha _) (hb _), ENNReal.toReal_add (ha _) (hb _)]
  rfl

/-- The data of a wedge with densities: Poisson beads and the density of the side totals. -/
structure Wedge (γ : ℝ) (P : Measure BeadSequence) (N : Measure (Fld quantumStrip))
    (q : ℝ → ℝ × ℝ → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  sigma : SigmaFinite N
  counts : PoissonCounts P beadMeasure ((volume.restrict (Ioi 0)).prod N)
  dens : hasBeadDensities γ P q

variable {γ : ℝ} {P : Measure BeadSequence} {N : Measure (Fld quantumStrip)}
  {q : ℝ → ℝ × ℝ → ℝ}

theorem Wedge.continuous (hw : Wedge γ P N q) {t : ℝ} (ht : 0 < t) : Continuous (q t) := by
  have h := hw.dens.1
  have : Continuous fun y : ℝ × ℝ => ((t, y) : ℝ × (ℝ × ℝ)) := by fun_prop
  exact h.comp_continuous this fun y => ⟨ht, mem_univ _⟩

theorem Wedge.nonneg (hw : Wedge γ P N q) {t : ℝ} (ht : 0 < t) (y : ℝ × ℝ) : 0 ≤ q t y := by
  by_cases h : 0 < y.1 ∧ 0 < y.2
  · exact (hw.dens.2.2.2 t y.1 y.2 ht h.1 h.2).le
  · rw [not_and_or, not_lt, not_lt] at h
    exact (hw.dens.2.2.1 t y.1 y.2 ht h).ge

theorem Wedge.zero (hw : Wedge γ P N q) {t : ℝ} (ht : 0 < t) {y : ℝ × ℝ}
    (h : y.1 ≤ 0 ∨ y.2 ≤ 0) : q t y = 0 :=
  hw.dens.2.2.1 t y.1 y.2 ht h

theorem Wedge.measurable_ofReal (hw : Wedge γ P N q) {t : ℝ} (ht : 0 < t) :
    Measurable fun y => ENNReal.ofReal (q t y) :=
  (hw.continuous ht).measurable.ennreal_ofReal

/-- A window inside the positive times carries the intensity Lebesgue times the disk law. -/
theorem intensity_restrict (hN : SigmaFinite N) {J : Set ℝ} (hJ : J ⊆ Ioi 0) :
    ((volume.restrict (Ioi (0 : ℝ))).prod N).restrict (J ×ˢ univ) =
      (volume.restrict J).prod N := by
  rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict' measurableSet_Ioi,
    inter_eq_self_of_subset_left hJ]

theorem Wedge.part_counts (hw : Wedge γ P N q) {J : Set ℝ} (hJm : MeasurableSet J)
    (hJ : J ⊆ Ioi 0) : PoissonCounts P (part J) ((volume.restrict J).prod N) := by
  haveI := hw.sigma
  have h := hw.counts.restrict (hJm.prod (MeasurableSet.univ (α := Fld quantumStrip)))
  rwa [intensity_restrict hw.sigma hJ] at h

/-- The law of the side totals of a window of length `d` is the density `q d`. -/
theorem Wedge.law_totals (hw : Wedge γ P N q) {J : Set ℝ} (hJm : MeasurableSet J)
    (hJ : J ⊆ Ioi 0) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hae : J =ᵐ[volume] Ioo a (a + d)) :
    P.map (fun D => totals γ (part J D)) =
      volume.withDensity (fun y => ENNReal.ofReal (q d y)) := by
  haveI := hw.prob
  haveI := hw.sigma
  set c : ℝ × Fld quantumStrip → ℝ × Fld quantumStrip := Prod.map (fun t => t + a) id with hc
  have hcm : Measurable c := (measurable_add_const a).prodMap measurable_id
  have hI : Ioo 0 d ⊆ Ioi (0 : ℝ) := Ioo_subset_Ioi_self
  have h0 := (hw.part_counts measurableSet_Ioo hI).map hcm
  have hint : ((volume.restrict (Ioo 0 d)).prod N).map c = (volume.restrict J).prod N := by
    have h1 : (volume.restrict (Ioo 0 d)).map (fun t => t + a) =
        volume.restrict (Ioo a (a + d)) := by
      have h2 := (measurePreserving_add_right volume a).restrict_preimage
        (measurableSet_Ioo : MeasurableSet (Ioo a (a + d)))
      rw [preimage_add_const_Ioo, sub_self, add_sub_cancel_left] at h2
      exact h2.map_eq
    rw [hc, ← Measure.map_prod_map _ _ (measurable_add_const a) measurable_id, h1,
      Measure.map_id, Measure.restrict_congr_set hae]
  rw [hint] at h0
  have hlaw := law_unique (measurable_part hJm) ((Measure.measurable_map c hcm).comp
    (measurable_part measurableSet_Ioo)) (hw.part_counts hJm hJ) h0
  have h3 := congrArg (fun Q => Q.map (totals γ)) hlaw
  rw [Measure.map_map (measurable_totals γ) (measurable_part hJm),
    Measure.map_map (measurable_totals γ) ((Measure.measurable_map c hcm).comp
      (measurable_part measurableSet_Ioo))] at h3
  have h4 : totals γ ∘ ((fun m => m.map c) ∘ part (Ioo 0 d)) =
      fun D => beadTotals γ D (Ioo 0 d) := by
    funext D
    have h5 : ∀ s, mass γ s ((part (Ioo 0 d) D).map c) = mass γ s (part (Ioo 0 d) D) := by
      intro s
      unfold mass
      exact lintegral_map (show Measurable fun p : ℝ × Fld quantumStrip => fieldLength γ s p.2 from
        (measurable_fieldLength γ s).comp measurable_snd) hcm
    rw [← totals_part γ D measurableSet_Ioo]
    simp only [Function.comp_apply, totals, h5]
  rw [h4, (hw.dens.2.1 d hd).2] at h3
  exact h3

/-- The side masses of a window are a.s. finite. -/
theorem Wedge.ae_mass_ne_top (hw : Wedge γ P N q) {J : Set ℝ} (hJm : MeasurableSet J)
    (hJ : J ⊆ Ioi 0) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hae : J =ᵐ[volume] Ioo a (a + d)) :
    ∀ᵐ D ∂P, ∀ s, mass γ s (part J D) ≠ ⊤ := by
  have h0 : volume.withDensity (fun y => ENNReal.ofReal (q d y))
      {y : ℝ × ℝ | y.1 = 0 ∨ y.2 = 0} = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    have e : {y : ℝ × ℝ | y.1 = 0 ∨ y.2 = 0} = ({0} ×ˢ univ) ∪ (univ ×ˢ {0}) := by
      ext y
      simp
    rw [e]
    refine measure_union_null ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hm : Measurable fun D => totals γ (part J D) :=
    (measurable_totals γ).comp (measurable_part hJm)
  have hS : MeasurableSet {y : ℝ × ℝ | y.1 = 0 ∨ y.2 = 0} :=
    (measurable_fst (measurableSet_singleton 0)).union
      (measurable_snd (measurableSet_singleton 0))
  rw [← hw.law_totals hJm hJ ha hd hae, Measure.map_apply hm hS] at h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with D hD s hs
  refine hD ?_
  cases s
  · exact Or.inl (by simp [totals, hs])
  · exact Or.inr (by simp [totals, hs])

/-- The convolution of the densities. -/
def convDens (q : ℝ → ℝ × ℝ → ℝ) (a b : ℝ) (z : ℝ × ℝ) : ℝ := ∫ x, q a x * q b (z - x)

theorem Wedge.support (hw : Wedge γ P N q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z x : ℝ × ℝ}
    {R : ℝ} (hz1 : z.1 ≤ R) (hz2 : z.2 ≤ R) (hx : x ∉ Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) R) :
    q a x * q b (z - x) = 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have hx0 : 0 < x.1 ∧ 0 < x.2 := by
    refine ⟨lt_of_not_ge fun h => h1 (hw.zero ha (Or.inl h)),
      lt_of_not_ge fun h => h1 (hw.zero ha (Or.inr h))⟩
  have hzx : 0 < (z - x).1 ∧ 0 < (z - x).2 := by
    refine ⟨lt_of_not_ge fun h => h2 (hw.zero hb (Or.inl h)),
      lt_of_not_ge fun h => h2 (hw.zero hb (Or.inr h))⟩
  simp only [Prod.fst_sub, Prod.snd_sub] at hzx
  exact hx ⟨⟨hx0.1.le, by linarith⟩, ⟨hx0.2.le, by linarith⟩⟩

theorem Wedge.integrable_conv (hw : Wedge γ P N q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (z : ℝ × ℝ) : Integrable fun x => q a x * q b (z - x) := by
  have hc : Continuous fun x => q a x * q b (z - x) :=
    (hw.continuous ha).mul ((hw.continuous hb).comp (continuous_const.sub continuous_id))
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) (max z.1 z.2) ×ˢ
      Icc (0 : ℝ) (max z.1 z.2))) fun x hx => ?_)
  exact hw.support ha hb (le_max_left _ _) (le_max_right _ _) hx

theorem Wedge.continuous_conv (hw : Wedge γ P N q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (convDens q a b) := by
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  set R : ℝ := max z0.1 z0.2 + 1 with hR
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) R with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hca := hw.continuous ha
  have hcb := hw.continuous hb
  obtain ⟨Ma, hMa⟩ := hKc.exists_bound_of_continuousOn hca.continuousOn
  obtain ⟨Mb, hMb⟩ := ((isCompact_closedBall z0 1).prod hKc).exists_bound_of_continuousOn
    (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => q b (p.1 - p.2))
    (hcb.comp (continuous_fst.sub continuous_snd)).continuousOn
  refine continuousAt_of_dominated (bound := K.indicator fun _ => Ma * Mb)
    (Eventually.of_forall fun z => ((hw.integrable_conv ha hb z).aestronglyMeasurable)) ?_
    ((integrable_indicator_iff hKc.measurableSet).2 (integrableOn_const hKc.measure_lt_top.ne))
    (ae_of_all _ fun x => (continuous_const.mul
      (hcb.comp (continuous_id.sub continuous_const))).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds z0 one_pos] with z hz
  refine ae_of_all _ fun x => ?_
  have hd : dist z z0 ≤ 1 := hz
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hd
  have hz1 : z.1 ≤ R := by
    have := le_max_left z0.1 z0.2
    linarith [hd.1.2]
  have hz2 : z.2 ≤ R := by
    have := le_max_right z0.1 z0.2
    linarith [hd.2.2]
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, norm_mul]
    exact mul_le_mul (hMa x hx) (hMb (z, x) ⟨hz, hx⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hMa x hx))
  · rw [indicator_of_notMem hx, hw.support ha hb hz1 hz2 hx, norm_zero]

theorem withDensity_conv {f g : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (volume.withDensity f)] [IsFiniteMeasure (volume.withDensity g)] :
    (volume.withDensity f) ∗ (volume.withDensity g) =
      volume.withDensity (fun z => ∫⁻ x, f x * g (z - x)) := by
  have hfg : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => f p.2 * g (p.1 - p.2) :=
    (hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  rw [Measure.lintegral_conv hh, lintegral_withDensity_eq_lintegral_mul _ hfg.lintegral_prod_right' hh,
    lintegral_withDensity_eq_lintegral_mul _ hf]
  swap
  · exact (hh.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  have h1 : ∀ x, ∫⁻ y, h (x + y) ∂volume.withDensity g = ∫⁻ z, g (z - x) * h z := by
    intro x
    rw [lintegral_withDensity_eq_lintegral_mul _ hg (show Measurable fun y => h (x + y) from
      hh.comp (measurable_const_add x))]
    rw [← lintegral_sub_right_eq_self (fun y => (g * fun y => h (x + y)) y) x]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply, add_sub_cancel]
  simp only [Pi.mul_apply, h1]
  have h2 : ∀ x, f x * ∫⁻ z, g (z - x) * h z = ∫⁻ z, f x * g (z - x) * h z := by
    intro x
    rw [← lintegral_const_mul _ (show Measurable fun z => g (z - x) * h z from
      (hg.comp (measurable_sub_const x)).mul hh)]
    simp only [mul_assoc]
  simp only [h2]
  rw [lintegral_lintegral_swap]
  swap
  · exact (((hf.comp measurable_fst).mul (hg.comp (measurable_snd.sub measurable_fst))).mul
      (hh.comp measurable_snd)).aemeasurable
  refine lintegral_congr fun z => ?_
  rw [lintegral_mul_const _ (show Measurable fun x => f x * g (z - x) from
    hf.mul (hg.comp (measurable_const.sub measurable_id)))]

/-- The Chapman-Kolmogorov equation, at every point. -/
theorem Wedge.chapman (hw : Wedge γ P N q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ × ℝ) :
    q (a + b) z = ∫ x, q a x * q b (z - x) := by
  haveI := hw.prob
  haveI := hw.sigma
  set S := Ioo (0 : ℝ) a with hS
  set T := Ico a (a + b) with hT
  have hSm : MeasurableSet S := measurableSet_Ioo
  have hTm : MeasurableSet T := measurableSet_Ico
  have hSs : S ⊆ Ioi 0 := Ioo_subset_Ioi_self
  have hTs : T ⊆ Ioi 0 := fun t ht => ha.trans_le ht.1
  have hSe : S =ᵐ[volume] Ioo 0 (0 + a) := by rw [zero_add]
  have hTe : T =ᵐ[volume] Ioo a (a + b) := Ioo_ae_eq_Ico.symm
  have hd : Disjoint S T := disjoint_left.2 fun t h1 h2 => h1.2.not_ge h2.1
  have hu : S ∪ T = Ioo 0 (a + b) := Ioo_union_Ico_eq_Ioo ha (by linarith)
  have hX : Measurable fun D => totals γ (part S D) := (measurable_totals γ).comp (measurable_part hSm)
  have hY : Measurable fun D => totals γ (part T D) := (measurable_totals γ).comp (measurable_part hTm)
  have hjoint : P.map (fun D => (totals γ (part S D), totals γ (part T D))) =
      (P.map fun D => totals γ (part S D)).prod (P.map fun D => totals γ (part T D)) := by
    have h : P.map (fun D => (part S D, part T D)) =
        (P.map fun D => part S D).prod (P.map fun D => part T D) :=
      split measurable_beadMeasure hw.counts (hSm.prod (MeasurableSet.univ (α := Fld quantumStrip)))
      (hTm.prod MeasurableSet.univ) (hd.set_prod_left _ _)
    have h' := congrArg (fun Q => Q.map (Prod.map (totals γ) (totals γ))) h
    rw [← Measure.map_prod_map _ _ (measurable_totals γ) (measurable_totals γ),
      Measure.map_map ((measurable_totals γ).prodMap (measurable_totals γ))
        ((show Measurable fun D => (part S D, part T D) from
          (measurable_part hSm).prodMk (measurable_part hTm))),
      Measure.map_map (measurable_totals γ) (show Measurable fun D => part S D from measurable_part hSm),
      Measure.map_map (measurable_totals γ) (show Measurable fun D => part T D from measurable_part hTm)] at h'
    exact h'
  have hsum : (fun D => totals γ (part (Ioo 0 (a + b)) D)) =ᵐ[P]
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) ∘
        fun D => (totals γ (part S D), totals γ (part T D)) := by
    filter_upwards [hw.ae_mass_ne_top hSm hSs le_rfl ha hSe,
      hw.ae_mass_ne_top hTm hTs ha.le hb hTe] with D h1 h2
    rw [← hu, part_union hTm hd]
    exact totals_add γ h1 h2
  have hlaw := hw.law_totals (measurableSet_Ioo (a := (0 : ℝ)) (b := a + b)) Ioo_subset_Ioi_self
    le_rfl (add_pos ha hb) (by rw [zero_add])
  have hA := hw.law_totals hSm hSs le_rfl ha hSe
  have hB := hw.law_totals hTm hTs ha.le hb hTe
  haveI : IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (q a y)) := by
    rw [← hA]
    infer_instance
  haveI : IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (q b y)) := by
    rw [← hB]
    infer_instance
  rw [Measure.map_congr hsum, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
    (hX.prodMk hY).aemeasurable, hjoint, hA, hB] at hlaw
  change (volume.withDensity fun y => ENNReal.ofReal (q a y)) ∗
    (volume.withDensity fun y => ENNReal.ofReal (q b y)) = _ at hlaw
  rw [withDensity_conv (hw.measurable_ofReal ha) (hw.measurable_ofReal hb)] at hlaw
  have hC : (fun w : ℝ × ℝ => ∫⁻ x, ENNReal.ofReal (q a x) * ENNReal.ofReal (q b (w - x))) =
      fun w => ENNReal.ofReal (convDens q a b w) := by
    funext w
    rw [convDens, ofReal_integral_eq_lintegral_ofReal (hw.integrable_conv ha hb w)
      (ae_of_all _ fun x => mul_nonneg (hw.nonneg ha _) (hw.nonneg hb _))]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (hw.nonneg ha _)).symm
  rw [hC] at hlaw
  have hae : (fun w => ENNReal.ofReal (convDens q a b w)) =ᵐ[volume]
      fun w => ENNReal.ofReal (q (a + b) w) :=
    (withDensity_eq_iff_of_sigmaFinite
      (hw.continuous_conv ha hb).measurable.ennreal_ofReal.aemeasurable
      (hw.measurable_ofReal (add_pos ha hb)).aemeasurable).1 hlaw
  have hae' : convDens q a b =ᵐ[volume] q (a + b) := by
    filter_upwards [hae] with w hw'
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun x => mul_nonneg (hw.nonneg ha _) (hw.nonneg hb _))
      (hw.nonneg (add_pos ha hb) _)).1 hw'
  have := (hw.continuous_conv ha hb).ae_eq_iff_eq volume (hw.continuous (add_pos ha hb))
  exact (congrFun (this.1 hae') z).symm

end IGBlueprint.Lib.N76_4Poisson

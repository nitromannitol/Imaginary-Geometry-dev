import IGBlueprint.Lib.N76_4OverlapReal
import IGBlueprint.Lib.N76_4BridgeReverse

/-! Node 76.4: in every initial window of the wedge some bead has overlapping shore intervals.
The difference of the two side lengths has no zero away from the bead times (the totals before a
time have a density and are independent of the later beads), so without an overlap it would keep
one sign; the two signs are exchanged by turning the disks, and the sign near time zero is a germ
event, of probability zero or one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open IGBlueprint.Lib.N76_4Overlap

namespace IGBlueprint.Lib.N76_4Poisson

open IGBlueprint.Lib.N76_4Turn IGBlueprint.Lib.N76_4

variable {γ : ℝ} {P : Measure BeadSequence} {N : Measure (Fld quantumStrip)}
  {q : ℝ → ℝ × ℝ → ℝ}

/-- Left length minus right length of the beads before `u`. -/
def diff (γ : ℝ) (m : Measure (ℝ × Fld quantumStrip)) (u : ℝ) : ℝ :=
  (totals γ (m.restrict (Iio u ×ˢ univ))).1 - (totals γ (m.restrict (Iio u ×ˢ univ))).2

theorem measurable_diff (γ u : ℝ) : Measurable fun m => diff γ m u := by
  have h := (measurable_totals γ).comp
    (measurable_restrict ((measurableSet_Iio (a := u)).prod (MeasurableSet.univ
      (α := Fld quantumStrip))))
  exact h.fst.sub h.snd

theorem mass_beads (γ : ℝ) (s : Side) {K : Set ℝ} (hK : MeasurableSet K) (D : BeadSequence) :
    mass γ s (part K D) = ∑' n, K.indicator (fun _ => fieldLength γ s (D n).2.field) (D n).1 := by
  have hKu : MeasurableSet (K ×ˢ (univ : Set (Fld quantumStrip))) := hK.prod MeasurableSet.univ
  have hf : Measurable fun p : ℝ × Fld quantumStrip => fieldLength γ s p.2 :=
    (measurable_fieldLength γ s).comp measurable_snd
  unfold mass part
  rw [← lintegral_indicator hKu, beadMeasure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_dirac' _ (hf.indicator hKu)]
  by_cases h : (D n).1 ∈ K <;> simp [h]

/-- The facts about one sample which the argument uses. -/
structure Good (γ : ℝ) (D : BeadSequence) : Prop where
  inj : Function.Injective fun n => (D n).1
  time : ∀ n, 0 < (D n).1
  len : ∀ n s, 0 < fieldLength γ s (D n).2.field
  fin : ∀ (k : ℕ) s, mass γ s (part (Ioo 0 ((k : ℝ) + 1)) D) ≠ ⊤

def times (D : BeadSequence) (n : ℕ) : ℝ := (D n).1

def lengths (γ : ℝ) (s : Side) (D : BeadSequence) (n : ℕ) : ℝ :=
  (fieldLength γ s (D n).2.field).toReal

theorem part_Iio {D : BeadSequence} (h : Good γ D) (u : ℝ) :
    part (Iio u) D = part (Ioo 0 u) D := by
  unfold part beadMeasure
  rw [Measure.restrict_sum _ (measurableSet_Iio.prod MeasurableSet.univ),
    Measure.restrict_sum _ (measurableSet_Ioo.prod MeasurableSet.univ)]
  congr 1
  funext n
  classical
  rw [restrict_dirac' (measurableSet_Iio.prod MeasurableSet.univ),
    restrict_dirac' (measurableSet_Ioo.prod MeasurableSet.univ)]
  refine if_congr ?_ rfl rfl
  simp [h.time n]

theorem mass_Iio_ne_top {D : BeadSequence} (h : Good γ D) (s : Side) (u : ℝ) :
    mass γ s (part (Iio u) D) ≠ ⊤ := by
  obtain ⟨k, hk⟩ := exists_nat_ge u
  refine ne_top_of_le_ne_top (h.fin k s) ?_
  rw [part_Iio h, mass_beads γ s measurableSet_Ioo, mass_beads γ s measurableSet_Ioo]
  refine ENNReal.tsum_le_tsum fun n => indicator_le_indicator_of_subset ?_ (fun _ => zero_le) _
  exact Ioo_subset_Ioo_right (hk.trans (le_add_of_nonneg_right zero_le_one))

theorem len_ne_top {D : BeadSequence} (h : Good γ D) (s : Side) (n : ℕ) :
    fieldLength γ s (D n).2.field ≠ ⊤ := by
  refine ne_top_of_le_ne_top (mass_Iio_ne_top h s ((D n).1 + 1)) ?_
  rw [mass_beads γ s measurableSet_Iio]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
  rw [indicator_of_mem (show (D n).1 ∈ Iio ((D n).1 + 1) from lt_add_one (D n).1)]

theorem term_eq (γ : ℝ) (s : Side) (D : BeadSequence) (u : ℝ) (n : ℕ) :
    ((Iio u).indicator (fun _ => fieldLength γ s (D n).2.field) (D n).1).toReal =
      if times D n < u then lengths γ s D n else 0 := by
  unfold times lengths
  by_cases h : (D n).1 < u <;> simp [h]

theorem jumps {D : BeadSequence} (h : Good γ D) (s : Side) :
    Jumps (times D) (lengths γ s D) := by
  refine ⟨h.inj, fun n => ENNReal.toReal_pos (h.len n s).ne' (len_ne_top h s n), fun M => ?_⟩
  refine (ENNReal.summable_toReal (f := fun n => (Iio M).indicator
    (fun _ => fieldLength γ s (D n).2.field) (D n).1) ?_).congr (term_eq γ s D M)
  rw [← mass_beads γ s measurableSet_Iio]
  exact mass_Iio_ne_top h s M

theorem cum_eq {D : BeadSequence} (h : Good γ D) (s : Side) (u : ℝ) :
    cum (times D) (lengths γ s D) u = (mass γ s (part (Iio u) D)).toReal := by
  rw [mass_beads γ s measurableSet_Iio, ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun n => (term_eq γ s D u n).symm
  · intro n
    by_cases hn : (D n).1 ∈ Iio u
    · rw [indicator_of_mem hn]
      exact len_ne_top h s n
    · rw [indicator_of_notMem hn]
      exact ENNReal.zero_ne_top

theorem diff_eq {D : BeadSequence} (h : Good γ D) (u : ℝ) :
    diff γ (beadMeasure D) u =
      gap (times D) (lengths γ .left D) (lengths γ .right D) u := by
  unfold gap
  rw [cum_eq h, cum_eq h]
  rfl

theorem diff_later {D : BeadSequence} (h : Good γ D) {s u : ℝ} (hsu : s ≤ u) :
    diff γ (part (Ici s) D) u =
      gap (times D) (lengths γ .left D) (lengths γ .right D) u -
        gap (times D) (lengths γ .left D) (lengths γ .right D) s := by
  have hs : ∀ side : Side, (mass γ side (part (Iio u ∩ Ici s) D)).toReal =
      cum (times D) (lengths γ side D) u - cum (times D) (lengths γ side D) s := by
    intro side
    have e : part (Iio u) D = part (Iio s) D + part (Iio u ∩ Ici s) D := by
      rw [← part_union (measurableSet_Iio.inter measurableSet_Ici), Iio_inter_Ici,
        Iio_union_Ico_eq_Iio hsu]
      exact Set.disjoint_left.2 fun x (hx : x < s) hx' => absurd hx (not_lt.2 (show s ≤ x from hx'.2))
    have hfin := mass_Iio_ne_top h side u
    rw [e, mass_add] at hfin
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hfin
    rw [cum_eq h, cum_eq h, e, mass_add, ENNReal.toReal_add h1 h2]
    ring
  have hL := hs .left
  have hR := hs .right
  unfold diff
  rw [part_restrict _ _ _ measurableSet_Iio]
  unfold gap totals
  rw [hL, hR]
  ring

theorem good_ae (hw : Wedge γ P N q)
    (htimes : ∀ᵐ D ∂P, Function.Injective (fun n => (D n).1) ∧ ∀ n, 0 < (D n).1)
    (hpos : ∀ᵐ D ∂P, ∀ n s, 0 < fieldLength γ s (D n).2.field) : ∀ᵐ D ∂P, Good γ D := by
  have hfin : ∀ᵐ D ∂P, ∀ (k : ℕ) s, mass γ s (part (Ioo 0 ((k : ℝ) + 1)) D) ≠ ⊤ := by
    rw [ae_all_iff]
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact hw.ae_mass_ne_top measurableSet_Ioo (fun x hx => hx.1) le_rfl hk
      (by rw [zero_add])
  filter_upwards [htimes, hpos, hfin] with D h1 h2 h3
  exact ⟨h1.1, h1.2, h2, h3⟩

/-- No zero of the difference at a time of a window which is not a bead time. -/
theorem no_zero_window (hw : Wedge γ P N q) (hg : ∀ᵐ D ∂P, Good γ D) {s M : ℝ} (hs : 0 < s)
    (hsM : s < M) :
    ∀ᵐ D ∂P, ∀ u ∈ Ioo s M, (∀ n, (D n).1 ≠ u) → diff γ (beadMeasure D) u ≠ 0 := by
  haveI := hw.prob
  haveI := hw.sigma
  set B : Set (ℝ × Measure (ℝ × Fld quantumStrip)) := ⋂ k : ℕ, ⋃ r : ℚ, ⋃ (_ : (r : ℝ) ∈ Ioo s M),
    {p | |(-p.1) - diff γ p.2 r| < 1 / ((k : ℝ) + 1)} with hB
  have hBm : MeasurableSet B := by
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun r =>
      MeasurableSet.iUnion fun _ => ?_
    exact measurableSet_lt ((measurable_fst.neg.sub
      ((measurable_diff γ r).comp measurable_snd)).norm) measurable_const
  have hmemB : ∀ y m, (y, m) ∈ B ↔
      -y ∈ closure ((fun r : ℚ => diff γ m r) '' {r : ℚ | (r : ℝ) ∈ Ioo s M}) := by
    intro y m
    simp only [hB, mem_iInter, mem_iUnion, mem_setOf_eq, exists_prop]
    rw [Metric.mem_closure_iff]
    constructor
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨r, hr, hlt⟩ := h k
      exact ⟨_, mem_image_of_mem _ hr, by rw [Real.dist_eq]; exact hlt.trans hk⟩
    · intro h k
      obtain ⟨_, ⟨r, hr, rfl⟩, hlt⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨r, hr, by rwa [Real.dist_eq] at hlt⟩
  set μS := P.map (part (Ioo 0 s)) with hμS
  set μT := P.map (part (Ici s)) with hμT
  have hmS : Measurable (part (Ioo (0 : ℝ) s)) := measurable_part measurableSet_Ioo
  have hmT : Measurable (part (Ici s)) := measurable_part measurableSet_Ici
  haveI : IsProbabilityMeasure μS := (Measure.isProbabilityMeasure_map_iff hmS.aemeasurable).2 ‹_›
  haveI : IsProbabilityMeasure μT := (Measure.isProbabilityMeasure_map_iff hmT.aemeasurable).2 ‹_›
  have hsplit : P.map (fun D => (part (Ioo 0 s) D, part (Ici s) D)) = μS.prod μT :=
    split measurable_beadMeasure hw.counts (measurableSet_Ioo.prod MeasurableSet.univ)
      (measurableSet_Ici.prod MeasurableSet.univ)
      (Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx'.1 hx.1.2)
  set E : Set (Measure (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip)) :=
    (fun p => (diff γ p.1 s, p.2)) ⁻¹' B with hE
  have hEm : MeasurableSet E :=
    (((measurable_diff γ s).comp measurable_fst).prodMk measurable_snd) hBm
  have hnullT : ∀ᵐ m ∂μT, volume {y : ℝ | (y, m) ∈ B} = 0 := by
    rw [hμT, ae_map_iff hmT.aemeasurable (show MeasurableSet {m | volume {y | (y, m) ∈ B} = 0} from
      measurable_measure_prodMk_right hBm (measurableSet_singleton 0))]
    filter_upwards [hg] with D hD
    set d := gap (times D) (lengths γ .left D) (lengths γ .right D) with hd
    set Z := closure ((fun r : ℚ => diff γ (part (Ici s) D) r) '' {r : ℚ | (r : ℝ) ∈ Ioo s M})
      with hZ
    have hZnull : volume Z = 0 := by
      have hsub : Z ⊆ (fun x => x + d s) ⁻¹' closure (d '' Icc s M) := by
        refine closure_minimal ?_ (isClosed_closure.preimage (by fun_prop))
        rintro _ ⟨r, hr, rfl⟩
        refine subset_closure ⟨r, Ioo_subset_Icc_self hr, ?_⟩
        show d r = diff γ (part (Ici s) D) r + d s
        rw [diff_later hD hr.1.le]
        ring
      refine measure_mono_null hsub ?_
      rw [measure_preimage_add_right]
      exact null_closure (jumps hD .left) (jumps hD .right) hsM.le
    have e : {y : ℝ | (y, part (Ici s) D) ∈ B} = Neg.neg ⁻¹' Z := by
      ext y
      exact hmemB y _
    show volume {y : ℝ | (y, part (Ici s) D) ∈ B} = 0
    rw [e, Measure.measure_preimage_neg]
    exact hZnull
  have hE0 : (μS.prod μT) E = 0 := by
    rw [Measure.prod_apply_symm hEm]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hnullT] with m hm
    have hA : MeasurableSet {y : ℝ | (y, m) ∈ B} := measurable_prodMk_right hBm
    have hsub : MeasurableSet ((fun x : ℝ × ℝ => x.1 - x.2) ⁻¹' {y : ℝ | (y, m) ∈ B}) :=
      (measurable_fst.sub measurable_snd) hA
    have e : part (Ioo 0 s) ⁻¹' ((fun m1 => (m1, m)) ⁻¹' E) =
        (fun D => totals γ (part (Ioo 0 s) D)) ⁻¹'
          ((fun x : ℝ × ℝ => x.1 - x.2) ⁻¹' {y : ℝ | (y, m) ∈ B}) := by
      ext D
      have h : (part (Ioo 0 s) D).restrict (Iio s ×ˢ univ) = part (Ioo 0 s) D := by
        rw [part_restrict _ _ _ measurableSet_Iio,
          inter_eq_right.2 (Ioo_subset_Iio_self : Ioo (0 : ℝ) s ⊆ Iio s)]
      show (diff γ (part (Ioo 0 s) D) s, m) ∈ B ↔ _
      unfold diff
      rw [h]
      rfl
    show μS ((fun m1 => (m1, m)) ⁻¹' E) = 0
    rw [hμS, Measure.map_apply hmS (show MeasurableSet ((fun m1 => (m1, m)) ⁻¹' E) from
      measurable_prodMk_right hEm), e,
      ← Measure.map_apply (show Measurable fun D => totals γ (part (Ioo 0 s) D) from
        (measurable_totals γ).comp hmS) hsub,
      hw.law_totals measurableSet_Ioo (J := Ioo 0 s) (fun x hx => hx.1) le_rfl hs
        (by rw [zero_add])]
    refine withDensity_absolutelyContinuous _ _ ?_
    exact (quasiMeasurePreserving_sub (volume : Measure ℝ) (volume : Measure ℝ)).preimage_null hm
  have hfinal : P ((fun D => (part (Ioo 0 s) D, part (Ici s) D)) ⁻¹' E) = 0 := by
    rw [← Measure.map_apply (hmS.prodMk hmT) hEm, hsplit]
    exact hE0
  filter_upwards [hg, measure_eq_zero_iff_ae_notMem.1 hfinal] with D hD hout u hu hj h0
  refine hout ?_
  set d := gap (times D) (lengths γ .left D) (lengths γ .right D) with hd
  have hfirst : diff γ (part (Ioo 0 s) D) s = d s := by
    have h : (part (Ioo 0 s) D).restrict (Iio s ×ˢ univ) =
        (beadMeasure D).restrict (Iio s ×ˢ univ) := by
      rw [part_restrict _ _ _ measurableSet_Iio,
        inter_eq_right.2 (Ioo_subset_Iio_self : Ioo (0 : ℝ) s ⊆ Iio s), ← part_Iio hD]
      rfl
    rw [hd, ← diff_eq hD]
    unfold diff
    rw [h]
  show (diff γ (part (Ioo 0 s) D) s, part (Ici s) D) ∈ B
  rw [hfirst, hmemB]
  have hcont : ContinuousAt d u := by
    refine continuousAt_iff_continuous_left'_right'.2
      ⟨tendsto_gap_left (jumps hD .left) (jumps hD .right) u, ?_⟩
    have h := tendsto_gap_right (jumps hD .left) (jumps hD .right) u
    rwa [jump_of_ne (t := times D) hj, jump_of_ne (t := times D) hj, sub_self, add_zero] at h
  have hdu : d u = 0 := by rw [hd, ← diff_eq hD]; exact h0
  have hucl : u ∈ closure (Ioo s M ∩ range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo hu
  have hmem := mem_closure_image (f := fun x => d x - d s)
    (hcont.sub continuousAt_const) hucl
  simp only [hdu, zero_sub] at hmem
  refine closure_mono ?_ hmem
  rintro _ ⟨_, ⟨hx, r, rfl⟩, rfl⟩
  exact ⟨r, hx, diff_later hD hx.1.le⟩

theorem no_zero (hw : Wedge γ P N q) (hg : ∀ᵐ D ∂P, Good γ D) :
    ∀ᵐ D ∂P, ∀ u, 0 < u → (∀ n, (D n).1 ≠ u) → diff γ (beadMeasure D) u ≠ 0 := by
  have h : ∀ᵐ D ∂P, ∀ s M : ℚ, 0 < s → s < M → ∀ u ∈ Ioo (s : ℝ) M,
      (∀ n, (D n).1 ≠ u) → diff γ (beadMeasure D) u ≠ 0 := by
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    intro M
    by_cases hs : 0 < s ∧ s < M
    · filter_upwards [no_zero_window hw hg (s := (s : ℝ)) (M := (M : ℝ))
        (by exact_mod_cast hs.1) (by exact_mod_cast hs.2)] with D hD _ _
      exact hD
    · exact ae_of_all _ fun D h1 h2 => (hs ⟨h1, h2⟩).elim
  filter_upwards [h] with D hD u hu
  obtain ⟨s, hs0, hsu⟩ := exists_rat_btwn hu
  obtain ⟨M, huM⟩ := exists_rat_gt u
  have hs0' : (0 : ℚ) < s := by exact_mod_cast hs0
  have hsM : s < M := by exact_mod_cast hsu.trans huM
  exact hD s M hs0' hsM u ⟨hsu, huM⟩

/-- The difference has the sign picked by `p` on an initial window. -/
def Germ (γ : ℝ) (p : ℝ → Prop) (k0 : ℕ) : Set (Measure (ℝ × Fld quantumStrip)) :=
  {m | ∃ k : ℕ, k0 ≤ k ∧ ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 (1 / ((k : ℝ) + 1)) → p (diff γ m r)}

theorem measurableSet_germ (γ : ℝ) {p : ℝ → Prop} (hp : MeasurableSet {x | p x}) (k0 : ℕ) :
    MeasurableSet (Germ γ p k0) := by
  have e : Germ γ p k0 = ⋃ k : ℕ, ⋃ (_ : k0 ≤ k), ⋂ r : ℚ,
      ⋂ (_ : (r : ℝ) ∈ Ioo 0 (1 / ((k : ℝ) + 1))), (fun m => diff γ m r) ⁻¹' {x | p x} := by
    ext m
    simp [Germ]
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun r =>
    MeasurableSet.iInter fun _ => measurable_diff γ r hp

/-- The germ only looks at the beads before any positive time. -/
theorem germ_window (γ : ℝ) (p : ℝ → Prop) {D : BeadSequence} (hD : Good γ D) (n : ℕ) :
    beadMeasure D ∈ Germ γ p 0 ↔ part (Ioo 0 (1 / ((n : ℝ) + 1))) D ∈ Germ γ p n := by
  have key : ∀ k, n ≤ k → ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 (1 / ((k : ℝ) + 1)) →
      diff γ (part (Ioo 0 (1 / ((n : ℝ) + 1))) D) r = diff γ (beadMeasure D) r := by
    intro k hk r hr
    have hle : (r : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
      hr.2.le.trans (Nat.one_div_le_one_div hk)
    have h : (part (Ioo 0 (1 / ((n : ℝ) + 1))) D).restrict (Iio (r : ℝ) ×ˢ univ) =
        (beadMeasure D).restrict (Iio (r : ℝ) ×ˢ univ) := by
      rw [part_restrict _ _ _ measurableSet_Iio]
      have e : Iio (r : ℝ) ∩ Ioo 0 (1 / ((n : ℝ) + 1)) = Ioo 0 (r : ℝ) := by
        ext x
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le hle⟩⟩
      rw [e, ← part_Iio hD]
      rfl
    unfold diff
    rw [h]
  constructor
  · rintro ⟨k, -, h⟩
    refine ⟨max n k, le_max_left _ _, fun r hr => ?_⟩
    rw [key _ (le_max_left _ _) r hr]
    exact h r ⟨hr.1, hr.2.trans_le (Nat.one_div_le_one_div (le_max_right _ _))⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨k, Nat.zero_le _, fun r hr => ?_⟩
    rw [← key k hk r hr]
    exact h r hr

theorem germ_zero_one (hw : Wedge γ P N q) (hg : ∀ᵐ D ∂P, Good γ D) {p : ℝ → Prop}
    (hp : MeasurableSet {x | p x}) :
    P (beadMeasure ⁻¹' Germ γ p 0) = 0 ∨ P (beadMeasure ⁻¹' Germ γ p 0) = 1 := by
  haveI := hw.prob
  haveI := hw.sigma
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hr
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have hmS : ∀ n, Measurable (part (Ioo 0 (r n))) := fun n => measurable_part measurableSet_Ioo
  have hmT : ∀ n, Measurable (part (Ici (r n))) := fun n => measurable_part measurableSet_Ici
  set X : Set BeadSequence := part (Ioo 0 (r 0)) ⁻¹' Germ γ p 0 with hX
  have hXm : MeasurableSet X := hmS 0 (measurableSet_germ γ hp 0)
  have hXae : ∀ n, X =ᵐ[P] part (Ioo 0 (r n)) ⁻¹' Germ γ p n := by
    intro n
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hg] with D hD
    exact (germ_window γ p hD 0).symm.trans (germ_window γ p hD n)
  have hXbead : X =ᵐ[P] beadMeasure ⁻¹' Germ γ p 0 := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hg] with D hD
    exact (germ_window γ p hD 0).symm
  set m : ℕ → MeasurableSpace BeadSequence :=
    fun n => MeasurableSpace.comap (part (Ici (r n))) inferInstance with hm
  have hmle : ∀ n, m n ≤ (inferInstance : MeasurableSpace BeadSequence) := fun n =>
    (hmT n).comap_le
  have hmono : Monotone m := by
    intro a b hab
    have hle : r b ≤ r a := Nat.one_div_le_one_div hab
    have e : part (Ici (r a)) =
        (fun μ : Measure (ℝ × Fld quantumStrip) => μ.restrict (Ici (r a) ×ˢ univ)) ∘
          part (Ici (r b)) := by
      funext D
      rw [Function.comp_apply, part_restrict _ _ _ measurableSet_Ici,
        inter_eq_left.2 (Ici_subset_Ici.2 hle)]
    simp only [hm]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_restrict (measurableSet_Ici.prod MeasurableSet.univ)).comap_le
  have hind : ∀ n, Indep (m n) (MeasurableSpace.generateFrom {X}) P := by
    intro n
    have hf : IndepFun (part (Ioo 0 (r n))) (part (Ici (r n))) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (hmS n).aemeasurable (hmT n).aemeasurable]
      exact split measurable_beadMeasure hw.counts (measurableSet_Ioo.prod MeasurableSet.univ)
        (measurableSet_Ici.prod MeasurableSet.univ)
        (Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx'.1 hx.1.2)
    refine IndepSets.indep (p1 := {t | MeasurableSet[m n] t}) (p2 := {X}) (hmle n)
      (MeasurableSpace.generateFrom_le fun t ht => ht ▸ hXm)
      (@MeasurableSpace.isPiSystem_measurableSet _ (m n)) (IsPiSystem.singleton X)
      (@MeasurableSpace.generateFrom_measurableSet _ (m n)).symm rfl ?_
    refine (IndepSets_iff _ _ _).2 fun t1 t2 ht1 ht2 => ?_
    rw [mem_singleton_iff] at ht2
    subst ht2
    obtain ⟨V, hV, rfl⟩ := ht1
    have h := hf.measure_inter_preimage_eq_mul _ _ (measurableSet_germ γ hp n) hV
    rw [inter_comm, measure_congr ((hXae n).inter (ae_eq_refl _)), h, measure_congr (hXae n),
      mul_comm]
  have hsup := indep_iSup_of_monotone hind hmle
    (MeasurableSpace.generateFrom_le fun t ht => ht ▸ hXm) hmono
  have hXsup : MeasurableSet[⨆ n, m n] X := by
    have h : @Measurable _ _ (⨆ n, m n) _ (part (Ioo (0 : ℝ) (r 0))) := by
      refine @Measure.measurable_of_measurable_coe _ _ _ (⨆ n, m n) _ fun A hA => ?_
      have hA' : MeasurableSet (A ∩ Iio (r 0) ×ˢ univ) :=
        hA.inter (measurableSet_Iio.prod MeasurableSet.univ)
      have e : (fun D => part (Ioo 0 (r 0)) D A) =
          fun D => ⨆ n, part (Ici (r n)) D (A ∩ Iio (r 0) ×ˢ univ) := by
        funext D
        have hU : A ∩ Ioo 0 (r 0) ×ˢ univ =
            ⋃ n, (A ∩ Iio (r 0) ×ˢ univ) ∩ Ici (r n) ×ˢ univ := by
          ext x
          simp only [mem_inter_iff, mem_prod, mem_Ioo, mem_univ, and_true, mem_iUnion, mem_Iio,
            mem_Ici]
          constructor
          · rintro ⟨h1, h2, h3⟩
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt h2
            exact ⟨n, ⟨h1, h3⟩, hn.le⟩
          · rintro ⟨n, ⟨h1, h3⟩, hn⟩
            exact ⟨h1, (hr0 n).trans_le hn, h3⟩
        have hmon : Monotone fun n => (A ∩ Iio (r 0) ×ˢ univ) ∩ Ici (r n) ×ˢ univ :=
          fun a b hab => inter_subset_inter_right _
            (prod_mono (Ici_subset_Ici.2 (Nat.one_div_le_one_div hab)) Subset.rfl)
        unfold part
        rw [Measure.restrict_apply hA, hU, hmon.measure_iUnion]
        exact iSup_congr fun n => (Measure.restrict_apply hA').symm
      rw [e]
      letI : MeasurableSpace BeadSequence := ⨆ n, m n
      refine Measurable.iSup fun n => ?_
      exact ((Measure.measurable_coe hA').comp (comap_measurable (part (Ici (r n))))).mono
        (le_iSup m n) le_rfl
    exact h (measurableSet_germ γ hp 0)
  have hself := (Indep_iff _ _ _).1 hsup X X hXsup
    (MeasurableSpace.measurableSet_generateFrom (mem_singleton X))
  rw [inter_self, measure_congr hXbead] at hself
  by_cases h0 : P (beadMeasure ⁻¹' Germ γ p 0) = 0
  · exact Or.inl h0
  refine Or.inr ((ENNReal.mul_right_inj h0 (measure_ne_top _ _)).1 ?_)
  rw [mul_one]
  exact hself.symm

theorem diff_map_turn (γ : ℝ) (m : Measure (ℝ × Fld quantumStrip)) (u : ℝ) :
    diff γ (m.map (Prod.map id turn)) u = -diff γ m u := by
  have hφ : Measurable (Prod.map (id : ℝ → ℝ) turn) := measurable_id.prodMap measurable_turn
  have hmass : ∀ (s : Side) (μ : Measure (ℝ × Fld quantumStrip)),
      mass γ s (μ.map (Prod.map id turn)) = mass γ s.opp μ := by
    intro s μ
    unfold mass
    rw [lintegral_map (f := fun p : ℝ × Fld quantumStrip => fieldLength γ s p.2)
      ((measurable_fieldLength γ s).comp measurable_snd) hφ]
    exact lintegral_congr fun p => fieldLength_turn γ s p.2
  have hres : (m.map (Prod.map id turn)).restrict (Iio u ×ˢ univ) =
      (m.restrict (Iio u ×ˢ univ)).map (Prod.map id turn) := by
    rw [Measure.restrict_map hφ (measurableSet_Iio.prod MeasurableSet.univ)]
    rfl
  unfold diff totals
  rw [hres, hmass, hmass]
  simp only [Side.opp]
  ring

/-- Turning all the disks exchanges the two signs. -/
theorem germ_swap (hw : Wedge γ P N q) (hturn : N.map turn = N) :
    P (beadMeasure ⁻¹' Germ γ (fun x => x < 0) 0) =
      P (beadMeasure ⁻¹' Germ γ (fun x => 0 < x) 0) := by
  haveI := hw.prob
  haveI := hw.sigma
  have hφ : Measurable (Prod.map (id : ℝ → ℝ) turn) := measurable_id.prodMap measurable_turn
  have hI : ((volume.restrict (Ioi (0 : ℝ))).prod N).map (Prod.map id turn) =
      (volume.restrict (Ioi (0 : ℝ))).prod N := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_turn, Measure.map_id, hturn]
  have hcounts := hw.counts.map hφ
  rw [hI] at hcounts
  have hm' : Measurable fun D => (beadMeasure D).map (Prod.map (id : ℝ → ℝ) turn) :=
    (Measure.measurable_map _ hφ).comp measurable_beadMeasure
  have hlaw := law_unique (P := P) (P' := P) hm' measurable_beadMeasure hcounts hw.counts
  have hGm : MeasurableSet (Germ γ (fun x => 0 < x) 0) :=
    measurableSet_germ γ measurableSet_Ioi 0
  have e : (fun D => (beadMeasure D).map (Prod.map (id : ℝ → ℝ) turn)) ⁻¹'
      Germ γ (fun x => 0 < x) 0 = beadMeasure ⁻¹' Germ γ (fun x => x < 0) 0 := by
    ext D
    simp only [mem_preimage, Germ, mem_setOf_eq, diff_map_turn, neg_pos]
  rw [← e, ← Measure.map_apply hm' hGm, hlaw, Measure.map_apply measurable_beadMeasure hGm]

/-- Some bead of every initial window of the wedge has overlapping shore intervals. -/
theorem Wedge.overlap (hw : Wedge γ P N q) (hturn : N.map turn = N)
    (htimes : ∀ᵐ D ∂P, Function.Injective (fun n => (D n).1) ∧ ∀ n, 0 < (D n).1)
    (hpos : ∀ᵐ D ∂P, ∀ n s, 0 < fieldLength γ s (D n).2.field) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ D ∂P, ∃ n, (D n).1 ∈ Ioo 0 T ∧
      max (totals γ (part (Ioo 0 (D n).1) D)).1 (totals γ (part (Ioo 0 (D n).1) D)).2 <
        min ((totals γ (part (Ioo 0 (D n).1) D)).1 + (fieldLength γ .left (D n).2.field).toReal)
          ((totals γ (part (Ioo 0 (D n).1) D)).2 + (fieldLength γ .right (D n).2.field).toReal) := by
  haveI := hw.prob
  have hg := good_ae hw htimes hpos
  set Gp := beadMeasure ⁻¹' Germ γ (fun x => 0 < x) 0 with hGp
  set Gm := beadMeasure ⁻¹' Germ γ (fun x => x < 0) 0 with hGm
  have hdisj : Disjoint Gp Gm := by
    refine Set.disjoint_left.2 ?_
    rintro D ⟨k, -, h⟩ ⟨l, -, h'⟩
    have h0 : (0 : ℝ) < min (1 / ((k : ℝ) + 1)) (1 / ((l : ℝ) + 1)) :=
      lt_min (by positivity) (by positivity)
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn h0
    exact lt_asymm (h r ⟨hr0, hr.trans_le (min_le_left _ _)⟩)
      (h' r ⟨hr0, hr.trans_le (min_le_right _ _)⟩)
  have hGmm : MeasurableSet Gm := measurable_beadMeasure (measurableSet_germ γ measurableSet_Iio 0)
  have heq : P Gm = P Gp := germ_swap hw hturn
  have hp0 : P Gp = 0 := by
    rcases germ_zero_one hw hg (p := fun x => 0 < x) measurableSet_Ioi with h | h
    · exact h
    have h2 : P (Gp ∪ Gm) ≤ 1 := prob_le_one
    rw [measure_union hdisj hGmm, heq, h] at h2
    exact absurd h2 (not_le.2 (ENNReal.lt_add_right ENNReal.one_ne_top one_ne_zero))
  have hm0 : P Gm = 0 := heq.trans hp0
  filter_upwards [hg, no_zero hw hg, measure_eq_zero_iff_ae_notMem.1 hp0,
    measure_eq_zero_iff_ae_notMem.1 hm0] with D hD hz hnp hnm
  by_contra hno
  have hsum : ∀ (s : Side) (u : ℝ), cum (times D) (lengths γ s D) u =
      (mass γ s (part (Ioo 0 u) D)).toReal := fun s u => by
    rw [cum_eq hD, part_Iio hD]
  have hsign := constant_sign (jumps hD .left) (jumps hD .right) (T := T) (fun n hn h => by
      refine hno ⟨n, ⟨hD.time n, hn⟩, ?_⟩
      unfold Overlap at h
      rw [hsum, hsum] at h
      exact h) (fun u hu hj => by
      rw [← diff_eq hD]
      exact hz u hu.1 hj)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hT
  have hin : ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 (1 / ((k : ℝ) + 1)) → (r : ℝ) ∈ Ioo 0 T :=
    fun r hr => ⟨hr.1, hr.2.trans hk⟩
  rcases hsign with h | h
  · exact hnp ⟨k, Nat.zero_le _, fun r hr => by rw [diff_eq hD]; exact h r (hin r hr)⟩
  · exact hnm ⟨k, Nat.zero_le _, fun r hr => by rw [diff_eq hD]; exact h r (hin r hr)⟩

end IGBlueprint.Lib.N76_4Poisson

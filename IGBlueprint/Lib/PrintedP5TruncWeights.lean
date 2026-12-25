import IGBlueprint.Lib.PrintedP5TruncDefs
import IGBlueprint.Lib.N46_2FinMeaF

/-!
# IG IV, Theorem 1.7, last part: boxes and weights for a line

`exists_offBoxes`: boxes which fill the part over the window. `exists_offWeights`: weights for which
the sum of the truncated variations converges at every time. For such weights the sum is `0` at the
start, grows, and is continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint
open IGBlueprint.Lib.N27_3Fin (arcRaw)
open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N1_1
open IGBlueprint.Lib.N46_2Fin (rayOf pathOf measurable_pathOf pathOf_ray measurable_lifted)

/-- One choice of boxes serves all starts in a compact set, so two lines can have the same boxes. -/
theorem exists_offBoxes (U : Window) {S : Set ℂ} (hS : IsCompact S)
    (h : S ⊆ Complex.exp ⁻¹' points U) : ∃ K : ℕ → Set ℂ, ∀ u ∈ S, OffBoxes U u K := by
  have hO : IsOpen (Complex.exp ⁻¹' points U) := U.isOpen.preimage Complex.continuous_exp
  have hl : LocallyCompactSpace (Complex.exp ⁻¹' points U) := hO.locallyCompactSpace
  let E : CompactExhaustion (Complex.exp ⁻¹' points U) := CompactExhaustion.choice _
  let B : ℕ → Set ℂ := fun n => Subtype.val '' E n
  have hc : ∀ n, IsCompact (B n) := fun n => (E.isCompact n).image continuous_subtype_val
  have hs : ∀ n, B n ⊆ interior (B (n + 1)) := fun n =>
    (image_mono (E.subset_interior_succ n)).trans
      (hO.isOpenMap_subtype_val.image_interior_subset _)
  have hm : ∀ {i j : ℕ}, i ≤ j → B i ⊆ B j := fun hij => image_mono (E.subset hij)
  have hf : Complex.exp ⁻¹' points U ⊆ ⋃ n, B n := fun z hz => by
    obtain ⟨n, hn⟩ := E.exists_mem ⟨z, hz⟩
    exact mem_iUnion.2 ⟨n, ⟨z, hz⟩, hn, rfl⟩
  obtain ⟨m, hSm⟩ := hS.elim_directed_cover (fun n => interior (B n)) (fun _ => isOpen_interior)
    (fun z hz => by
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hf (h hz))
      exact mem_iUnion.2 ⟨n + 1, hs n hn⟩)
    (Monotone.directed_le fun _ _ hij => interior_mono (hm hij))
  refine ⟨fun n => B (m + n), fun u hu => ⟨fun n => hc _, fun n => ?_, fun n => hs _, ?_, hSm hu⟩⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hf hz)
    exact mem_iUnion.2 ⟨n, hm (Nat.le_add_left n m) hn⟩

/-- The variation of a curve run at a constant smaller speed. -/
theorem tv_scale (p : RawCurve) (s : unitInterval) {δ : ℝ} (hδ : 0 < δ) :
    Curve.truncatedVariation (scaleRaw p s) 1 δ = Curve.truncatedVariation p s δ := by
  have e : scaleI s 1 = s := Subtype.ext (mul_one _)
  rcases s.2.1.eq_or_lt with h | h
  · refine le_antisymm ?_ ?_
    · have h1 := Lib.N46_2Fin.tv_comp_le (p := scaleRaw p s) (q := p) (m := scaleI s)
        (fun i j hij => mul_le_mul_of_nonneg_left (show (i : ℝ) ≤ j from hij) s.2.1)
        (Subtype.ext (mul_zero _)) (fun _ => rfl) hδ
      rwa [e] at h1
    · rw [show s = 0 from Subtype.ext h.symm, tv_zero p hδ.le]
      exact tv_nonneg _ _ hδ
  · rw [tv_eq, tvSet_scale p h, e, ← tv_eq]

/-- The variation of a curve is that of any path which runs through it. -/
theorem tv_ofRaw (p : RawCurve) (k : ℕ) :
    Curve.truncatedVariation (Curve.ofRaw p).rep 1 ((1 / 2 : ℝ) ^ (k + 1)) =
      Curve.truncatedVariation p 1 ((1 / 2 : ℝ) ^ (k + 1)) := by
  have hm : matchCost p (Curve.ofRaw p).rep = 0 :=
    Lib.CurveBorel.matchCost_eq_zero_of_eqvGen
      (Quot.eqvGen_exact (Lib.N17_2Chart.ofRaw_rep (Curve.ofRaw p)).symm)
  obtain ⟨s, -, h1, h2⟩ := Lib.CurveRepMeasurable.exists_match_point hm 1
  rw [h2 rfl] at h1
  exact (h1 k).symm

theorem mesh_pos (k : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity

section Line

variable {a : OffRay} {e : ℕ → ℝ}

/-- The truncated variation up to a time is that of a longer path up to that time. -/
theorem lineVar_frame (ha : Continuous a.u) (k : ℕ) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    lineVar a k t = Curve.truncatedVariation (arcRaw a.u 0 T hT.le ha.continuousOn) (frac T t)
      ((1 / 2 : ℝ) ^ (k + 1)) := by
  have h1 : arcRaw a.u 0 t ht.1 ha.continuousOn =
      scaleRaw (arcRaw a.u 0 T hT.le ha.continuousOn) (frac T t) := by
    refine ContinuousMap.ext fun x => ?_
    show pt (a.u (0 + (t - 0) * x)) =
      pt (a.u (0 + (T - 0) * (((frac T t : unitInterval) : ℝ) * x)))
    rw [frac_coe hT ht, zero_add, zero_add, sub_zero, sub_zero, ← mul_assoc,
      mul_div_cancel₀ _ hT.ne']
  unfold lineVar
  rw [Lib.N46_2Fin.lifted_eq, Lib.N28_2Fin.arc_eq ht.1 ha.continuousOn, tv_ofRaw, h1,
    tv_scale _ _ (mesh_pos k)]

theorem lineVar_nonneg (a : OffRay) (k : ℕ) (t : ℝ) : 0 ≤ lineVar a k t := by
  exact tv_nonneg _ _ (mesh_pos k)

theorem lineVar_zero (ha : Continuous a.u) (k : ℕ) : lineVar a k 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h : frac 1 0 = 0 := Subtype.ext ((frac_coe one_pos h0).trans (zero_div _))
  rw [lineVar_frame ha k one_pos h0, h, tv_zero _ (mesh_pos k).le]

theorem lineVar_mono (ha : Continuous a.u) (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    lineVar a k s ≤ lineVar a k t := by
  have hT : 0 < max t 1 := lt_max_of_lt_right one_pos
  have ht : t ≤ max t 1 := le_max_left _ _
  rw [lineVar_frame ha k hT ⟨hs, hst.trans ht⟩, lineVar_frame ha k hT ⟨hs.trans hst, ht⟩]
  exact tv_mono _ (monotone_projIcc _ (div_le_div_of_nonneg_right hst hT.le)) (mesh_pos k)

theorem lineVar_cont (ha : Continuous a.u) (k : ℕ) (T : ℝ) :
    ContinuousOn (lineVar a k) (Icc 0 T) := by
  have hT : 0 < max T 1 := lt_max_of_lt_right one_pos
  have h : Continuous fun t => Curve.truncatedVariation
      (arcRaw a.u 0 (max T 1) hT.le ha.continuousOn) (frac (max T 1) t) ((1 / 2 : ℝ) ^ (k + 1)) :=
    (continuous_tv _ (mesh_pos k)).comp (continuous_projIcc.comp (continuous_id.div_const _))
  exact (h.continuousOn.congr fun t ht => lineVar_frame ha k hT ht).mono
    (Icc_subset_Icc_right (le_max_left _ _))

theorem linePhi_zero (ha : Continuous a.u) (e : ℕ → ℝ) : linePhi e a 0 = 0 := by
  rw [linePhi_eq]
  simp only [lineVar_zero ha, mul_zero, tsum_zero]

theorem linePhi_mono (ha : Continuous a.u) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) {s t : ℝ} (h0 : 0 ≤ s)
    (hst : s ≤ t) : linePhi e a s ≤ linePhi e a t := by
  rw [linePhi_eq, linePhi_eq]
  exact Summable.tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (lineVar_mono ha k h0 hst) (he k).le)
    (hs s h0) (hs t (h0.trans hst))

theorem linePhi_cont (ha : Continuous a.u) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) (T : ℝ) :
    ContinuousOn (linePhi e a) (Icc 0 T) := by
  rcases le_or_gt 0 T with hT | hT
  · refine continuousOn_tsum (f := fun k t => e k * lineVar a k t)
      (fun k => continuousOn_const.mul (lineVar_cont ha k T)) (hs T hT) fun k t ht => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (he k).le (lineVar_nonneg a k t))]
    exact mul_le_mul_of_nonneg_left (lineVar_mono ha k ht.1 ht.2) (he k).le
  · rw [Icc_eq_empty (not_le.2 hT)]
    exact continuousOn_empty _

end Line

section Weights

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
  {u : ℂ} {a : Ω → OffRay}

theorem aemeasurable_lineVar (ha : AEMeasurable a P) (hm : ∀ᵐ x ∂P, (a x).maximal U u) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : AEMeasurable (fun x => lineVar (a x) k t) P := by
  have h1 : Measurable fun c : Curve => Curve.truncatedVariation c.rep 1 ((1 / 2 : ℝ) ^ (k + 1)) :=
    (Lib.CurveRepMeasurable.measurable_tv 1 k).comp Lib.CurveRepMeasurable.measurable_rep
  have h2 : Measurable fun b : OffRay => lineVar (rayOf (pathOf b)) k t :=
    h1.comp (measurable_lifted.comp (measurable_pathOf.prodMk measurable_const))
  refine (h2.comp_aemeasurable ha).congr (hm.mono fun x hx => ?_)
  show lineVar (rayOf (pathOf (a x))) k t = lineVar (a x) k t
  rw [pathOf_ray hx.1]

/-- A random number is rarely large. -/
theorem exists_level {X : Ω → ℝ} (hX : AEMeasurable X P) (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ P {x | M ≤ X x} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ => {x | (n : ℝ) ≤ X x})
    (fun n => nullMeasurableSet_le aemeasurable_const hX)
    (fun i j hij x hx => (Nat.cast_le.2 hij).trans (show (j : ℝ) ≤ X x from hx))
    ⟨0, measure_ne_top _ _⟩
  have e : (⋂ n : ℕ, {x | (n : ℝ) ≤ X x}) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (X x)
    exact absurd (show (n : ℝ) ≤ X x from mem_iInter.1 hx n) (not_le.2 hn)
  rw [e, measure_empty] at h
  have hε : 0 < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨n, h1, h2⟩ := ((h.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  exact ⟨n, Nat.one_le_cast.2 h2, h1.le⟩

/-- Every random line has weights. -/
theorem exists_offWeights (ha : AEMeasurable a P) (hm : ∀ᵐ x ∂P, (a x).maximal U u) :
    ∃ e : ℕ → ℝ, OffWeights P a e := by
  choose M hM1 hM using fun k : ℕ =>
    exists_level (aemeasurable_lineVar ha hm k (Nat.cast_nonneg k)) k
  have hM0 : ∀ k, 0 < M k := fun k => one_pos.trans_le (hM1 k)
  have hsum : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k := summable_geometric_two
  have hfin : ∑' k, P {x | M k ≤ lineVar (a x) k k} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hM)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun k => (1 / 2 : ℝ) ^ k / M k, fun k => div_pos (by positivity) (hM0 k), ?_⟩
  filter_upwards [hm, ae_eventually_notMem hfin] with x h1 h2 t ht
  show Summable fun k : ℕ => (1 / 2 : ℝ) ^ k / M k * lineVar (a x) k t
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [h2, eventually_ge_atTop ⌈t⌉₊] with k h3 h4
  have h5 : lineVar (a x) k t ≤ M k :=
    (lineVar_mono h1.1 k ht (Nat.ceil_le.1 h4)).trans (not_le.1 h3).le
  have h6 : 0 < (1 / 2 : ℝ) ^ k / M k := div_pos (by positivity) (hM0 k)
  rw [Real.norm_of_nonneg (mul_nonneg h6.le (lineVar_nonneg _ _ _))]
  exact (mul_le_mul_of_nonneg_left h5 h6.le).trans_eq (div_mul_cancel₀ _ (hM0 k).ne')

end Weights

end IGBlueprint.PrintedP5

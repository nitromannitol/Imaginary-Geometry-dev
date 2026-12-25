import MoT.S04J0A

/-!
# Sums of a size over a labelled Poisson collection

The intensity is `ds ⊗ ν` on `(0,∞) × Y`, and `D` is a size of the marks. If `∫ min(D,1) dν < ∞`, the sum of `D` over the points with label at most `T` is
finite, for all `T` at once; if `ν(D > 1) > 0`, the whole sum is infinite; if `ν` is infinite, the labels are dense. The text: "bounded label intervals have finite total masses, as
follows by integrating `1 ∧ D`".
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S04J0

variable {Y : Type} [MeasurableSpace Y] [Inhabited (ℝ × Y)]

/-- The intensity `ds ⊗ ν`, `s > 0`. -/
abbrev labelled (ν : Measure Y) : Measure (ℝ × Y) := (volume.restrict (Ioi (0 : ℝ))).prod ν

/-- Labels are positive, and the marks have almost every property of `ν`. -/
theorem ae_mark (ν : Measure Y) [SigmaFinite ν] {p : Y → Prop} (h : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ r ∂poissonSeq (labelled ν), ∀ n s y, r n = some (s, y) → 0 < s ∧ p y := by
  have h1 : ∀ᵐ q ∂labelled ν, 0 < q.1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have h2 : ∀ᵐ q ∂labelled ν, p q.2 := Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [ae_points _ (h1.and h2)] with r hr n s y hn using hr n _ hn

/-- Different entries have different labels. -/
theorem ae_labels_ne (ν : Measure Y) [SigmaFinite ν] :
    ∀ᵐ r ∂poissonSeq (labelled ν), ∀ n m s x y, r n = some (s, x) → r m = some (s, y) → n = m := by
  have h := ae_label_injective (labelled ν) (f := Prod.fst) measurable_fst fun t => by
    have e : (Prod.fst ⁻¹' {t} : Set (ℝ × Y)) = {t} ×ˢ univ := by ext; simp
    rw [e, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton t),
      measure_mono_null inter_subset_left (measure_singleton t), zero_mul]
  filter_upwards [h] with r hr n m s x y h1 h2 using hr n m _ _ h1 h2 rfl

/-- If `ν` is infinite, there is a label in every open interval. -/
theorem ae_dense (ν : Measure Y) [SigmaFinite ν] (h : ν univ = ⊤) :
    ∀ᵐ r ∂poissonSeq (labelled ν), ∀ a b : ℝ, 0 ≤ a → a < b → ∃ n s y, r n = some (s, y) ∧ s ∈ Ioo a b := by
  have h1 : ∀ p q : ℚ, ∀ᵐ r ∂poissonSeq (labelled ν), (0 : ℝ) ≤ p → p < q → ∃ n x, r n = some x ∧ x ∈ Ioo (p : ℝ) q ×ˢ (univ : Set Y) := by
    intro p q
    by_cases hp : (0 : ℝ) ≤ p ∧ p < q
    · refine (ae_exists_point (labelled ν) (measurableSet_Ioo.prod MeasurableSet.univ) ?_).mono fun r hr _ _ => hr
      have : (p : ℝ) < q := by exact_mod_cast hp.2
      have e : Ioo (p : ℝ) q ∩ Ioi 0 = Ioo (p : ℝ) q := inter_eq_left.2 fun x hx => hp.1.trans_lt hx.1
      rw [Measure.prod_prod, h, Measure.restrict_apply measurableSet_Ioo, e, Real.volume_Ioo]
      exact ENNReal.mul_top (by simpa using this)
    · exact .of_forall fun r h1 h2 => absurd ⟨h1, h2⟩ hp
  filter_upwards [ae_all_iff.2 fun p => ae_all_iff.2 (h1 p)] with r hr a b ha hab
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hab
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
  obtain ⟨n, ⟨s, y⟩, hn, hx⟩ := hr p q (ha.trans hp1.le) (by exact_mod_cast hq1)
  exact ⟨n, s, y, hn, hp1.trans hx.1.1, hx.1.2.trans hq2⟩

/-- **Sums over bounded sets of labels are finite**, for all bounds at once. -/
theorem ae_sum_lt_top (ν : Measure Y) [SigmaFinite ν] {D : Y → ℝ≥0∞} (hD : Measurable D) (hfin : ∀ᵐ y ∂ν, D y < ⊤)
    (hm : ∫⁻ y, min (D y) 1 ∂ν < ⊤) :
    ∀ᵐ r ∂poissonSeq (labelled ν), ∀ T : ℝ, ∑' n, (r n).elim 0 (fun q => if q.1 ≤ T then D q.2 else 0) < ⊤ := by
  let D' : Y → ℝ≥0∞ := fun y => if D y = ⊤ then 0 else D y
  have hD' : Measurable D' := Measurable.ite (hD (measurableSet_singleton _)) measurable_const hD
  have h1 : ∀ k : ℕ, ∀ᵐ r ∂poissonSeq (labelled ν), ∑' n, (r n).elim 0 (fun q => if q.1 ≤ (k : ℝ) then D' q.2 else 0) < ⊤ := by
    intro k
    have hS : MeasurableSet {q : ℝ × Y | q.1 ≤ (k : ℝ)} := measurableSet_le measurable_fst measurable_const
    have hf : Measurable fun q : ℝ × Y => if q.1 ≤ (k : ℝ) then D' q.2 else 0 :=
      Measurable.ite hS (hD'.comp measurable_snd) measurable_const
    have h2 := POIA.ae_lintegral_lt_top (isPoisson_poissonSeq (labelled ν)) hf (fun q => by
      simp only [D']; split_ifs <;> first | assumption | exact ENNReal.zero_ne_top) ?_
    · filter_upwards [h2] with r hr
      rwa [lintegral_pointMeasure r hf] at hr
    · have h3 : ∀ q : ℝ × Y, 1 - POIA.nexp (if q.1 ≤ (k : ℝ) then D' q.2 else 0) ≤ (Iic (k : ℝ)).indicator 1 q.1 * min (D q.2) 1 := by
        intro q
        by_cases hq : q.1 ≤ (k : ℝ)
        · rw [ite_eq_left hq, indicator_of_mem (mem_Iic.2 hq), Pi.one_apply, one_mul]
          refine le_min ((POIA.one_sub_nexp_le _).trans ?_) (POIA.one_sub_nexp_le_one _)
          simp only [D']; split_ifs <;> simp
        · simp [hq]
      refine ne_top_of_le_ne_top ?_ (lintegral_mono h3)
      rw [lintegral_prod_mul (measurable_one.indicator measurableSet_Iic).aemeasurable (hD.min measurable_const).aemeasurable,
        lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
      refine ENNReal.mul_ne_top ?_ hm.ne
      have e : Iic (k : ℝ) ∩ Ioi 0 = Ioc 0 (k : ℝ) := by ext; simp [and_comm]
      rw [e, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.2 h1, ae_mark ν hfin] with r hr hp T
  obtain ⟨k, hk⟩ := exists_nat_ge T
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) (hr k)
  cases hn : r n with
  | none => simp
  | some q =>
    have hq := (hp n q.1 q.2 hn).2
    simp only [Option.elim_some, D', ite_eq_right hq.ne]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hk) h2
    · exact zero_le
    · exact zero_le

/-- **The whole sum is infinite.** -/
theorem ae_sum_eq_top (ν : Measure Y) [SigmaFinite ν] {D : Y → ℝ≥0∞} (hD : Measurable D) (h : ν {y | 1 < D y} ≠ 0) :
    ∀ᵐ r ∂poissonSeq (labelled ν), ∑' n, (r n).elim 0 (fun q => D q.2) = ⊤ := by
  have hS : MeasurableSet {y | 1 < D y} := measurableSet_lt measurable_const hD
  have h1 : ∀ k : ℕ, ∀ᵐ r ∂poissonSeq (labelled ν), ∃ n x, r n = some x ∧ x ∈ Ioi (k : ℝ) ×ˢ {y | 1 < D y} := by
    intro k
    refine ae_exists_point (labelled ν) (measurableSet_Ioi.prod hS) ?_
    have e : Ioi (k : ℝ) ∩ Ioi 0 = Ioi (k : ℝ) := inter_eq_left.2 fun x hx => (Nat.cast_nonneg k).trans_lt (mem_Ioi.1 hx)
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi, e, Real.volume_Ioi, ENNReal.top_mul h]
  filter_upwards [ae_all_iff.2 h1] with r hr
  by_contra htop
  have hF := ENNReal.finite_const_le_of_tsum_ne_top htop one_ne_zero
  obtain ⟨B, hB⟩ := (hF.image fun n => (r n).elim 0 Prod.fst).bddAbove
  obtain ⟨k, hk⟩ := exists_nat_ge B
  obtain ⟨n, x, hn, hx⟩ := hr k
  have h2 : (r n).elim 0 Prod.fst ≤ B := hB ⟨n, by simp only [mem_ofPred_eq, hn]; exact (show 1 < D x.2 from hx.2).le, rfl⟩
  rw [hn] at h2
  exact absurd (show (k : ℝ) < x.1 from hx.1) (not_lt.2 (h2.trans hk))

omit [Inhabited (ℝ × Y)] in
/-- **The integral of `min(D,1)`** for a size with a power tail of index less than one. -/
theorem lintegral_min_lt_top {ν : Measure Y} [SigmaFinite ν] {D : Y → ℝ≥0∞} (hD : Measurable D) {K : ℝ≥0∞} (hK : K < ⊤) {β : ℝ} (hβ : β < 1)
    (hT : ∀ z : ℝ, 0 < z → ν {y | ENNReal.ofReal z < D y} = K * ENNReal.ofReal (z ^ (-β))) : ∫⁻ y, min (D y) 1 ∂ν < ⊤ := by
  have h0 : ∀ y, min (D y) 1 ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h1 : ∫⁻ y, min (D y) 1 ∂ν = ∫⁻ y, ENNReal.ofReal (min (D y) 1).toReal ∂ν :=
    lintegral_congr fun y => (ENNReal.ofReal_toReal (h0 y)).symm
  rw [h1, lintegral_eq_lintegral_meas_lt ν (.of_forall fun _ => ENNReal.toReal_nonneg)
    (hD.min measurable_const).ennreal_toReal.aemeasurable]
  have h2 : ∀ z ∈ Ioi (0 : ℝ), ν {y | z < (min (D y) 1).toReal} ≤
      (Ioo (0 : ℝ) 1).indicator (fun z => K * ENNReal.ofReal (z ^ (-β))) z := by
    intro z hz
    by_cases hz1 : z < 1
    · rw [indicator_of_mem (show z ∈ Ioo (0 : ℝ) 1 from ⟨hz, hz1⟩), ← hT z hz]
      refine measure_mono fun y hy => ?_
      exact ((ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt hz) (h0 y)).2 hy).trans_le (min_le_left _ _)
    · have : {y | z < (min (D y) 1).toReal} = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => hz1 (lt_of_lt_of_le hy ?_)
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right (D y) 1)
      rw [this, measure_empty]
      exact zero_le
  refine (setLIntegral_mono' measurableSet_Ioi h2).trans_lt ?_
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ hK.ne]
  refine ENNReal.mul_lt_top hK ?_
  exact ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)).lintegral_lt_top

omit [Inhabited (ℝ × Y)] in
/-- A measure with a power tail is infinite. -/
theorem univ_eq_top {ν : Measure Y} {D : Y → ℝ≥0∞} {K : ℝ≥0∞} (hK : 0 < K) {β : ℝ} (hβ : 0 < β)
    (hT : ∀ z : ℝ, 0 < z → ν {y | ENNReal.ofReal z < D y} = K * ENNReal.ofReal (z ^ (-β))) : ν univ = ⊤ := by
  have h1 : Tendsto (fun z : ℝ => K * ENNReal.ofReal (z ^ (-β))) (𝓝[>] 0) (𝓝 (K * ⊤)) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_neg_nhdsGT_zero (by linarith)))
      (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.mul_top hK.ne'] at h1
  refine top_le_iff.1 (le_of_tendsto h1 ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← hT z hz]
  exact measure_mono (subset_univ _)

end MoT.S04J0

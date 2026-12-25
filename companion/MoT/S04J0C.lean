import IGBlueprint.S76WeldingData
import MoT.S04J0B
import MoT.SRO3
import MoT.S04C1

/-!
# 4.C2a: labels, sizes and sums of the beads of a thin wedge (text 06-levels 377-383)

`labels_sizes_sums_of` proves the statement from two facts, given as hypotheses: the sizes are Borel functions of the field, and the tails of 4.C1b.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04J0

variable {γ w : ℝ}

theorem drift_eq (hγ : γ ∈ Ioo 0 2) : -wedgeDrift γ w = γ / 2 - w / γ := by
  have := hγ.1.ne'
  unfold wedgeDrift; field_simp; ring

/-- The sizes are Borel functions of the field, if area and length are (3.A2m). -/
theorem measurable_total_of (H : (∀ (γ : ℝ),
    (∀ U : Window, Measurable (qArea γ : Fld U → Measure ℂ) ∧
      MeasurableSet {h : Fld U | QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)}) ∧
    ∀ (U : Window) (J : Set ℝ), MoT.Anc.FlatEdge U J → Measurable (MoT.Anc.edgeLen γ J : Fld U → Measure ℝ) ∧
      MeasurableSet {h : Fld U | QuantumZipper.IsVagueLimitOnR J (MoT.Anc.edgeSeq γ h) (MoT.Anc.edgeLen γ J h)})) (γ : ℝ) (g : Anc.Gauge) : Measurable (g.total γ) := by
  cases g with
  | len s =>
    have h1 : Measurable (qLen γ) := by
      have := ((H γ).2 hWin {0}ᶜ ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩).1
      have e : (Anc.edgeLen γ {0}ᶜ : HField → Measure ℝ) = qLen γ := funext fun h => Anc.edgeLen_half γ _ h
      rwa [e] at this
    have h2 : Anc.Gauge.total γ (.len s) = fun h => qLen γ h s.ray := funext fun h => bankTotal_eq γ h s
    have h3 : MeasurableSet s.ray := measurable_const_mul s.sign (measurableSet_Ioi (a := (0 : ℝ)))
    rw [h2]
    exact (Measure.measurable_coe h3).comp h1
  | area => exact (Measure.measurable_coe MeasurableSet.univ).comp ((H γ).1 hWin).1

/-- The power tail of each size under the bead measure of the thin wedge, with an index in `(0,1)`. -/
theorem tail_of (H : (∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ c : ℝ, 0 < c → ∀ z : ℝ, 0 < z →
      (∀ s : Side, beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h s} =
        (∫⁻ h, bankTotal γ h s ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h .left + bankTotal γ h .right} =
        (∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < qArea γ h univ} =
        (∫⁻ h, qArea γ h univ ^ (c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(c / γ))) ∧
      twoSided.prod (maxInt 2 c) {q | ENNReal.ofReal z < Anc.lifetime γ c q} =
        (∫⁻ b, Anc.lifetime γ c (b, 0) ^ (c / γ) ∂twoSided) * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    (∀ c : ℝ, 0 < c →
      (∀ᵐ h ∂beadMeasure γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      (∀ᵐ h ∂Anc.maxZero γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      ∀ᵐ q ∂twoSided.prod (maxInt 2 c), 0 < Anc.lifetime γ c q ∧ Anc.lifetime γ c q < ⊤) ∧
    ∀ c : ℝ, 0 < c →
      (∀ q ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ q ∂Anc.maxZero γ c = K) ∧
      (∀ q ∈ Ioc (0 : ℝ) 1, 0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c < ⊤) ∧
      (∀ q ∈ Ioo (0 : ℝ) (Min.min 1 (2 / γ ^ 2)), 0 < ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c < ⊤) ∧
      ∀ q : ℝ, 0 < q → 0 < ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided ∧ ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided < ⊤)) (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (g : Anc.Gauge) :
    ∃ (K : ℝ≥0∞) (β : ℝ), 0 < K ∧ K < ⊤ ∧ 0 < β ∧ β < 1 ∧ ∀ z : ℝ, 0 < z →
      beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal z < g.total γ h} = K * ENNReal.ofReal (z ^ (-β)) := by
  have h0 := hγ.1
  have p1 : 0 < w / γ := div_pos hw h0
  have p2 : w / γ < γ / 2 := by rw [div_lt_iff₀ h0]; nlinarith
  have hc : 0 < -wedgeDrift γ w := by rw [drift_eq hγ]; linarith
  have hc' : -wedgeDrift γ w < γ / 2 := by rw [drift_eq hγ]; linarith
  set c := -wedgeDrift γ w
  obtain ⟨T, -, M⟩ := H hγ
  cases g with
  | len s =>
    have hq : 0 < 2 * c / γ := by positivity
    have hq1 : 2 * c / γ < 1 := by rw [div_lt_one h0]; linarith
    obtain ⟨K, k0, k1, hK⟩ := (M c hc).1 _ ⟨hq, hq1.le⟩
    exact ⟨K, _, k0, k1, hq, hq1, fun z hz => by rw [← hK s]; exact (T c hc z hz).1 s⟩
  | area =>
    have hk : (1 : ℝ) / 2 < min 1 (2 / γ ^ 2) := by
      refine lt_min (by norm_num) ?_
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [hγ.2]
    have hq : c / γ < 1 / 2 := by rw [div_lt_iff₀ h0]; linarith
    have h := (M c hc).2.2.1 _ ⟨div_pos hc h0, hq.trans hk⟩
    exact ⟨_, _, h.1, h.2, div_pos hc h0, by linarith, fun z hz => (T c hc z hz).2.2.1⟩

theorem ae_all_gauge {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Anc.Gauge → Ω → Prop} (h : ∀ g, ∀ᵐ ω ∂P, p g ω) :
    ∀ᵐ ω ∂P, ∀ g, p g ω := by
  filter_upwards [h .area, h (.len .left), h (.len .right)] with ω h1 h2 h3 g
  rcases g with s | _
  · cases s <;> assumption
  · exact h1

theorem eq_some_lab {r : RawChain HField} {i : ℕ} (hi : (r i).isSome) : r i = some (lab r i, fieldAt r i) := by
  obtain ⟨⟨s, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
  simp only [lab, fieldAt, e, Option.map_some, Option.getD_some]

theorem term_le (r : RawChain HField) (D : HField → ℝ≥0∞) (T : ℝ) (i : ℕ) :
    (if (r i).isSome ∧ lab r i ≤ T then D (fieldAt r i) else 0) = (r i).elim 0 fun q => if q.1 ≤ T then D q.2 else 0 := by
  by_cases hi : (r i).isSome
  · rw [eq_some_lab hi]
    simp only [Option.isSome_some, true_and, Option.elim_some]
  · rw [ite_eq_right fun h => hi h.1, Option.not_isSome_iff_eq_none.1 hi, Option.elim_none]

theorem term_all (r : RawChain HField) (D : HField → ℝ≥0∞) (i : ℕ) :
    (if (r i).isSome then D (fieldAt r i) else 0) = (r i).elim 0 fun q => D q.2 := by
  by_cases hi : (r i).isSome
  · rw [eq_some_lab hi]
    simp only [Option.isSome_some, ite_true, Option.elim_some]
  · rw [ite_eq_right hi, Option.not_isSome_iff_eq_none.1 hi, Option.elim_none]

/-- 4.C2a for any `σ`-finite measure `ν` on fields and any sizes `D g` with power tails of index in `(0,1)`. -/
theorem chain_of (ν : Measure HField) [SigmaFinite ν] (D : Anc.Gauge → HField → ℝ≥0∞) (hm : ∀ g, Measurable (D g))
    (ht : ∀ g, ∃ (K : ℝ≥0∞) (β : ℝ), 0 < K ∧ K < ⊤ ∧ 0 < β ∧ β < 1 ∧ ∀ z : ℝ, 0 < z →
      ν {h | ENNReal.ofReal z < D g h} = K * ENNReal.ofReal (z ^ (-β)))
    (hpos : ∀ᵐ h ∂ν, ∀ g, 0 < D g h ∧ D g h < ⊤) :
    ∀ᵐ r ∂poissonSeq (labelled ν),
      (∀ i, (r i).isSome → 0 < lab r i ∧ ∀ g, 0 < D g (fieldAt r i) ∧ D g (fieldAt r i) < ⊤) ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b) ∧
      ∀ g, (∀ T : ℝ, (∑' i, if (r i).isSome ∧ lab r i ≤ T then D g (fieldAt r i) else 0) < ⊤) ∧
        (∑' i, if (r i).isSome then D g (fieldAt r i) else 0) = ⊤ := by
  have hinf : ν univ = ⊤ := by
    obtain ⟨K, β, k0, -, hβ, -, hT⟩ := ht .area
    exact univ_eq_top k0 hβ hT
  have h1 : ∀ g : Anc.Gauge, ∀ᵐ r ∂poissonSeq (labelled ν), ∀ T : ℝ,
      ∑' n, (r n).elim 0 (fun q => if q.1 ≤ T then D g q.2 else 0) < ⊤ := by
    intro g
    obtain ⟨K, β, -, k1, -, hβ, hT⟩ := ht g
    exact ae_sum_lt_top ν (hm g) (hpos.mono fun h hh => (hh g).2) (lintegral_min_lt_top (hm g) k1 hβ hT)
  have h2 : ∀ g : Anc.Gauge, ∀ᵐ r ∂poissonSeq (labelled ν), ∑' n, (r n).elim 0 (fun q => D g q.2) = ⊤ := by
    intro g
    obtain ⟨K, β, k0, -, -, -, hT⟩ := ht g
    have h := hT 1 one_pos
    rw [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h
    exact ae_sum_eq_top ν (hm g) (h.trans_ne k0.ne')
  have h1' := ae_all_gauge h1
  have h2' := ae_all_gauge h2
  filter_upwards [ae_mark ν hpos, ae_labels_ne ν, ae_dense ν hinf, h1', h2'] with r a1 a2 a3 a4 a5
  refine ⟨fun i hi => a1 i _ _ (eq_some_lab hi), fun i j hi hj hij => ?_, fun a b ha hab => ?_, fun g => ⟨fun T => ?_, ?_⟩⟩
  · have e := eq_some_lab hi
    rw [hij] at e
    exact a2 i j _ _ _ e (eq_some_lab hj)
  · obtain ⟨i, s, h, e, hs⟩ := a3 a b ha hab
    have hi : (r i).isSome := by rw [e]; rfl
    have e' : lab r i = s := by simp only [lab, e, Option.map_some, Option.getD_some]
    exact ⟨i, hi, by rwa [e']⟩
  · simp_rw [term_le]
    exact a4 g T
  · simp_rw [term_all]
    exact a5 g

/-- **4.C2a from the measurability of the sizes (3.A2m) and the tails (4.C1b).** -/
theorem labels_sizes_sums_of (HA : (∀ (γ : ℝ),
    (∀ U : Window, Measurable (qArea γ : Fld U → Measure ℂ) ∧
      MeasurableSet {h : Fld U | QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)}) ∧
    ∀ (U : Window) (J : Set ℝ), MoT.Anc.FlatEdge U J → Measurable (MoT.Anc.edgeLen γ J : Fld U → Measure ℝ) ∧
      MeasurableSet {h : Fld U | QuantumZipper.IsVagueLimitOnR J (MoT.Anc.edgeSeq γ h) (MoT.Anc.edgeLen γ J h)})) (HC : (∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ c : ℝ, 0 < c → ∀ z : ℝ, 0 < z →
      (∀ s : Side, beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h s} =
        (∫⁻ h, bankTotal γ h s ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h .left + bankTotal γ h .right} =
        (∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < qArea γ h univ} =
        (∫⁻ h, qArea γ h univ ^ (c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(c / γ))) ∧
      twoSided.prod (maxInt 2 c) {q | ENNReal.ofReal z < Anc.lifetime γ c q} =
        (∫⁻ b, Anc.lifetime γ c (b, 0) ^ (c / γ) ∂twoSided) * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    (∀ c : ℝ, 0 < c →
      (∀ᵐ h ∂beadMeasure γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      (∀ᵐ h ∂Anc.maxZero γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      ∀ᵐ q ∂twoSided.prod (maxInt 2 c), 0 < Anc.lifetime γ c q ∧ Anc.lifetime γ c q < ⊤) ∧
    ∀ c : ℝ, 0 < c →
      (∀ q ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ q ∂Anc.maxZero γ c = K) ∧
      (∀ q ∈ Ioc (0 : ℝ) 1, 0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c < ⊤) ∧
      (∀ q ∈ Ioo (0 : ℝ) (Min.min 1 (2 / γ ^ 2)), 0 < ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c < ⊤) ∧
      ∀ q : ℝ, 0 < q → 0 < ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided ∧ ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided < ⊤)) : (∀ {γ : ℝ} {w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ w,
      (∀ i, (r i).isSome → 0 < lab r i ∧ ∀ g : Anc.Gauge, 0 < g.total γ (fieldAt r i) ∧ g.total γ (fieldAt r i) < ⊤) ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b) ∧
      ∀ g : Anc.Gauge, (∀ T : ℝ, (∑' i, if (r i).isSome ∧ lab r i ≤ T then g.total γ (fieldAt r i) else 0) < ⊤) ∧
        (∑' i, if (r i).isSome then g.total γ (fieldAt r i) else 0) = ⊤) := by
  intro γ w hγ hw hw'
  have hc : 0 < -wedgeDrift γ w := by
    have p2 : w / γ < γ / 2 := by rw [div_lt_iff₀ hγ.1]; nlinarith
    rw [drift_eq hγ]; linarith
  have : SigmaFinite (beadMeasure γ (-wedgeDrift γ w)) := SRO3.sigmaFinite_beadMeasure hγ hc
  have hpos : ∀ᵐ h ∂beadMeasure γ (-wedgeDrift γ w), ∀ g : Anc.Gauge, 0 < g.total γ h ∧ g.total γ h < ⊤ := by
    filter_upwards [((HC hγ).2.1 _ hc).1] with h hh g
    cases g with
    | len s => exact hh.2.2 s
    | area => exact ⟨hh.1, hh.2.1⟩
  exact chain_of _ (fun g => g.total γ) (measurable_total_of HA γ) (tail_of HC hγ hw hw') hpos

theorem labels_sizes_sums : ∀ {γ : ℝ} {w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ w,
      (∀ i, (r i).isSome → 0 < lab r i ∧ ∀ g : Anc.Gauge, 0 < g.total γ (fieldAt r i) ∧ g.total γ (fieldAt r i) < ⊤) ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b) ∧
      ∀ g : Anc.Gauge, (∀ T : ℝ, (∑' i, if (r i).isSome ∧ lab r i ≤ T then g.total γ (fieldAt r i) else 0) < ⊤) ∧
        (∑' i, if (r i).isSome then g.total γ (fieldAt r i) else 0) = ⊤ := labels_sizes_sums_of @MoT.S03A2M.choice_borel @MoT.S04C1.tails

end MoT.S04J0

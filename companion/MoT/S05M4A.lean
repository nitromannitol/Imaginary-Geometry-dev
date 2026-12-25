import MoT.Anc11Def

/-!
# 5.M4, part A: the level of a growing size is one Borel function (text 07-charts 112 to 120)

`root`: a continuous strictly increasing size takes each value between its limits exactly once. `aemeasurable_root`: the place is Borel, because
`x < q` is a condition on one size, that at `q`. `scaleOf_eq`, `scaleOf_dil`: `Anc.scaleOf` is this place, and it follows a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M4

/-! ## The place at which a size is attained -/

/-- `x` is the one place at which the increasing size `A` has the value `m`. -/
structure IsRoot {β : Type} [LT β] (A : ℝ → β) (m : β) (x : ℝ) : Prop where
  pos : 0 < x
  eq : A x = m
  lt : ∀ q, 0 < q → (x < q ↔ m < A q)
  only : ∀ q, 0 < q → A q = m → q = x

section Root

variable {β : Type} [LinearOrder β] [TopologicalSpace β] [OrderTopology β] {A : ℝ → β} {m lo hi : β}

theorem root (hc : ContinuousOn A (Ioi 0)) (hs : StrictMonoOn A (Ioi 0)) (h0 : Tendsto A (𝓝[>] 0) (𝓝 lo)) (h1 : Tendsto A atTop (𝓝 hi))
    (hlo : lo < m) (hhi : m < hi) : ∃ x, IsRoot A m x := by
  obtain ⟨a, ha, ha'⟩ := ((h0.eventually_lt_const hlo).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hb'⟩ := ((h1.eventually_const_lt hhi).and (eventually_gt_atTop 0)).exists
  obtain ⟨x, hx, rfl⟩ := isPreconnected_Ioi.intermediate_value ha' hb' hc ⟨ha.le, hb.le⟩
  exact ⟨x, hx, rfl, fun q hq => (hs.lt_iff_lt hx hq).symm, fun q hq h => hs.injOn hq hx h⟩

omit [TopologicalSpace β] [OrderTopology β] in
theorem IsRoot.existsUnique {x : ℝ} (h : IsRoot A m x) : ∃! a : ℝ, 0 < a ∧ A a = m :=
  ⟨x, ⟨h.pos, h.eq⟩, fun y hy => h.only y hy.1 hy.2⟩

/-- On a Borel set on which it is the place of a Borel value of Borel sizes, a function is Borel. -/
theorem measurable_root [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] {X : Type} [MeasurableSpace X] {S : Set X}
    (hS : MeasurableSet S) {A : X → ℝ → β} {m : X → β} {x : X → ℝ} (mA : ∀ a, 0 < a → Measurable fun w => A w a) (mm : Measurable m)
    (h : ∀ w ∈ S, IsRoot (A w) (m w) (x w)) : Measurable (S.indicator x) := by
  refine measurable_of_Iio fun q => ?_
  by_cases hq0 : 0 < q
  swap
  · have e : S.indicator x ⁻¹' Iio q = ∅ := eq_empty_of_forall_notMem fun w (hw : S.indicator x w < q) =>
      hq0 ((indicator_nonneg (fun w hw => (h w hw).pos.le) w).trans_lt hw)
    rw [e]; exact MeasurableSet.empty
  have e : S.indicator x ⁻¹' Iio q = {_w : X | 0 < q} ∩ (Sᶜ ∪ {w | m w < A w q}) := by
    ext w
    simp only [mem_preimage, mem_Iio, mem_inter_iff, mem_ofPred_eq, mem_union, mem_compl_iff]
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      have := h w hw
      exact ⟨fun hq => ⟨this.pos.trans hq, Or.inr ((this.lt q (this.pos.trans hq)).1 hq)⟩,
        fun hq => (this.lt q hq.1).2 (hq.2.resolve_left fun hn => hn hw)⟩
    · rw [indicator_of_notMem hw]
      exact ⟨fun hq => ⟨hq, Or.inl hw⟩, fun hq => hq.1⟩
  rw [e]
  exact (MeasurableSet.const _).inter (hS.compl.union (measurableSet_lt mm (mA q hq0)))

theorem aemeasurable_root [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] {X : Type} [MeasurableSpace X] {μ : Measure X}
    {A : X → ℝ → β} {m : X → β} {x : X → ℝ} (mA : ∀ a, 0 < a → Measurable fun w => A w a) (mm : Measurable m)
    (h : ∀ᵐ w ∂μ, IsRoot (A w) (m w) (x w)) : AEMeasurable x μ := by
  have h0 := ae_iff.1 h
  refine ⟨_, measurable_root (x := x) (measurableSet_toMeasurable μ {w | ¬ IsRoot (A w) (m w) (x w)}).compl mA mm fun w hw => ?_, ?_⟩
  · by_contra hn; exact hw (subset_toMeasurable μ _ hn)
  · have h1 : ∀ᵐ w ∂μ, w ∉ toMeasurable μ {w | ¬ IsRoot (A w) (m w) (x w)} := by
      rw [ae_iff]; simpa only [not_not, ofPred_mem_eq, measure_toMeasurable] using h0
    filter_upwards [h1] with w hw
    exact (indicator_of_mem (s := (toMeasurable μ {w | ¬ IsRoot (A w) (m w) (x w)})ᶜ) hw x).symm

end Root

/-! ## `scaleOf` -/

theorem scaleOf_eq {A : ℝ → ℝ≥0∞} {m : ℝ≥0∞} {x : ℝ} (h : IsRoot A m x) : Anc.scaleOf A ⊤ m = x := by
  have e : {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ A a = m} = {x} := by
    ext y
    exact ⟨fun hy => h.only y hy.1 hy.2.2, fun hy => by rw [mem_singleton_iff.1 hy]; exact ⟨h.pos, ENNReal.ofReal_lt_top, h.eq⟩⟩
  unfold Anc.scaleOf
  rw [e, ite_eq_left (singleton_nonempty x), csInf_singleton]

theorem isRoot_scaleOf {A : ℝ → ℝ≥0∞} {m : ℝ≥0∞} (h : ∃ x, IsRoot A m x) : IsRoot A m (Anc.scaleOf A ⊤ m) := by
  obtain ⟨x, hx⟩ := h
  rwa [scaleOf_eq hx]

/-- After the dilation by `s` the place is divided by `s`. -/
theorem IsRoot.dil {A A' : ℝ → ℝ≥0∞} {m : ℝ≥0∞} {x s : ℝ} (h : IsRoot A m x) (hs : 0 < s) (e : ∀ a, 0 < a → A' a = A (s * a)) :
    IsRoot A' m (x / s) := by
  have h1 : s * (x / s) = x := mul_div_cancel₀ x hs.ne'
  refine ⟨div_pos h.pos hs, by rw [e _ (div_pos h.pos hs), h1, h.eq], fun q hq => ?_, fun q hq hm => ?_⟩
  · rw [e q hq, ← h.lt _ (mul_pos hs hq), div_lt_iff₀ hs, mul_comm]
  · rw [eq_div_iff hs.ne', mul_comm]
    exact h.only _ (mul_pos hs hq) (by rw [← e q hq, hm])

end MoT.S05M4

import IGBlueprint.Chordal

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

theorem measurableSet_option {α : Type} [MeasurableSpace α] {S : Set (Option α)}
    (h : MeasurableSet (some ⁻¹' S)) : MeasurableSet S := by
  have hsome : MeasurableSet (some '' (some ⁻¹' S) : Set (Option α)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, h, rfl⟩)
  have hnone : MeasurableSet ({none} : Set (Option α)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  by_cases h0 : none ∈ S
  · have e : S = some '' (some ⁻¹' S) ∪ {none} := by
      ext o; cases o <;> simp [h0]
    exact (congrArg MeasurableSet e).mpr (hsome.union hnone)
  · have e : S = some '' (some ⁻¹' S) := by
      ext o; cases o <;> simp [h0]
    exact (congrArg MeasurableSet e).mpr hsome

theorem measurable_option_elim {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (c : β) :
    Measurable (fun o : Option α => o.elim c f) :=
  fun _ hs => measurableSet_option (hf hs)

theorem measurableSet_option_ne_none (α : Type) [MeasurableSpace α] :
    MeasurableSet {o : Option α | o ≠ none} :=
  measurableSet_option (by
    have e : (some ⁻¹' {o : Option α | o ≠ none}) = univ := by ext a; simp
    exact (congrArg MeasurableSet e).mpr MeasurableSet.univ)

theorem measurable_option_elim' {γ α β : Type} [MeasurableSpace γ] [MeasurableSpace α]
    [MeasurableSpace β] {g : γ → Option α} (hg : Measurable g) {f : α → β} (hf : Measurable f)
    {c : γ → β} (hc : Measurable c) : Measurable fun z => (g z).elim (c z) f := by
  intro s hs
  have h1 : MeasurableSet (g ⁻¹' {none}) :=
    hg (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))
  have h2 : MeasurableSet (g ⁻¹' (some '' (f ⁻¹' s))) :=
    hg (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hs, rfl⟩))
  have e : (fun z => (g z).elim (c z) f) ⁻¹' s =
      g ⁻¹' {none} ∩ c ⁻¹' s ∪ g ⁻¹' (some '' (f ⁻¹' s)) := by
    ext z; cases h : g z <;> simp [h]
  rw [e]; exact (h1.inter (hc hs)).union h2

/-- Evaluation through dyadic times. It is jointly measurable and it returns the value of
a continuous path. -/
def dyEval (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  limsup (fun k : ℕ => f ((⌊r * 2^k⌋ : ℝ) / 2^k)) atTop

theorem measurable_dyEval {α : Type} [MeasurableSpace α] {f : α → ℝ → ℝ} {r : α → ℝ}
    (hf : Measurable f) (hr : Measurable r) : Measurable fun a => dyEval (f a) (r a) := by
  refine Measurable.limsup fun k => ?_
  have h : Measurable (fun q : (ℝ → ℝ) × ℤ => q.1 ((q.2 : ℝ) / 2^k)) :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply ((n:ℝ) / 2^k)
  exact h.comp (hf.prodMk (hr.mul_const _).floor)

theorem dyEval_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) : dyEval f r = f r := by
  refine Tendsto.limsup_eq ((hf.tendsto r).comp ?_)
  have h2 : ∀ k : ℕ, (0:ℝ) < 2^k := fun k => by positivity
  have h0 : Tendsto (fun k : ℕ => r - (1/2 : ℝ)^k) atTop (𝓝 r) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun k => ?_) (fun k => ?_)
  · show r - (1/2 : ℝ)^k ≤ (⌊r * 2^k⌋ : ℝ) / 2^k
    rw [le_div_iff₀ (h2 k), sub_mul, ← mul_pow]
    norm_num
    linarith [Int.lt_floor_add_one (r * 2^k)]
  · show (⌊r * 2^k⌋ : ℝ) / 2^k ≤ r
    rw [div_le_iff₀ (h2 k)]
    exact Int.floor_le _

end IGBlueprint.Lib.N34_2

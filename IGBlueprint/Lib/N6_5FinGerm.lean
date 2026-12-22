import IGBlueprint.Lib.N6_5FinChain
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Lib.N17_2Ends

/-!
# Node 6.5: functions of the two ends

* `GermSet`: sets of pairs of curves read from every pair of stubs;
* `germ_read`: a function which is the same for typical curves with common small stubs is read from
  a germ set;
* `germ_const`: if the germ sets are trivial with a common value for two laws, the function is
  constant almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- A set read from the two stubs of every size. -/
def GermSet (A : Set (Curve × Curve)) : Prop :=
  ∀ r : ℝ, 0 < r → MeasurableSet[observed (stubs r)] A

theorem GermSet.joint {A : Set (Curve × Curve)} (h : GermSet A) (μ : Measure (Curve × Curve)) :
    JointGerm μ A := fun r hr => ⟨A, h r hr, Eventually.of_forall fun _ => Iff.rfl⟩

theorem measurable_stubs (r : ℝ) : Measurable (stubs r) :=
  ((N6_3.measurable_stub r).comp measurable_fst).prodMk
    ((N6_3.measurable_stub r).comp measurable_snd)

theorem GermSet.measurable {A : Set (Curve × Curve)} (h : GermSet A) : MeasurableSet A :=
  (measurable_stubs 1).comap_le _ (h 1 one_pos)

theorem observed_mono {r R : ℝ} (hr : 0 < r) (h : r ≤ R) :
    observed (stubs r) ≤ observed (stubs R) := by
  have e : stubs r = stubs r ∘ stubs R := funext fun p =>
    Prod.ext (N6_3.stub_stub p.1 hr h).symm (N6_3.stub_stub p.2 hr h).symm
  unfold observed
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_stubs r).comap_le

/-- The upper limit of sets read from smaller and smaller stubs. -/
theorem germ_limsup {B : ℕ → Set (Curve × Curve)} {N : ℕ}
    (h : ∀ n, N ≤ n → MeasurableSet[observed (stubs (1 / ((n : ℝ) + 1)))] (B n)) :
    GermSet (limsup B atTop) := by
  intro r hr
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  rw [← Filter.limsup_nat_add B (max N m)]
  refine @MeasurableSet.measurableSet_limsup _ (observed (stubs r)) _ fun n => ?_
  have h1 : (m : ℝ) + 1 ≤ ((n + max N m : ℕ) : ℝ) + 1 := by
    have : m ≤ n + max N m := (le_max_right _ _).trans (Nat.le_add_left _ _)
    exact_mod_cast Nat.succ_le_succ this
  have h2 : 1 / (((n + max N m : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) h1
  exact observed_mono (by positivity) (h2.trans hm.le) _
    (h _ ((le_max_left _ _).trans (Nat.le_add_left _ _)))

/-- **A function of the ends is read from a germ set.** -/
theorem germ_read {μ : Measure Curve} {g : Curve → ℝ} (hg : Measurable g) {S : Set Curve}
    (hS : ∀ᵐ x ∂μ, x ∈ S) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ r, 0 < r → r < r₀ →
      stubs r (x₁, x₁.rev) = stubs r (x₂, x₂.rev) → g x₁ = g x₂) {U : Set ℝ}
    (hU : MeasurableSet U) :
    ∃ A, GermSet A ∧ ∀ᵐ x ∂μ, (g x ∈ U ↔ (x, x.rev) ∈ A) := by
  set S' := (toMeasurable μ Sᶜ)ᶜ with hS'
  have hS'm : MeasurableSet S' := (measurableSet_toMeasurable _ _).compl
  have hS's : S' ⊆ S := by
    rw [hS', compl_subset_comm]; exact subset_toMeasurable _ _
  have hS'0 : ∀ᵐ x ∂μ, x ∈ S' := by
    rw [ae_iff]
    show μ S'ᶜ = 0
    rw [hS', compl_compl, measure_toMeasurable]
    exact hS
  have hΦ : ∀ r, Measurable fun x : Curve => stubs r (x, x.rev) := fun r =>
    (measurable_stubs r).comp (measurable_id.prodMk N17_2Rev.continuous_rev.measurable)
  have hsep : ∀ r, 0 < r → r < r₀ → ∃ B, MeasurableSet B ∧
      ∀ x ∈ S', g x ∈ U ↔ stubs r (x, x.rev) ∈ B := by
    intro r hr hrr
    have a1 : AnalyticSet ((fun x : Curve => stubs r (x, x.rev)) '' (S' ∩ g ⁻¹' U)) :=
      (hS'm.inter (hg hU)).analyticSet_image (hΦ r)
    have a2 : AnalyticSet ((fun x : Curve => stubs r (x, x.rev)) '' (S' ∩ g ⁻¹' Uᶜ)) :=
      (hS'm.inter (hg hU.compl)).analyticSet_image (hΦ r)
    obtain ⟨B, h1, h2, h3⟩ := a1.measurablySeparable a2 (by
      rw [disjoint_left]
      rintro _ ⟨x, ⟨hx, hxU⟩, rfl⟩ ⟨y, ⟨hy, hyU⟩, he⟩
      refine hyU ?_
      have := h x (hS's hx) y (hS's hy) r hr hrr he.symm
      show g y ∈ U
      rw [← this]; exact hxU)
    refine ⟨B, h3, fun x hx => ⟨fun hxU => h1 ⟨x, ⟨hx, hxU⟩, rfl⟩, fun hB => ?_⟩⟩
    by_contra hn
    exact disjoint_left.1 h2 ⟨x, ⟨hx, hn⟩, rfl⟩ hB
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr₀
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hle : ∀ n, N ≤ n → 1 / ((n : ℝ) + 1) < r₀ := fun n hn =>
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)) hN
  have hc : ∀ n : ℕ, ∃ B, MeasurableSet[observed (stubs (1 / ((n : ℝ) + 1)))] B ∧
      (N ≤ n → ∀ x ∈ S', g x ∈ U ↔ (x, x.rev) ∈ B) := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨B, hB, hx⟩ := hsep _ (hpos n) (hle n hn)
      exact ⟨_, ⟨B, hB, rfl⟩, fun _ => hx⟩
    · exact ⟨∅, @MeasurableSet.empty _ (observed _), fun h => absurd h hn⟩
  choose B hB1 hB2 using hc
  refine ⟨limsup B atTop, germ_limsup (N := N) fun n _ => hB1 n, ?_⟩
  filter_upwards [hS'0] with x hx
  rw [mem_limsup_iff_frequently_mem]
  constructor
  · intro hxU
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop N] with n hn using (hB2 n hn x hx).1 hxU
  · intro hf
    obtain ⟨n, hn, hxB⟩ := frequently_atTop.1 hf N
    exact (hB2 n hn x hx).2 hxB

theorem measurable_pair : Measurable fun x : Curve => (x, x.rev) :=
  measurable_id.prodMk N17_2Rev.continuous_rev.measurable

theorem twoEnds_apply {μ : Measure Curve} {A : Set (Curve × Curve)} (hA : MeasurableSet A) :
    twoEnds μ A = μ {x | (x, x.rev) ∈ A} := Measure.map_apply measurable_pair hA

/-- **Functions of the ends are constant.** -/
theorem germ_const {μ ν : Measure Curve} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h0 : ∀ A, GermSet A → twoEnds μ A = twoEnds ν A ∧ ZeroOne (twoEnds μ) A) {g : Curve → ℝ}
    (hg : ∀ U : Set ℝ, MeasurableSet U →
      ∃ A, GermSet A ∧ ∀ᵐ x ∂(μ + ν), (g x ∈ U ↔ (x, x.rev) ∈ A)) :
    ∃ c, ∀ᵐ x ∂(μ + ν), g x = c := by
  refine exists_eventuallyEq_const_of_forall_separating (l := ae (μ + ν)) (f := g)
    MeasurableSet fun U hU => ?_
  obtain ⟨A, hA, hx⟩ := hg U hU
  obtain ⟨h1, h2⟩ := h0 A hA
  have hAm := hA.measurable
  have hpre : MeasurableSet {x : Curve | (x, x.rev) ∈ A} := measurable_pair hAm
  rcases h2 with h2 | h2
  · right
    have h3 : ∀ᵐ x ∂(μ + ν), x ∉ {x : Curve | (x, x.rev) ∈ A} := by
      rw [← measure_eq_zero_iff_ae_notMem, Measure.add_apply, ← twoEnds_apply hAm,
        ← twoEnds_apply hAm, ← h1, h2, add_zero]
    filter_upwards [hx, h3] with x h4 h5 using fun h6 => h5 (h4.1 h6)
  · left
    have h3 : ∀ᵐ x ∂(μ + ν), x ∈ {x : Curve | (x, x.rev) ∈ A} := by
      rw [ae_add_measure_iff]
      exact ⟨(prob_compl_eq_zero_iff hpre).2 (by rw [← twoEnds_apply hAm, h2]),
        (prob_compl_eq_zero_iff hpre).2 (by rw [← twoEnds_apply hAm, ← h1, h2])⟩
    filter_upwards [hx, h3] with x h4 h5 using h4.2 h5

end IGBlueprint.Lib.N6_5Fin

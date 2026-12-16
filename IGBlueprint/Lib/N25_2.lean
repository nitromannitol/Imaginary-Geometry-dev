import IGBlueprint.Gauges

/-!
# Node 25.2: measure-theoretic steps of the printed route

The printed proof (IG.tex 10380-10411) splits a field on a slightly larger window into Dirichlet
noise and an independent harmonic part, cuts the harmonic part off, and concludes by Gaussian
translation; the variation statement comes from shift estimates. This file holds the general
steps of that route:

* total variation `tv`: bounds, symmetry, triangle inequality, contraction under maps, and the
  squeeze used to pass to the limit (`tendsto_tv_of`);
* `Equivalent`: reflexive, symmetric, transitive, preserved by measurable maps;
* an independent shift (`addLaw ν ρ`, the law of `X + Y` with `Y` independent of `X`) keeps the
  law equivalent when every fixed shift does (`equivalent_addLaw`);
* addition of distributions is measurable for the cylinder σ-algebra (`measurableAdd₂_fld`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open IGBlueprint

/-! ### Total variation -/

section TV

variable {X : Type} [MeasurableSpace X] {μ ν ρ : Measure X}

def tvSet (μ ν : Measure X) : Set ℝ :=
  {r | ∃ A, MeasurableSet A ∧ r = |(μ A).toReal - (ν A).toReal|}

theorem tv_eq (μ ν : Measure X) : tv μ ν = sSup (tvSet μ ν) := rfl

theorem tvSet_bdd [IsFiniteMeasure μ] [IsFiniteMeasure ν] : BddAbove (tvSet μ ν) := by
  refine ⟨(μ univ).toReal + (ν univ).toReal, ?_⟩
  rintro _ ⟨A, -, rfl⟩
  have h1 : (μ A).toReal ≤ (μ univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  have h2 : (ν A).toReal ≤ (ν univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  have h3 := ENNReal.toReal_nonneg (a := μ A)
  have h4 := ENNReal.toReal_nonneg (a := ν A)
  rw [abs_le]
  constructor <;> linarith

theorem le_tv [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A : Set X} (hA : MeasurableSet A) :
    |(μ A).toReal - (ν A).toReal| ≤ tv μ ν :=
  le_csSup tvSet_bdd ⟨A, hA, rfl⟩

theorem tv_le {c : ℝ} (h : ∀ A, MeasurableSet A → |(μ A).toReal - (ν A).toReal| ≤ c) :
    tv μ ν ≤ c :=
  csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem tv_nonneg : 0 ≤ tv μ ν :=
  Real.sSup_nonneg (by rintro _ ⟨A, -, rfl⟩; exact abs_nonneg _)

theorem tv_self : tv μ μ = 0 :=
  le_antisymm (tv_le fun A _ => by simp) tv_nonneg

theorem tv_comm (μ ν : Measure X) : tv μ ν = tv ν μ := by
  rw [tv_eq, tv_eq]
  congr 1
  ext r
  constructor <;> rintro ⟨A, hA, rfl⟩ <;> exact ⟨A, hA, abs_sub_comm _ _⟩

theorem tv_triangle [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    tv μ ρ ≤ tv μ ν + tv ν ρ :=
  tv_le fun A hA => (abs_sub_le _ _ _).trans (add_le_add (le_tv hA) (le_tv hA))

theorem tv_map_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Y : Type} [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) : tv (μ.map f) (ν.map f) ≤ tv μ ν :=
  tv_le fun A hA => by
    rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
    exact le_tv (hf hA)

/-- Passing to the limit through an intermediate family. -/
theorem tendsto_tv_of {μ ρ : ℕ → Measure X} [∀ n, IsFiniteMeasure (μ n)]
    [∀ n, IsFiniteMeasure (ρ n)] [IsFiniteMeasure ν]
    (h1 : Tendsto (fun n => tv (μ n) (ρ n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => tv (ρ n) ν) atTop (𝓝 0)) :
    Tendsto (fun n => tv (μ n) ν) atTop (𝓝 0) := by
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact squeeze_zero (fun n => tv_nonneg) (fun n => tv_triangle) h3

/-- Mapping by a measurable function preserves variation convergence. -/
theorem tendsto_tv_map {μ : ℕ → Measure X} [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    {Y : Type} [MeasurableSpace Y] {f : X → Y} (hf : Measurable f)
    (h : Tendsto (fun n => tv (μ n) ν) atTop (𝓝 0)) :
    Tendsto (fun n => tv ((μ n).map f) (ν.map f)) atTop (𝓝 0) :=
  squeeze_zero (fun n => tv_nonneg) (fun n => tv_map_le hf) h

end TV

/-! ### Equivalence of laws -/

section Equiv

variable {X : Type} [MeasurableSpace X] {μ ν ρ : Measure X}

theorem equivalent_refl (μ : Measure X) : Equivalent μ μ :=
  ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

theorem equivalent_symm (h : Equivalent μ ν) : Equivalent ν μ := ⟨h.2, h.1⟩

theorem equivalent_trans (h1 : Equivalent μ ν) (h2 : Equivalent ν ρ) : Equivalent μ ρ :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem equivalent_map {Y : Type} [MeasurableSpace Y] {f : X → Y} (hf : Measurable f)
    (h : Equivalent μ ν) : Equivalent (μ.map f) (ν.map f) :=
  ⟨h.1.map hf, h.2.map hf⟩

end Equiv

/-! ### Independent shifts -/

section Shift

variable {E : Type} [MeasurableSpace E] [Add E] [MeasurableAdd₂ E]

/-- The law of `X + Y` for independent `X ∼ ν`, `Y ∼ ρ`. -/
def addLaw (ν ρ : Measure E) : Measure E := (ν.prod ρ).map fun p => p.1 + p.2

theorem addLaw_apply (ν ρ : Measure E) [SFinite ν] [SFinite ρ] {A : Set E}
    (hA : MeasurableSet A) : addLaw ν ρ A = ∫⁻ y, ν ((· + y) ⁻¹' A) ∂ρ := by
  rw [addLaw, Measure.map_apply measurable_add hA, Measure.prod_apply_symm (measurable_add hA)]
  rfl

/-- An independent shift by an a.s. admissible translation keeps the law equivalent. -/
theorem equivalent_addLaw (ν ρ : Measure E) [SFinite ν] [IsProbabilityMeasure ρ]
    (h : ∀ y, Equivalent (ν.map (· + y)) ν) : Equivalent (addLaw ν ρ) ν := by
  have hshift : ∀ y {A : Set E}, MeasurableSet A → ν ((· + y) ⁻¹' A) = (ν.map (· + y)) A :=
    fun y A hA => (Measure.map_apply (measurable_add_const y) hA).symm
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [addLaw_apply ν ρ hA]
    have : ∀ y, ν ((· + y) ⁻¹' A) = 0 := fun y => by
      rw [hshift y hA]
      exact (h y).1 hA0
    simp [this]
  · refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [addLaw_apply ν ρ hA] at hA0
    have hm : Measurable fun y => ν ((· + y) ⁻¹' A) :=
      measurable_measure_prodMk_right (measurable_add hA)
    have hae := (lintegral_eq_zero_iff hm).1 hA0
    obtain ⟨y, hy⟩ := hae.exists
    have hy' : (ν.map (· + y)) A = 0 := by
      rw [← hshift y hA]
      exact hy
    exact (h y).2 hy'

end Shift

/-! ### Addition of distributions -/

section Fields

variable {U : Window}

theorem measurable_fld_iff {α : Type} [MeasurableSpace α] {f : α → Fld U} :
    Measurable f ↔ ∀ φ : Test U, Measurable fun a => f a φ := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap f (MeasurableSpace.comap (fun (h : Fld U) (φ : Test U) => h φ)
    MeasurableSpace.pi) ≤ _ ↔ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le, measurable_pi_iff]
  rfl

theorem measurable_eval (φ : Test U) : Measurable fun h : Fld U => h φ :=
  measurable_fld_iff.1 measurable_id φ

theorem measurableAdd₂_fld : MeasurableAdd₂ (Fld U) where
  measurable_add := measurable_fld_iff.2 fun φ => by
    show Measurable fun p : Fld U × Fld U => (p.1 + p.2) φ
    simp only [ContinuousLinearMap.add_apply]
    exact ((measurable_eval φ).comp measurable_fst).add ((measurable_eval φ).comp measurable_snd)

end Fields

/-! ### Assembly of the two clauses from a common reference law -/

/-- Clause one of 25.2 follows once both laws are equivalent to one reference law on `V`
(the Dirichlet noise of a slightly larger window, pinned in the gauge). -/
theorem clause_one_of {V : Window} {μ ν ρ : Measure (Fld V)}
    (h1 : Equivalent μ ρ) (h2 : Equivalent ν ρ) : Equivalent μ ν :=
  equivalent_trans h1 (equivalent_symm h2)

end IGBlueprint.Lib.N25_2

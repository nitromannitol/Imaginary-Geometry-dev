import IGBlueprint.Lib.N12_1FinTv
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Node 12.1: laws with a common trivial tail

A sequence of maps `s n` which lose information (`Flt`) defines the tail sets `Tl s`: the sets measurable
for every `s n`. `TT s μ ν`: two probability laws agree on the tail sets, with values `0` and `1` only.

* `TT.apply`: it is enough that a set is invariant on a good set of full measure (`x` and `y` are
  equivalent if some `s n` does not separate them);
* `TT.comp`: a law followed by a kernel.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

section Basic

variable {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace W]

/-- Observations which lose information. -/
structure Flt (s : ℕ → X → Z) : Prop where
  meas : ∀ n, Measurable (s n)
  fac : ∀ n m, n ≤ m → ∃ g : Z → Z, Measurable g ∧ ∀ x, s m x = g (s n x)

/-- Two points which some observation does not separate. -/
def Rel (s : ℕ → X → Z) (x y : X) : Prop := ∃ n, s n x = s n y

/-- The tail sets. -/
def Tl (s : ℕ → X → Z) (B : Set X) : Prop := ∀ n, ∃ D, MeasurableSet D ∧ s n ⁻¹' D = B

/-- A common trivial tail. -/
def TT (s : ℕ → X → Z) (μ ν : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    ∀ B, Tl s B → μ B = ν B ∧ (μ B = 0 ∨ μ B = 1)

variable {s : ℕ → X → Z} {s' : ℕ → Y → W}

theorem Flt.eq_of_le (h : Flt s) {n m : ℕ} (hnm : n ≤ m) {x y : X} (he : s n x = s n y) :
    s m x = s m y := by
  obtain ⟨g, -, hg⟩ := h.fac n m hnm
  rw [hg, hg, he]

theorem Rel.symm {x y : X} (h : Rel s x y) : Rel s y x := h.imp fun _ h => Eq.symm h
theorem Rel.refl (x : X) : Rel s x x := ⟨0, rfl⟩
theorem Flt.trans (h : Flt s) {x y z : X} (h1 : Rel s x y) (h2 : Rel s y z) : Rel s x z := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨max n m, (h.eq_of_le (le_max_left _ _) hn).trans (h.eq_of_le (le_max_right _ _) hm)⟩

theorem Tl.measurable (h : Flt s) {B : Set X} (hB : Tl s B) : MeasurableSet B := by
  obtain ⟨D, hD, rfl⟩ := hB 0
  exact h.meas 0 hD

theorem Tl.inv {B : Set X} (hB : Tl s B) {x y : X} (h : Rel s x y) : x ∈ B ↔ y ∈ B := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨D, -, rfl⟩ := hB n
  simp only [mem_preimage, hn]

theorem Tl.compl {B : Set X} (hB : Tl s B) : Tl s Bᶜ := fun n => by
  obtain ⟨D, hD, h⟩ := hB n
  exact ⟨Dᶜ, hD.compl, by rw [preimage_compl, h]⟩

/-- The set of points which are infinitely often in given sets is a tail set. -/
theorem tl_limsup (h : Flt s) {D : ℕ → Set Z} (hD : ∀ n, MeasurableSet (D n)) :
    Tl s {x | ∃ᶠ n in atTop, s n x ∈ D n} := by
  intro N
  choose g hg hge using h.fac N
  refine ⟨{z | ∀ M : ℕ, ∃ n, ∃ hn : N ≤ n, M ≤ n ∧ g n hn z ∈ D n}, ?_, ?_⟩
  · refine measurableSet_setOfPred.2 (Measurable.forall fun M => Measurable.exists fun n => ?_)
    by_cases hn : N ≤ n
    · have h1 : Measurable fun z => g n hn z ∈ D n := measurableSet_setOfPred.1 (hg n hn (hD n))
      simpa [hn] using measurable_const.and h1
    · simpa [hn] using measurable_const
  · ext x
    simp only [mem_preimage, mem_ofPred_eq, frequently_atTop, ← hge]
    constructor
    · intro h M
      obtain ⟨n, -, h1, h2⟩ := h M
      exact ⟨n, h1, h2⟩
    · intro h M
      obtain ⟨n, h1, h2⟩ := h (max N M)
      exact ⟨n, (le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

/-- **Reading an invariant set.** -/
theorem exists_tl [StandardBorelSpace X] [StandardBorelSpace Z] (h : Flt s) {S A : Set X}
    (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hi : ∀ x ∈ S, ∀ y ∈ S, Rel s x y → (x ∈ A ↔ y ∈ A)) :
    ∃ B, Tl s B ∧ ∀ x ∈ S, x ∈ B ↔ x ∈ A := by
  let := upgradeStandardBorel Z
  have key : ∀ n, ∃ D : Set Z, MeasurableSet D ∧ s n '' (S ∩ A) ⊆ D ∧ Disjoint (s n '' (S \ A)) D := by
    intro n
    have h1 : AnalyticSet (s n '' (S ∩ A)) := (hS.inter hA).analyticSet_image (h.meas n)
    have h2 : AnalyticSet (s n '' (S \ A)) := (hS.diff hA).analyticSet_image (h.meas n)
    have h3 : Disjoint (s n '' (S ∩ A)) (s n '' (S \ A)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      exact hy.2 ((hi x hx.1 y hy.1 ⟨n, he.symm⟩).1 hx.2)
    obtain ⟨D, h4, h5, h6⟩ := h1.measurablySeparable h2 h3
    exact ⟨D, h6, h4, h5⟩
  choose D hD h1 h2 using key
  refine ⟨_, tl_limsup h hD, fun x hx => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
  · by_contra hn
    obtain ⟨n, hn'⟩ := h3.exists
    exact Set.disjoint_left.1 (h2 n) ⟨x, ⟨hx, hn⟩, rfl⟩ hn'
  · exact Frequently.of_forall fun n => h1 n ⟨x, ⟨hx, h3⟩, rfl⟩

variable [StandardBorelSpace X] [StandardBorelSpace Z]

theorem TT.apply (h : Flt s) {μ ν : Measure X} (ht : TT s μ ν) {S B : Set X}
    (hB : NullMeasurableSet B (μ + ν)) (hS : ∀ᵐ x ∂(μ + ν), x ∈ S)
    (hi : ∀ x ∈ S, ∀ y ∈ S, Rel s x y → (x ∈ B ↔ y ∈ B)) :
    μ B = ν B ∧ (μ B = 0 ∨ μ B = 1) := by
  obtain ⟨B₀, hB₀, he⟩ := hB
  have h1 : ∀ᵐ x ∂(μ + ν), x ∈ S ∧ (x ∈ B ↔ x ∈ B₀) := by
    filter_upwards [hS, he] with x h2 h3 using ⟨h2, by simpa using h3⟩
  obtain ⟨S₁, h2, h3, h4⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have h5 : ∀ x ∈ S₁ᶜ, x ∈ S ∧ (x ∈ B ↔ x ∈ B₀) := fun x hx => by
    by_contra hn
    exact hx (h2 hn)
  obtain ⟨T, hT, hTe⟩ := exists_tl h (S := S₁ᶜ) (A := B₀) h3.compl hB₀ fun x hx y hy hr => by
    rw [← (h5 x hx).2, ← (h5 y hy).2]
    exact hi x (h5 x hx).1 y (h5 y hy).1 hr
  have h6 : ∀ᵐ x ∂(μ + ν), x ∈ B ↔ x ∈ T := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with x hx
    rw [hTe x hx, (h5 x hx).2]
  rw [ae_add_measure_iff] at h6
  have e1 : μ B = μ T := measure_congr (Filter.eventuallyEqSet_iff.2 h6.1)
  have e2 : ν B = ν T := measure_congr (Filter.eventuallyEqSet_iff.2 h6.2)
  rw [e1, e2]
  exact ht.2.2 T hT

theorem TT.symm {μ ν : Measure X} (ht : TT s μ ν) : TT s ν μ :=
  ⟨ht.2.1, ht.1, fun B hB => by
    obtain ⟨h1, h2⟩ := ht.2.2 B hB
    exact ⟨h1.symm, by rwa [← h1]⟩⟩

/-- Zero sets are enough. -/
theorem TT.of_null (h : Flt s) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h01 : ∀ B, Tl s B → μ B = 0 ∨ μ B = 1) (h0 : ∀ B, Tl s B → μ B = 0 → ν B = 0) : TT s μ ν := by
  refine ⟨inferInstance, inferInstance, fun B hB => ⟨?_, h01 B hB⟩⟩
  have hm := hB.measurable h
  rcases h01 B hB with h1 | h1
  · rw [h1, h0 B hB h1]
  · have h2 : μ Bᶜ = 0 := by rw [prob_compl_eq_zero_iff hm]; exact h1
    have h3 := h0 _ hB.compl h2
    rw [h1, (prob_compl_eq_zero_iff hm).1 h3]

/-- The image of a common trivial tail. -/
theorem TT.map [StandardBorelSpace Y] [StandardBorelSpace W] (h : Flt s) (h' : Flt s') {μ ν : Measure X}
    (ht : TT s μ ν) {f : X → Y} (hf : AEMeasurable f μ) (hf' : AEMeasurable f ν) {S : Set X}
    (hS : ∀ᵐ x ∂(μ + ν), x ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, Rel s x y → Rel s' (f x) (f y)) :
    TT s' (μ.map f) (ν.map f) := by
  have := ht.1
  have := ht.2.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf).2 ht.1, (Measure.isProbabilityMeasure_map_iff hf').2 ht.2.1,
    fun B hB => ?_⟩
  have hBm := hB.measurable h'
  rw [Measure.map_apply_of_aemeasurable hf hBm, Measure.map_apply_of_aemeasurable hf' hBm]
  exact ht.apply h ((hf.add_measure hf').nullMeasurableSet_preimage hBm) hS
    fun x hx y hy hr => hB.inv (hi x hx y hy hr)

end Basic

end IGBlueprint.Lib.N12_1Fin

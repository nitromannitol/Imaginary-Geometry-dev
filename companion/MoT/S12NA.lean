import Mathlib

/-!
# 12.N, part A: Fubini for a random measure and an independent random set

`Loc U m`: the measure `m` lives on the open set `U` and is finite on the compact subsets of `U` (so it is σ-finite).
`null_of_points`: if each fixed point is almost surely not in the random set, then the random set is almost surely a null set of `m`.
`measurableSet_null`: the event "the random set is a null set of the random measure" is measurable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S12N

variable {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

/-- The measure lives on `U` and is finite on compact subsets of `U`. -/
def Loc (U : Set X) (m : Measure X) : Prop := m Uᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ U → m K < ⊤

theorem exhaust {U : Set X} (hU : IsOpen U) : ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧ ⋃ n, K n = U := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hU.exists_iUnion_isClosed
  refine ⟨fun n => F n ∩ compactCovering X n, fun n => (isCompact_compactCovering X n).inter_left (h1 n),
    fun n => inter_subset_left.trans (h2 n), subset_antisymm (iUnion_subset fun n => inter_subset_left.trans (h2 n)) fun x hx => ?_⟩
  rw [← h3] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_compactCovering X).symm ▸ mem_univ x : x ∈ ⋃ n, compactCovering X n)
  exact mem_iUnion.2 ⟨max i j, h4 (le_max_left i j) hi, compactCovering_subset X (le_max_right i j) hj⟩

/-- A set is null as soon as its parts in the compact sets of an exhaustion are. -/
theorem null_iff {U : Set X} {K : ℕ → Set X} (hK : ∀ n, IsCompact (K n)) (hKU : ⋃ n, K n = U) {m : Measure X} (h : Loc U m) (S : Set X) :
    m S = 0 ↔ ∀ n, m.restrict (K n) S = 0 := by
  constructor
  · exact fun h0 n => Measure.absolutelyContinuous_of_le Measure.restrict_le_self h0
  · intro h0
    refine measure_mono_null (t := Uᶜ ∪ ⋃ n, S ∩ K n) (fun x hx => ?_) (measure_union_null h.1 (measure_iUnion_null fun n => ?_))
    · by_cases hxU : x ∈ U
      · rw [← hKU] at hxU
        obtain ⟨n, hn⟩ := mem_iUnion.1 hxU
        exact Or.inr (mem_iUnion.2 ⟨n, hx, hn⟩)
      · exact Or.inl hxU
    · rw [← Measure.restrict_apply' (hK n).measurableSet]; exact h0 n

/-- **Fubini**, one measure: if almost every point is almost surely not in the random set, the set is almost surely null. -/
theorem null_of_points {U : Set X} (hU : IsOpen U) {m : Measure X} (h : Loc U m) {ν : Measure B} [SFinite ν] {S : Set (X × B)}
    (hS : MeasurableSet S) (hp : ∀ x ∈ U, ∀ᵐ b ∂ν, (x, b) ∉ S) : ∀ᵐ b ∂ν, m {x | (x, b) ∈ S} = 0 := by
  obtain ⟨K, hK, hKU, hKe⟩ := exhaust hU
  have h1 : ∀ n, ∀ᵐ b ∂ν, m.restrict (K n) {x | (x, b) ∈ S} = 0 := fun n => by
    have : IsFiniteMeasure (m.restrict (K n)) := ⟨by rw [Measure.restrict_apply_univ]; exact h.2 _ (hK n) (hKU n)⟩
    have h2 : ∀ᵐ x ∂m.restrict (K n), ∀ᵐ b ∂ν, (x, b) ∉ S :=
      (ae_restrict_iff' (hK n).measurableSet).2 (Eventually.of_forall fun x hx => hp x (hKU n hx))
    have h3 := (Measure.ae_ae_comm (p := fun (x : X) (b : B) => (x, b) ∉ S) hS.compl).1 h2
    filter_upwards [h3] with b hb
    exact measure_eq_zero_iff_ae_notMem.2 hb
  filter_upwards [ae_all_iff.2 h1] with b hb using (null_iff hK hKe h _).2 hb

/-- **The event that the random set is null is measurable**, for a measurable family of measures which are finite on compacts. -/
theorem measurableSet_null {U : Set X} (hU : IsOpen U) {m : A → Measure X} (hm : Measurable m) (h : ∀ a, Loc U (m a)) {S : Set (X × B)}
    (hS : MeasurableSet S) : MeasurableSet {p : A × B | m p.1 {x | (x, p.2) ∈ S} = 0} := by
  obtain ⟨K, hK, hKU, hKe⟩ := exhaust hU
  have e : {p : A × B | m p.1 {x | (x, p.2) ∈ S} = 0} = ⋂ n, {p | (m p.1).restrict (K n) {x | (x, p.2) ∈ S} = 0} := by
    ext p; simp only [mem_iInter, mem_ofPred_eq]; exact null_iff hK hKe (h p.1) _
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  have hKm := (hK n).measurableSet
  have hcoe : ∀ s, MeasurableSet s → Measurable fun a => m a s := fun s hs => (Measure.measurable_coe hs).comp hm
  let κ : Kernel A X := ⟨fun a => (1 + m a (K n))⁻¹ • (m a).restrict (K n), Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    exact ((hcoe _ hKm).const_add 1).inv.mul (hcoe _ (hs.inter hKm))⟩
  have hκ : ∀ a s, κ a s = (1 + m a (K n))⁻¹ * (m a).restrict (K n) s := fun a s => rfl
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun a => by
    rw [hκ, Measure.restrict_apply_univ]
    refine (mul_le_mul_right (le_add_self : m a (K n) ≤ 1 + m a (K n)) _).trans (ENNReal.inv_mul_le_one _)⟩⟩
  have hf : Measurable fun p : A × B => (κ.comap Prod.fst measurable_fst : Kernel (A × B) X) p {x | (x, p.2) ∈ S} := by
    have hT : MeasurableSet {q : (A × B) × X | (q.2, q.1.2) ∈ S} :=
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) hS
    exact Kernel.measurable_kernel_prodMk_left hT
  convert hf (measurableSet_singleton 0) using 1
  ext p
  have h0 : (1 + m p.1 (K n))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ((h p.1).2 _ (hK n) (hKU n)).ne⟩)
  show _ ↔ κ p.1 {x | (x, p.2) ∈ S} = 0
  rw [hκ, mul_eq_zero]
  exact ⟨Or.inr, fun h => h.resolve_left h0⟩

end MoT.S12N

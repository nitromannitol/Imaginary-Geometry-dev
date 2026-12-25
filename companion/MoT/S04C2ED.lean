import MoT.S04J0B
import MoT.S04C2EB

/-!
# The Poisson collection: different labels, finitely many up to a label

`ae_nice`: for a Poisson collection with labels of intensity `ds` and marks of intensity `ν`, `ν(A) < ∞`, almost surely `Nice r A`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Sk04
open scoped NNReal ENNReal Classical

namespace MoT.S04C2E

variable {A : Set HField}

/-! ## The Poisson collection -/

theorem pointMeasure_encard {X : Type} [MeasurableSpace X] (r : ℕ → Option X) {B : Set X} (hB : MeasurableSet B) :
    pointMeasure r B = ({n | ∃ x ∈ B, r n = some x}.encard : ℝ≥0∞) := by
  rw [S04J0.pointMeasure_apply _ hB, ← ENNReal.tsum_set_one, tsum_subtype {n | ∃ x ∈ B, r n = some x} fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun n => ?_
  cases h : r n with
  | none => simp [Set.indicator, h]
  | some x => by_cases hx : x ∈ B <;> simp [Set.indicator, h, hx]

theorem finite_of_ne_top {X : Type} [MeasurableSpace X] {r : ℕ → Option X} {B : Set X} (hB : MeasurableSet B) (h : pointMeasure r B ≠ ⊤) :
    {n | ∃ x ∈ B, r n = some x}.Finite := by
  rw [pointMeasure_encard r hB] at h
  exact encard_ne_top_iff.1 fun h' => h (by rw [h']; rfl)

theorem ae_finite_count {X : Type} [MeasurableSpace X] [Inhabited X] (μ : Measure X) [SigmaFinite μ] {B : Set X} (hB : MeasurableSet B) (h : μ B ≠ ⊤) :
    ∀ᵐ r ∂poissonSeq μ, {n | ∃ x ∈ B, r n = some x}.Finite := by
  filter_upwards [POIA.ae_natCast (S04J0.isPoisson_poissonSeq μ) hB h] with r ⟨k, hk⟩
  exact finite_of_ne_top hB (by rw [hk]; exact ENNReal.natCast_ne_top k)

/-- The entries with mark in `A` and label at most `t`. -/
def upto (r : RawChain HField) (A : Set HField) (t : ℝ) : Set ℕ := {n | ∃ x ∈ Iic t ×ˢ A, r n = some x}

theorem mem_upto {r : RawChain HField} {t : ℝ} {n : ℕ} : n ∈ upto r A t ↔ n ∈ ent r A ∧ lab r n ≤ t := by
  constructor
  · rintro ⟨x, hx, h⟩
    rw [(lab_field h).1, ent, mem_ofPred_eq, (lab_field h).2, h]; exact ⟨⟨rfl, hx.2⟩, hx.1⟩
  · rintro ⟨h1, h2⟩; exact ⟨(lab r n, fieldAt r n), ⟨h2, h1.2⟩, some_eq h1.1⟩

theorem nice_of {r : RawChain HField} (h1 : ∀ n m, (r n).isSome → (r m).isSome → lab r n = lab r m → n = m) (h2 : ∀ k : ℕ, (upto r A k).Finite) : Nice r A := by
  refine ⟨fun i hi j hj h => h1 i j hi.1 hj.1 h, fun i _ => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (lab r i)
  exact (h2 k).subset fun j hj => mem_upto.2 ⟨⟨hj.1, hj.2.1⟩, hj.2.2.le.trans hk⟩

/-- The intensity of the labelled collection. -/
abbrev inten (ν : Measure HField) : Measure (ℝ × HField) := (volume.restrict (Ioi (0 : ℝ))).prod ν

theorem inten_upto (ν : Measure HField) [SigmaFinite ν] (A : Set HField) (t : ℝ) : inten ν (Iic t ×ˢ A) = ENNReal.ofReal t * ν A := by
  rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc, sub_zero]

theorem ae_lab_inj (ν : Measure HField) [SigmaFinite ν] :
    ∀ᵐ r ∂poissonSeq (inten ν), ∀ n m, (r n).isSome → (r m).isSome → lab r n = lab r m → n = m := by
  filter_upwards [S04J0.ae_labels_ne ν] with r hr n m hn hm h
  exact hr n m _ _ _ (some_eq hn) (by rw [h]; exact some_eq hm)

theorem ae_nice (ν : Measure HField) [SigmaFinite ν] (hA : MeasurableSet A) (h : ν A ≠ ⊤) : ∀ᵐ r ∂poissonSeq (inten ν), Nice r A := by
  have h1 : ∀ᵐ r ∂poissonSeq (inten ν), ∀ k : ℕ, (upto r A k).Finite := ae_all_iff.2 fun k =>
    ae_finite_count (inten ν) (measurableSet_Iic.prod hA) (by rw [inten_upto ν A k]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h)
  filter_upwards [ae_lab_inj ν, h1] with r h1 h2 using nice_of h1 h2

end MoT.S04C2E

import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_SelectRecord

/-! Node 27.1, piece 13a: a set given by a Borel graph has a Borel version under a finite measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric PiNat
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Versions

/-- A measurable subset of a product is pulled back from a countably coded first coordinate. -/
theorem code_of_measurableSet {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {B : Set (X × Y)} (hB : MeasurableSet B) :
    ∃ f : X → (ℕ → Bool), Measurable f ∧ ∃ B' : Set ((ℕ → Bool) × Y), MeasurableSet B' ∧
      B = Prod.map f id ⁻¹' B' := by
  let good : Set (X × Y) → Prop := fun B => ∃ f : X → (ℕ → Bool), Measurable f ∧
    ∃ B' : Set ((ℕ → Bool) × Y), MeasurableSet B' ∧ B = Prod.map f id ⁻¹' B'
  have hempty : good ∅ :=
    ⟨fun _ _ => false, measurable_const, ∅, MeasurableSet.empty, rfl⟩
  have hcompl : ∀ s, good s → good sᶜ := by
    rintro _ ⟨f, hf, B', hB', rfl⟩
    exact ⟨f, hf, B'ᶜ, hB'.compl, rfl⟩
  have hUnion : ∀ s : ℕ → Set (X × Y), (∀ n, good (s n)) → good (⋃ n, s n) := by
    intro s hs
    choose f hf B' hB' he using hs
    set F : X → (ℕ → Bool) := fun x k => f k.unpair.1 x k.unpair.2 with hF
    have hFm : Measurable F := by
      refine Measurable.of_eval fun k => ?_
      exact (measurable_pi_apply _).comp (hf _)
    set prj : ℕ → (ℕ → Bool) × Y → (ℕ → Bool) × Y :=
      fun n p => (fun m => p.1 (Nat.pair n m), p.2) with hprj
    have hprjm : ∀ n, Measurable (prj n) := fun n =>
      (Measurable.of_eval fun m => (measurable_pi_apply _).comp measurable_fst).prodMk
        measurable_snd
    refine ⟨F, hFm, ⋃ n, prj n ⁻¹' B' n,
      MeasurableSet.iUnion fun n => hprjm n (hB' n), ?_⟩
    rw [preimage_iUnion]
    refine iUnion_congr fun n => ?_
    rw [he n]
    ext p
    have e : (fun m => F p.1 (Nat.pair n m)) = f n p.1 := by
      funext m
      simp [hF, Nat.unpair_pair]
    show (f n p.1, p.2) ∈ B' n ↔ (fun m => F p.1 (Nat.pair n m), p.2) ∈ B' n
    rw [e]
  let m : MeasurableSpace (X × Y) :=
    { MeasurableSet' := good
      measurableSet_empty := hempty
      measurableSet_compl := hcompl
      measurableSet_iUnion := hUnion }
  have h1 : MeasurableSpace.comap Prod.fst ‹MeasurableSpace X› ≤ m := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨fun x _ => decide (x ∈ A), Measurable.of_eval fun _ => ?_,
      {p | p.1 0 = true}, ?_, ?_⟩
    · refine measurable_to_countable' fun b => ?_
      cases b
      · have e : (fun x => decide (x ∈ A)) ⁻¹' {false} = Aᶜ := by
          ext x; simp
        rw [e]; exact hA.compl
      · have e : (fun x => decide (x ∈ A)) ⁻¹' {true} = A := by
          ext x; simp
        rw [e]; exact hA
    · exact (show Measurable fun p : (ℕ → Bool) × Y => p.1 0 from
        (measurable_pi_apply 0).comp measurable_fst) (measurableSet_singleton true)
    · ext p
      show p.1 ∈ A ↔ decide (p.1 ∈ A) = true
      simp
  have h2 : MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y› ≤ m := by
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨fun _ _ => false, measurable_const, Prod.snd ⁻¹' C, measurable_snd hC, rfl⟩
  exact (sup_le h1 h2 : Prod.instMeasurableSpace ≤ m) B hB

-- 13a
theorem version {X : Type} [MeasurableSpace X] {p : X → Prop}
    (hp : exhibits p) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ S : Set X, MeasurableSet S ∧ ∀ᵐ x ∂μ, x ∈ S ↔ p x := by
  obtain ⟨B, hB, hpB⟩ := hp
  obtain ⟨f, hf, B', hB', rfl⟩ := code_of_measurableSet hB
  obtain ⟨g, hg, hae⟩ := SelectRecord (μ := μ.map f) hB'
  refine ⟨f ⁻¹' {y | (y, g y) ∈ B'}, hf (measurable_id.prodMk hg hB'), ?_⟩
  filter_upwards [ae_of_ae_map hf.aemeasurable hae] with x hx
  rw [hpB x]
  exact ⟨fun h => ⟨g (f x), h⟩, fun ⟨u, hu⟩ => hx ⟨u, hu⟩⟩

end Versions
end Items
end IGBlueprint.Lib.N27_1.Q025

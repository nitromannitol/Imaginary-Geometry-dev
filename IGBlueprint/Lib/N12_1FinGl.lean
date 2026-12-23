import IGBlueprint.Lib.N12_1FinJ

/-!
# Node 12.1: a common trivial tail gives the conclusion of the node

`gl_of_tt`: if two laws have a common trivial tail and the tail relation makes the observations equal
from some height on, then the germ clause and the total variation limit hold.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint

/-- Measurable sets which respect a relation. -/
@[instance_reducible] def invS (X : Type) [MeasurableSpace X] (r : X → X → Prop) : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet A ∧ ∀ x y, r x y → (x ∈ A ↔ y ∈ A)
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl A h := ⟨h.1.compl, fun x y hr => not_congr (h.2 x y hr)⟩
  measurableSet_iUnion f h := ⟨MeasurableSet.iUnion fun i => (h i).1, fun x y hr => by
    simp only [mem_iUnion]
    exact exists_congr fun i => (h i).2 x y hr⟩

variable {X X' Z : Type} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Z]
  [StandardBorelSpace X] [StandardBorelSpace Z] {s : ℕ → X → Z}

theorem gl_of_tt (h : Flt s) {P Q : Measure X} (ht : TT s P Q) {Y : ℝ → Type}
    [∀ h, MeasurableSpace (Y h)] {e : X → X'} (he : Measurable e) {obs : ∀ h, X' → Y h}
    (hm : ∀ h, Measurable (obs h))
    (hmono : ∀ h h' : ℝ, 0 < h → h ≤ h' → ∀ x y, obs h x = obs h y → obs h' x = obs h' y)
    {S : Set X} (hS : ∀ᵐ x ∂(P + Q), x ∈ S)
    (hi : ∀ x ∈ S, ∀ y ∈ S, Rel s x y → ∃ H : ℝ, 0 < H ∧ obs H (e x) = obs H (e y)) :
    GermAndLimit (P.map e) (Q.map e) obs := by
  have hP := ht.1
  have hQ := ht.2.1
  have hP' : IsProbabilityMeasure (P.map e) := Measure.isProbabilityMeasure_map_iff he.aemeasurable |>.2 hP
  have hQ' : IsProbabilityMeasure (Q.map e) := Measure.isProbabilityMeasure_map_iff he.aemeasurable |>.2 hQ
  -- invariant sets
  have key : ∀ A : Set X', MeasurableSet A →
      (∀ x y, (∃ H : ℝ, 0 < H ∧ obs H x = obs H y) → (x ∈ A ↔ y ∈ A)) →
      P.map e A = Q.map e A ∧ (P.map e A = 0 ∨ P.map e A = 1) := by
    intro A hA hinv
    rw [Measure.map_apply he hA, Measure.map_apply he hA]
    exact ht.apply h (he hA).nullMeasurableSet hS fun x hx y hy hr => hinv _ _ (hi x hx y hy hr)
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  refine ⟨hP', hQ', fun A hA => ?_, ?_⟩
  · have h1 : ∀ n : ℕ, ∃ B, MeasurableSet[observed (obs (n + 1))] B ∧
        ∀ᵐ x ∂(P.map e + Q.map e), x ∈ A ↔ x ∈ B := fun n => hA _ (pos n)
    choose B hB hAB using h1
    have hBm : ∀ n, MeasurableSet (B n) := fun n => (hm _).comap_le _ (hB n)
    set T : Set X' := {x | ∃ᶠ n in atTop, x ∈ B n} with hT
    have hTm : MeasurableSet T := by
      have : T = limsup B atTop := by
        ext x; rw [mem_limsup_iff_frequently_mem]; rfl
      rw [this]
      exact MeasurableSet.measurableSet_limsup hBm
    have hAT : ∀ᵐ x ∂(P.map e + Q.map e), x ∈ A ↔ x ∈ T := by
      filter_upwards [ae_all_iff.2 hAB] with x hx
      refine ⟨fun h2 => Frequently.of_forall fun n => (hx n).1 h2, fun h2 => ?_⟩
      obtain ⟨n, hn⟩ := h2.exists
      exact (hx n).2 hn
    rw [ae_add_measure_iff] at hAT
    have e1 := measure_congr (Filter.eventuallyEqSet_iff.2 hAT.1)
    have e2 := measure_congr (Filter.eventuallyEqSet_iff.2 hAT.2)
    unfold ZeroOne
    rw [e1, e2]
    refine key T hTm fun x y hxy => ?_
    obtain ⟨H, hH, hxy⟩ := hxy
    obtain ⟨N, hN⟩ := exists_nat_ge H
    refine frequently_congr ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨D, -, hD⟩ := hB n
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [← hD]
    simp only [mem_preimage, hmono H (n + 1) hH (by linarith) x y hxy]
  · -- total variation
    let m : ℕ → MeasurableSpace X' := fun n => invS X' fun x y => obs ((n : ℝ) + 1) x = obs ((n : ℝ) + 1) y
    have hle : ∀ n, m n ≤ (inferInstance : MeasurableSpace X') := fun n A hA => hA.1
    have hanti : Antitone m := fun a b hab A hA => ⟨hA.1, fun x y hxy => hA.2 x y (by
      refine hmono _ _ (pos a) ?_ x y hxy
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith)⟩
    have hAll : ∀ A, MeasurableSet[⨅ n, m n] A → P.map e A = Q.map e A := by
      intro A hA
      have h1 : ∀ n, MeasurableSet[m n] A := fun n => (iInf_le m n) A hA
      refine (key A (h1 0).1 fun x y hxy => ?_).1
      obtain ⟨H, hH, hxy⟩ := hxy
      obtain ⟨N, hN⟩ := exists_nat_ge H
      exact (h1 N).2 x y (hmono H _ hH (by linarith) x y hxy)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := tv_small hle hanti hAll (half_pos hε)
    refine ⟨n + 1, fun h' hh' => ?_⟩
    have hb : ∀ r ∈ {r | ∃ A, MeasurableSet A ∧ r = |(((P.map e).map (obs h')) A).toReal -
        (((Q.map e).map (obs h')) A).toReal|}, r ≤ ε / 2 := by
      rintro _ ⟨A, hA, rfl⟩
      rw [Measure.map_apply (hm h') hA, Measure.map_apply (hm h') hA]
      refine hn _ ⟨hm h' hA, fun x y hxy => ?_⟩
      simp only [mem_preimage, hmono _ _ (pos n) hh' x y hxy]
    have h1 : tv ((P.map e).map (obs h')) ((Q.map e).map (obs h')) ≤ ε / 2 :=
      csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ hb
    have h2 : 0 ≤ tv ((P.map e).map (obs h')) ((Q.map e).map (obs h')) :=
      Real.sSup_nonneg (by rintro _ ⟨A, -, rfl⟩; exact abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
    linarith

end IGBlueprint.Lib.N12_1Fin

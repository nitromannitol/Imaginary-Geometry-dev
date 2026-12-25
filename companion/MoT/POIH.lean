import MoT.POIHH

/-!
# Counting processes with stationary independent increments are Poisson

No Lévy theory.

* `counting_poisson`: a vector of counting processes with stationary independent increments, unit jumps, never two at once, consists of
  independent Poisson processes.
* `isPoisson_of_increments`: the consequence for random point sets on `(0,∞) × S`, stated with `Lev.IsPoisson`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.POIH

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Counts are Poisson** (text §2, "Its coordinates are then independent ... requires no a priori bound on the expected count").
`C` has values in `ℕ^ι`, starts at `0`, is nondecreasing and right continuous, has stationary independent increments; every jump is a
unit jump of one coordinate (`unit`: the sum of the jumps of all coordinates at one time is at most `1`). Then the coordinates are
independent Poisson processes of some rates `l i`. -/
theorem counting_poisson {ι : Type*} [Fintype ι] {C : ℝ≥0 → Ω → ι → ℕ}
    (zero : ∀ᵐ ω ∂P, C 0 ω = 0) (mono : ∀ᵐ ω ∂P, Monotone (path C ω))
    (rcont : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (path C ω) (Ici t) t)
    (stat : ∀ s t, s ≤ t → IdentDistrib (fun ω => C t ω - C s ω) (C (t - s)) P P)
    (indep : HasIndepIncrements C P)
    (unit : ∀ᵐ ω ∂P, ∀ t, ∑ i, jump (path C ω) t i ≤ 1) :
    ∃ l : ι → ℝ≥0,
      (∀ i s t, s ≤ t → HasLaw (fun ω => C t ω i - C s ω i) (poissonMeasure (l i * (t - s))) P) ∧
      (∀ i, HasIndepIncrements (fun t ω => C t ω i) P) ∧
      iIndepFun (fun i ω => path (fun t ω => C t ω i) ω) P := by
  have small : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ δ > 0, ∀ s t, s ≤ t → t ≤ T → (t : ℝ) - s < δ → ∑ i, (C t ω i - C s ω i) ≤ 1 := by
    filter_upwards [mono, rcont, unit] with ω h1 h2 h3 T using small_cells h1 h2 h3 T
  have hC : ∀ t, AEMeasurable (C t) P := fun t => by simpa using (stat 0 t zero_le).aemeasurable_snd
  obtain ⟨l, hl⟩ := increments_isPC zero mono stat indep small
  refine ⟨l, fun i s t hst => ?_, fun i => ?_, indep_paths hC zero mono indep hl⟩
  · have h1 : ∀ i, AEMeasurable (fun ω => C t ω i - C s ω i) P := fun i =>
      (Measurable.of_discrete (f := fun x : ℕ × ℕ => x.1 - x.2)).comp_aemeasurable (((hC t).eval i).prodMk ((hC s).eval i))
    exact hasLaw_nat (h1 i)
      ((hl s t hst).hasLaw (fun i => (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp_aemeasurable (h1 i)) i)
  · intro m t ht
    exact (indep m t ht).comp (fun _ x => x i) fun _ => measurable_pi_apply i

/-- **Random point sets with stationary independent increments are Poisson** (text §2, end of the proof of Lemma 2.2).
`N` is almost surely the counting measure of a point set on `(0,∞) × S` with distinct labels, that is, of the graph of a map `m` on a
set `J` of labels. For some measurable `B j ↑ S` the counts in `(0,t] × B j` are finite. For finitely many disjoint measurable sets
`A i` in one `B j` the vector of counts has stationary (`stat`) and independent (`indep`) increments; measurability of the counts is
contained in `stat`. Then `N` is Poisson with intensity `dt ⊗ n`, where `n A` is the mean count in `(0,1] × A`, finite on each `B j`. -/
theorem isPoisson_of_increments {S : Type*} [MeasurableSpace S] {N : Ω → Measure (ℝ≥0 × S)} {B : ℕ → Set S}
    (hB : ∀ j, MeasurableSet (B j)) (hBm : Monotone B) (hBu : ⋃ j, B j = univ)
    (pts : ∀ᵐ ω ∂P, ∃ (J : Set ℝ≥0) (m : ℝ≥0 → S), 0 ∉ J ∧ N ω = markMeasure J m)
    (fin : ∀ (t : ℝ≥0) (j : ℕ), ∀ᵐ ω ∂P, N ω (Ioc 0 t ×ˢ B j) ≠ ⊤)
    (stat : ∀ (j r : ℕ) (A : Fin r → Set S), (∀ i, MeasurableSet (A i)) → (∀ i, A i ⊆ B j) →
      Pairwise (Function.onFun Disjoint A) → ∀ s t, s ≤ t →
        IdentDistrib (fun ω i => N ω (Ioc s t ×ˢ A i)) (fun ω i => N ω (Ioc 0 (t - s) ×ˢ A i)) P P)
    (indep : ∀ (j r : ℕ) (A : Fin r → Set S), (∀ i, MeasurableSet (A i)) → (∀ i, A i ⊆ B j) →
      Pairwise (Function.onFun Disjoint A) → ∀ u : ℕ → ℝ≥0, Monotone u →
        iIndepFun (fun (k : ℕ) ω i => N ω (Ioc (u k) (u (k + 1)) ×ˢ A i)) P) :
    ∃ n : Measure S, SigmaFinite n ∧ (∀ j, n (B j) < ⊤) ∧
      (∀ A, MeasurableSet A → n A = ∫⁻ ω, N ω (Ioc 0 1 ×ˢ A) ∂P) ∧ IsPoisson N (leb.prod n) P := by
  have H : Hyp N B P := ⟨hB, hBm, hBu, pts, fin, stat, indep⟩
  obtain ⟨n, hn⟩ := H.exists_rate
  exact ⟨n, H.rate_sigmaFinite hn, H.rate_fin hn, hn, H.isPoisson hn⟩

end MoT.POIH

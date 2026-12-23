import IGBlueprint.Laws
import IGBlueprint.Lib.N14_1Given
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Posterior

/-!
# Node 13.4: two-sided stationary Markov chains

`two_sided`: a Markov kernel with an invariant law on a standard space has a two-sided chain whose law is invariant under
shifts and for which the next state has the given kernel conditionally on the whole past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

variable {E A : Type}

/-- A new first element of a sequence. -/
def cs (a : A) (u : ℕ → A) : ℕ → A
  | 0 => a
  | n + 1 => u n

/-- The states produced from noises. -/
def runs (φ : E → A → E) (x : E) (u : ℕ → A) : ℕ → E
  | 0 => φ x (u 0)
  | n + 1 => φ (runs φ x u n) (u (n + 1))

theorem runs_cs (φ : E → A → E) (x : E) (a : A) (u : ℕ → A) :
    runs φ x (cs a u) = cs (φ x a) (runs φ (φ x a) u) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    show φ (runs φ x (cs a u) n) (u n) = runs φ (φ x a) u n
    rw [ih]
    cases n <;> rfl

/-- A present state, the states after it and the states before it. -/
def gl (x : E) (f b : ℕ → E) : ℤ → E
  | .ofNat 0 => x
  | .ofNat (n + 1) => f n
  | .negSucc n => b n

theorem gl_shift (x y : E) (f b : ℕ → E) : (fun i : ℤ => gl x (cs y f) b (i + 1)) = gl y f (cs x b) := by
  funext i
  match i with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) => rfl
  | .negSucc 0 => rfl
  | .negSucc (n + 1) => rfl

variable [MeasurableSpace E] [MeasurableSpace A]

theorem measurable_cs : Measurable fun x : A × (ℕ → A) => cs x.1 x.2 :=
  measurable_pi_iff.2 fun n => match n with
    | 0 => measurable_fst
    | n + 1 => (measurable_pi_apply n).comp measurable_snd

theorem measurable_runs {φ : E → A → E} (hφ : Measurable (Function.uncurry φ)) :
    Measurable fun x : E × (ℕ → A) => runs φ x.1 x.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  induction n with
  | zero => exact hφ.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  | succ n ih => exact hφ.comp (ih.prodMk ((measurable_pi_apply (n + 1)).comp measurable_snd))

theorem measurable_gl : Measurable fun x : E × (ℕ → E) × (ℕ → E) => gl x.1 x.2.1 x.2.2 :=
  measurable_pi_iff.2 fun i => match i with
    | .ofNat 0 => measurable_fst
    | .ofNat (n + 1) => (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
    | .negSucc n => (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)

/-- Independent copies of one noise. -/
def noise (m : Measure A) [IsProbabilityMeasure m] : Measure (ℕ → A) := Measure.infinitePi fun _ => m

instance (m : Measure A) [IsProbabilityMeasure m] : IsProbabilityMeasure (noise m) := by
  unfold noise; infer_instance

/-- **A new first noise.** -/
theorem noise_cs (m : Measure A) [IsProbabilityMeasure m] :
    (m.prod (noise m)).map (fun x => cs x.1 x.2) = noise m := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_cs (.pi s.countable_toSet fun i _ => ht i)]
  set t' : ℕ → Set A := fun i => if i ∈ s then t i else univ
  have ht' : ∀ i, MeasurableSet (t' i) := fun i => by
    show MeasurableSet (if i ∈ s then t i else univ); split_ifs; exacts [ht i, .univ]
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  have e1 : (fun x : A × (ℕ → A) => cs x.1 x.2) ⁻¹' (Set.pi s t) =
      t' 0 ×ˢ Set.pi (Finset.range N : Set ℕ) (fun i => t' (i + 1)) := by
    ext ⟨a, u⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe]
    constructor
    · refine fun h => ⟨?_, fun i _ => ?_⟩
      · show a ∈ if 0 ∈ s then t 0 else univ
        split_ifs with h0; exacts [h 0 h0, mem_univ _]
      · show u i ∈ if i + 1 ∈ s then t (i + 1) else univ
        split_ifs with h0; exacts [h _ h0, mem_univ _]
    · rintro ⟨h0, h1⟩ i hi
      have h2 : t' i = t i := ite_eq_left hi
      cases i with
      | zero => rw [← h2]; exact h0
      | succ i =>
        rw [← h2]
        exact h1 i (Finset.mem_range.2 (by have := Finset.mem_range.1 (hN hi); omega))
  rw [e1, Measure.prod_prod, noise, Measure.infinitePi_pi _ fun i _ => ht' _]
  have e2 : ∀ i, m (t' i) = if i ∈ s then m (t i) else 1 := fun i => by
    show m (if i ∈ s then t i else univ) = _; split_ifs; exacts [rfl, measure_univ]
  have e3 := Finset.prod_range_succ' (fun i => m (t' i)) N
  rw [mul_comm, ← e3]
  simp only [e2]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by have := Finset.mem_range.1 (hN h); omega, h⟩⟩

theorem lint_cs (m : Measure A) [IsProbabilityMeasure m] {h : (ℕ → A) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ u, h u ∂noise m = ∫⁻ a, ∫⁻ u, h (cs a u) ∂noise m ∂m := by
  conv_lhs => rw [← noise_cs m]
  rw [lintegral_map hh measurable_cs]
  exact lintegral_prod _ (hh.comp measurable_cs).aemeasurable

/-- The law of the two-sided chain. -/
def chl (m : Measure A) [IsProbabilityMeasure m] (π : Measure E) (φ ψ : E → A → E) : Measure (ℤ → E) :=
  (π.prod ((noise m).prod (noise m))).map fun x => gl x.1 (runs φ x.1 x.2.1) (runs ψ x.1 x.2.2)

section
variable {m : Measure A} [IsProbabilityMeasure m] {π : Measure E} [IsProbabilityMeasure π] {φ ψ : E → A → E}

theorem measurable_all (hφ : Measurable (Function.uncurry φ)) (hψ : Measurable (Function.uncurry ψ)) :
    Measurable fun x : E × (ℕ → A) × (ℕ → A) => gl x.1 (runs φ x.1 x.2.1) (runs ψ x.1 x.2.2) :=
  measurable_gl.comp (measurable_fst.prodMk
    (((measurable_runs hφ).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_runs hψ).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))

omit [IsProbabilityMeasure π] in
theorem lint_chl (hφ : Measurable (Function.uncurry φ)) (hψ : Measurable (Function.uncurry ψ))
    {h : (ℤ → E) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ X, h X ∂chl m π φ ψ = ∫⁻ x, ∫⁻ u, ∫⁻ v, h (gl x (runs φ x u) (runs ψ x v)) ∂noise m ∂noise m ∂π := by
  have h1 := hh.comp (measurable_all hφ hψ)
  unfold chl
  rw [lintegral_map hh (measurable_all hφ hψ)]
  refine (lintegral_prod _ h1.aemeasurable).trans (lintegral_congr fun x => ?_)
  exact lintegral_prod _ (h1.comp measurable_prodMk_left).aemeasurable

omit [IsProbabilityMeasure π] in
/-- **The law is invariant under one step.** -/
theorem chl_step (hφ : Measurable (Function.uncurry φ)) (hψ : Measurable (Function.uncurry ψ))
    (hrev : (π.prod m).map (fun x => (φ x.1 x.2, x.1)) = (π.prod m).map (fun x => (x.1, ψ x.1 x.2))) :
    (chl m π φ ψ).map (fun X i => X (i + 1)) = chl m π φ ψ := by
  have hs : Measurable fun (X : ℤ → E) (i : ℤ) => X (i + 1) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hF := measurable_runs hφ
  have hB := measurable_runs hψ
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  rw [lintegral_map hh hs, lint_chl hφ hψ hh]
  refine (lint_chl hφ hψ (hh.comp hs)).trans ?_
  -- both sides through the function of two neighbours
  set H : (E × E) × (ℕ → A) × (ℕ → A) → ℝ≥0∞ := fun z =>
    h (gl z.1.1 (runs φ z.1.1 z.2.1) (cs z.1.2 (runs ψ z.1.2 z.2.2))) with hHd
  have a1 : Measurable fun z : (E × E) × (ℕ → A) × (ℕ → A) => z.1.1 := by fun_prop
  have a2 : Measurable fun z : (E × E) × (ℕ → A) × (ℕ → A) => z.1.2 := by fun_prop
  have a3 : Measurable fun z : (E × E) × (ℕ → A) × (ℕ → A) => z.2.1 := by fun_prop
  have a4 : Measurable fun z : (E × E) × (ℕ → A) × (ℕ → A) => z.2.2 := by fun_prop
  have hH : Measurable H := hh.comp (measurable_gl.comp (a1.prodMk ((hF.comp (a1.prodMk a3)).prodMk
    (measurable_cs.comp (a2.prodMk (hB.comp (a2.prodMk a4)))))))
  set G : E × E → ℝ≥0∞ := fun z => ∫⁻ u, ∫⁻ v, H (z, u, v) ∂noise m ∂noise m with hGd
  have hG1 : Measurable fun z : (E × E) × (ℕ → A) => ∫⁻ v, H (z.1, z.2, v) ∂noise m :=
    Measurable.lintegral_prod_right' (f := fun y : ((E × E) × (ℕ → A)) × (ℕ → A) => H (y.1.1, y.1.2, y.2))
      (hH.comp (by fun_prop))
  have hG : Measurable G := Measurable.lintegral_prod_right' hG1
  have l1 : ∀ x, ∫⁻ u, ∫⁻ v, (h ∘ fun X i => X (i + 1)) (gl x (runs φ x u) (runs ψ x v)) ∂noise m ∂noise m =
      ∫⁻ a, G (φ x a, x) ∂m := fun x => by
    have hm : Measurable fun z : (ℕ → A) × (ℕ → A) => (h ∘ fun X i => X (i + 1)) (gl x (runs φ x z.1) (runs ψ x z.2)) :=
      (hh.comp hs).comp ((measurable_all hφ hψ).comp measurable_prodMk_left)
    rw [lint_cs m (Measurable.lintegral_prod_right' hm)]
    refine lintegral_congr fun a => lintegral_congr fun u => lintegral_congr fun v => ?_
    show h (fun i => gl x (runs φ x (cs a u)) (runs ψ x v) (i + 1)) = _
    rw [runs_cs, gl_shift]
  have l2 : ∀ x, ∫⁻ u, ∫⁻ v, h (gl x (runs φ x u) (runs ψ x v)) ∂noise m ∂noise m = ∫⁻ a, G (x, ψ x a) ∂m := fun x => by
    have hm : ∀ u, Measurable fun v => h (gl x (runs φ x u) (runs ψ x v)) := fun u =>
      hh.comp ((measurable_all hφ hψ).comp (measurable_prodMk_left.comp measurable_prodMk_left))
    have hq : Measurable fun z : A × (ℕ → A) => ∫⁻ v, H ((x, ψ x z.1), z.2, v) ∂noise m :=
      hG1.comp ((measurable_const.prodMk (hψ.comp (measurable_const.prodMk measurable_fst))).prodMk measurable_snd)
    simp only [fun u => lint_cs m (hm u)]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun a => lintegral_congr fun u => lintegral_congr fun v => ?_
      rw [runs_cs]
    · have : (Function.uncurry fun (u : ℕ → A) (a : A) => ∫⁻ v, h (gl x (runs φ x u) (runs ψ x (cs a v))) ∂noise m) =
          fun z => ∫⁻ v, H ((x, ψ x z.2), z.1, v) ∂noise m := by
        funext z; refine lintegral_congr fun v => ?_
        show h (gl x (runs φ x z.1) (runs ψ x (cs z.2 v))) = _
        rw [runs_cs]
      rw [this]
      exact (hq.comp measurable_swap).aemeasurable
  simp only [l1, l2]
  have c1 : Measurable fun x : E × A => (φ x.1 x.2, x.1) := hφ.prodMk measurable_fst
  have c2 : Measurable fun x : E × A => (x.1, ψ x.1 x.2) := measurable_fst.prodMk hψ
  rw [← lintegral_prod (fun z : E × A => G (φ z.1 z.2, z.1)) (hG.comp c1).aemeasurable,
    ← lintegral_prod (fun z : E × A => G (z.1, ψ z.1 z.2)) (hG.comp c2).aemeasurable,
    ← lintegral_map hG c1, ← lintegral_map hG c2, hrev]

omit [IsProbabilityMeasure π] in
/-- The next state given the present and the past. -/
theorem chl_next (hφ : Measurable (Function.uncurry φ)) (hψ : Measurable (Function.uncurry ψ)) {κ : Kernel E E}
    [IsMarkovKernel κ] (hκ : ∀ x, m.map (φ x) = κ x) :
    Given (chl m π φ ψ) (fun X => (X 0, fun n : ℕ => X (0 - 1 - (n : ℤ)))) (fun X => X (0 + 1)) (fun z => κ z.1) := by
  have hc : Measurable fun X : ℤ → E => (X 0, fun n : ℕ => X (0 - 1 - (n : ℤ))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun n => measurable_pi_apply _)
  have hn : Measurable fun X : ℤ → E => X (0 + 1) := measurable_pi_apply _
  refine ⟨hc.aemeasurable, hn.aemeasurable, (κ.measurable.comp measurable_fst).aemeasurable,
    .of_forall fun _ => inferInstance, fun S B hS hB => ?_⟩
  have e0 : ∀ x f (b : ℕ → E), (fun n : ℕ => gl x f b (0 - 1 - (n : ℤ))) = b := fun x f b => funext fun n => by
    rw [show (0 - 1 - (n : ℤ)) = Int.negSucc n by omega]; rfl
  have hBm : ∀ x : E, Measurable fun u : ℕ → A => B.indicator (1 : E → ℝ≥0∞) (φ x (u 0)) := fun x =>
    (measurable_one.indicator hB).comp (hφ.comp (measurable_const.prodMk (measurable_pi_apply 0)))
  have hxB : ∀ x, ∫⁻ u, B.indicator (1 : E → ℝ≥0∞) (φ x (u 0)) ∂noise m = κ x B := fun x => by
    rw [lint_cs m (hBm x)]
    have : ∀ a, ∫⁻ u, B.indicator (1 : E → ℝ≥0∞) (φ x (cs a u 0)) ∂noise m = B.indicator 1 (φ x a) := fun a => by
      show ∫⁻ u, B.indicator (1 : E → ℝ≥0∞) (φ x a) ∂noise m = _
      rw [lintegral_const, measure_univ, mul_one]
    simp only [this]
    have hx : Measurable (φ x) := hφ.comp measurable_prodMk_left
    rw [← hκ x, ← lintegral_map (measurable_one.indicator hB) hx, lintegral_indicator_one hB]
  have m1 : Measurable fun X : ℤ → E => S.indicator (1 : E × (ℕ → E) → ℝ≥0∞) (X 0, fun n : ℕ => X (0 - 1 - (n : ℤ))) :=
    (measurable_one.indicator hS).comp hc
  have m2 : Measurable fun X : ℤ → E => B.indicator (1 : E → ℝ≥0∞) (X (0 + 1)) := (measurable_one.indicator hB).comp hn
  have m3 : Measurable fun X : ℤ → E => κ (X 0) B := (κ.measurable_coe hB).comp (measurable_pi_apply 0)
  have l1 : chl m π φ ψ {X | (X 0, fun n : ℕ => X (0 - 1 - (n : ℤ))) ∈ S ∧ X (0 + 1) ∈ B} =
      ∫⁻ X, S.indicator (1 : E × (ℕ → E) → ℝ≥0∞) (X 0, fun n : ℕ => X (0 - 1 - (n : ℤ))) * B.indicator (1 : E → ℝ≥0∞) (X (0 + 1))
        ∂chl m π φ ψ := by
    refine (lintegral_indicator_one ((hc hS).inter (hn hB))).symm.trans (lintegral_congr fun X => ?_)
    by_cases h1 : (X 0, fun n : ℕ => X (0 - 1 - (n : ℤ))) ∈ S <;> by_cases h2 : X (0 + 1) ∈ B <;>
      simp_all [indicator]
  have l2 : ∫⁻ X in (fun X : ℤ → E => (X 0, fun n : ℕ => X (0 - 1 - (n : ℤ)))) ⁻¹' S, κ (X 0) B ∂chl m π φ ψ =
      ∫⁻ X, S.indicator (1 : E × (ℕ → E) → ℝ≥0∞) (X 0, fun n : ℕ => X (0 - 1 - (n : ℤ))) * κ (X 0) B ∂chl m π φ ψ := by
    rw [← lintegral_indicator (hc hS)]
    refine lintegral_congr fun X => ?_
    by_cases h1 : (X 0, fun n : ℕ => X (0 - 1 - (n : ℤ))) ∈ S
    · rw [indicator_of_mem (by exact h1), indicator_of_mem h1]; simp
    · rw [indicator_of_notMem (by exact h1), indicator_of_notMem h1]; simp
  rw [l1]
  refine Eq.trans ?_ l2.symm
  refine (lint_chl hφ hψ (m1.mul m2)).trans (Eq.trans (lintegral_congr fun x => ?_) (lint_chl hφ hψ (m1.mul m3)).symm)
  simp only [Pi.mul_apply]
  simp only [e0]
  show ∫⁻ u, ∫⁻ v, S.indicator (1 : E × (ℕ → E) → ℝ≥0∞) (x, runs ψ x v) * B.indicator (1 : E → ℝ≥0∞) (φ x (u 0)) ∂noise m ∂noise m =
    ∫⁻ u, ∫⁻ v, S.indicator (1 : E × (ℕ → E) → ℝ≥0∞) (x, runs ψ x v) * κ x B ∂noise m ∂noise m
  have m4 : Measurable fun v : ℕ → A => S.indicator (1 : E × (ℕ → E) → ℝ≥0∞) (x, runs ψ x v) :=
    (measurable_one.indicator hS).comp (measurable_const.prodMk ((measurable_runs hψ).comp measurable_prodMk_left))
  simp only [lintegral_mul_const _ m4]
  rw [lintegral_const_mul _ (hBm x), hxB, lintegral_const, measure_univ, mul_one]

end

/-- The pair of a state and its successor. -/
theorem pair_law {m : Measure A} [IsProbabilityMeasure m] {π : Measure E} [IsProbabilityMeasure π] {φ : E → A → E}
    (hφ : Measurable (Function.uncurry φ)) {κ : Kernel E E} [IsMarkovKernel κ] (hκ : ∀ x, m.map (φ x) = κ x) :
    (π.prod m).map (fun x => (x.1, φ x.1 x.2)) = π ⊗ₘ κ := by
  have c2 : Measurable fun x : E × A => (x.1, φ x.1 x.2) := measurable_fst.prodMk hφ
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  rw [lintegral_map hh c2, Measure.lintegral_compProd hh]
  refine (lintegral_prod _ (hh.comp c2).aemeasurable).trans (lintegral_congr fun x => ?_)
  have hx : Measurable (φ x) := hφ.comp measurable_prodMk_left
  rw [← hκ x]
  exact (lintegral_map (hh.comp measurable_prodMk_left) hx).symm

/-- **Two-sided chains.** -/
theorem two_sided [StandardBorelSpace E] [Nonempty E] (π : Measure E) [IsProbabilityMeasure π] (κ : Kernel E E)
    [IsMarkovKernel κ] (hinv : κ ∘ₘ π = π) : ∃ P : Measure (ℤ → E), IsProbabilityMeasure P ∧
      (∀ j : ℤ, P.map (fun X i => X (i + j)) = P) ∧ P.map (fun X => X 0) = π ∧
      ∀ j : ℤ, Given P (fun X => (X j, fun n : ℕ => X (j - 1 - (n : ℤ)))) (fun X => X (j + 1)) (fun z => κ z.1) := by
  obtain ⟨φ, hφ, hκ⟩ := κ.exists_measurable_map_eq_unitInterval
  obtain ⟨ψ, hψ, hβ⟩ := (ProbabilityTheory.posterior κ π).exists_measurable_map_eq_unitInterval
  have hrev : (π.prod volume).map (fun x : E × unitInterval => (φ x.1 x.2, x.1)) =
      (π.prod volume).map (fun x => (x.1, ψ x.1 x.2)) := by
    rw [pair_law hψ hβ]
    have h1 := compProd_posterior_eq_map_swap (κ := κ) (μ := π)
    rw [hinv] at h1
    rw [h1, ← pair_law hφ hκ]
    exact (Measure.map_map measurable_swap (measurable_fst.prodMk hφ)).symm
  set P := chl volume π φ ψ
  have hm : ∀ j : ℤ, Measurable fun (X : ℤ → E) (i : ℤ) => X (i + j) := fun j =>
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h1 : P.map (fun X i => X (i + 1)) = P := chl_step hφ hψ hrev
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_all hφ hψ).aemeasurable).2 inferInstance
  have h1' : P.map (fun X i => X (i + (-1))) = P := by
    conv_lhs => rw [← h1]
    rw [Measure.map_map (hm _) (hm _)]
    have : ((fun (X : ℤ → E) (i : ℤ) => X (i + (-1))) ∘ fun X i => X (i + 1)) = id := by
      funext X i; show X (i + (-1) + 1) = X i; rw [neg_add_cancel_right]
    rw [this, Measure.map_id]
  have hsh : ∀ j : ℤ, P.map (fun X i => X (i + j)) = P := fun j => by
    induction j using Int.induction_on with
    | zero => simp only [add_zero]; exact Measure.map_id
    | succ n ih =>
      have : (fun (X : ℤ → E) (i : ℤ) => X (i + ((n : ℤ) + 1))) = (fun X i => X (i + 1)) ∘ fun X i => X (i + n) := by
        funext X i; show _ = X (i + 1 + n); congr 1; ring
      rw [this, ← Measure.map_map (hm _) (hm _), ih, h1]
    | pred n ih =>
      have : (fun (X : ℤ → E) (i : ℤ) => X (i + (-(n : ℤ) - 1))) = (fun X i => X (i + (-1))) ∘ fun X i => X (i + -(n : ℤ)) := by
        funext X i; show _ = X (i + (-1) + -(n : ℤ)); congr 1; ring
      rw [this, ← Measure.map_map (hm _) (hm _), ih, h1']
  refine ⟨P, hP, hsh, ?_, fun j => ?_⟩
  · show (Measure.map _ _).map _ = _
    rw [Measure.map_map (measurable_pi_apply 0) (measurable_all hφ hψ)]
    exact Measure.fst_prod
  · have hc : Measurable fun X : ℤ → E => (X j, fun n : ℕ => X (j - 1 - (n : ℤ))) :=
      (measurable_pi_apply j).prodMk (measurable_pi_iff.2 fun n => measurable_pi_apply _)
    have h2 := N14_1.given_map (P := P) (hm (-j)) hc (measurable_pi_apply (j + 1)) (K := fun z => κ z.1) ?_
    · rwa [hsh] at h2
    · have e1 : ((fun X : ℤ → E => (X j, fun n : ℕ => X (j - 1 - (n : ℤ)))) ∘ fun X i => X (i + -j)) =
          fun X : ℤ → E => (X 0, fun n : ℕ => X (0 - 1 - (n : ℤ))) := by
        funext X
        refine Prod.ext (congrArg X (by ring)) (funext fun n => congrArg X (by ring))
      have e2 : ((fun X : ℤ → E => X (j + 1)) ∘ fun X i => X (i + -j)) = fun X : ℤ → E => X (0 + 1) :=
        funext fun X => congrArg X (by ring)
      rw [e1, e2]
      exact chl_next hφ hψ hκ

end IGBlueprint.Lib.N13_4Fin

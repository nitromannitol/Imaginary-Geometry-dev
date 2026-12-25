import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # S07F, file B: a stationary Markov process with exchangeable pairs is reversible (as a process on `ℝ`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MoT.S07F

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ → ℝ}
  {K : Kernel ℝ (ℝ≥0 → ℝ)} [IsMarkovKernel K]

/-- The past at `s`: the path stopped at `s`. -/
def stopAt (s : ℝ) (x : ℝ → ℝ) : ℝ → ℝ := fun u => x (min u s)

/-- The path after `s`, with its own clock. -/
def startAt (s : ℝ) (x : ℝ → ℝ) : ℝ≥0 → ℝ := fun u => x (s + u)

theorem measurable_stopAt (s : ℝ) : Measurable (stopAt s) := Measurable.of_eval fun u => measurable_pi_apply (min u s)
theorem measurable_startAt (s : ℝ) : Measurable (startAt s) := Measurable.of_eval fun u => measurable_pi_apply (s + (u : ℝ))

/-- The Markov property of the process `X` with the kernel `K` on future paths. -/
def IsMarkovPath (P : Measure Ω) (X : Ω → ℝ → ℝ) (K : Kernel ℝ (ℝ≥0 → ℝ)) : Prop :=
  ∀ (s : ℝ) (F : (ℝ → ℝ) → ℝ≥0∞) (Φ : (ℝ≥0 → ℝ) → ℝ≥0∞), Measurable F → Measurable Φ →
    ∫⁻ ω, F (stopAt s (X ω)) * Φ (startAt s (X ω)) ∂P = ∫⁻ ω, F (stopAt s (X ω)) * ∫⁻ y, Φ y ∂K (X ω s) ∂P

/-- Mean of `g` after the time `d`. -/
def after (K : Kernel ℝ (ℝ≥0 → ℝ)) (d : ℝ≥0) (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := ∫⁻ y, g (y d) ∂K x

omit [IsMarkovKernel K] in
theorem measurable_after (d : ℝ≥0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (after K d g) :=
  (hg.comp (measurable_pi_apply d)).lintegral_kernel

omit [IsProbabilityMeasure P] [IsMarkovKernel K] in
theorem lint_exchange (hX : Measurable X) (hE : ∀ s (d : ℝ≥0), P.map (fun ω => (X ω s, X ω (s + d))) = P.map (fun ω => (X ω (s + d), X ω s)))
    (s : ℝ) (d : ℝ≥0) {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, f (X ω s) * g (X ω (s + d)) ∂P = ∫⁻ ω, f (X ω (s + d)) * g (X ω s) ∂P := by
  have hx (t : ℝ) : Measurable (fun ω => X ω t) := (measurable_pi_apply t).comp hX
  have hm : Measurable (fun z : ℝ × ℝ => f z.1 * g z.2) := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have h1 := lintegral_map (μ := P) hm ((hx s).prodMk (hx (s + d)))
  have h2 := lintegral_map (μ := P) hm ((hx (s + d)).prodMk (hx s))
  rw [hE] at h1
  exact h1.symm.trans h2

omit [IsProbabilityMeasure P] [IsMarkovKernel K] in
/-- Finite-dimensional form. -/
theorem lint_prod_rev (hX : Measurable X) (hS : ∀ s t, P.map (fun ω => X ω s) = P.map (fun ω => X ω t)) (hK : IsMarkovPath P X K)
    (hE : ∀ s (d : ℝ≥0), P.map (fun ω => (X ω s, X ω (s + d))) = P.map (fun ω => (X ω (s + d), X ω s)))
    (S : Finset ℝ) : ∀ g : ℝ → ℝ → ℝ≥0∞, (∀ i, Measurable (g i)) →
      ∫⁻ ω, ∏ i ∈ S, g i (X ω i) ∂P = ∫⁻ ω, ∏ i ∈ S, g i (X ω (-i)) ∂P := by
  have hx (t : ℝ) : Measurable (fun ω => X ω t) := (measurable_pi_apply t).comp hX
  have hSt (s t : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ ω, f (X ω s) ∂P = ∫⁻ ω, f (X ω t) ∂P := by
    rw [← lintegral_map hf (hx s), hS s t, lintegral_map hf (hx t)]
  induction S using Finset.induction_on_max with
  | empty => intro g _; simp
  | insert a S ha ih =>
    intro g hg
    have haS : a ∉ S := fun h => lt_irrefl _ (ha a h)
    simp only [Finset.prod_insert haS]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using hSt a (-a) (hg a)
    obtain ⟨b, hbS, hb⟩ : ∃ b ∈ S, ∀ i ∈ S, i ≤ b := ⟨S.max' hne, S.max'_mem hne, fun i hi => S.le_max' i hi⟩
    obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, (d : ℝ) = a - b := ⟨⟨a - b, (sub_pos.2 (ha b hbS)).le⟩, rfl⟩
    have hT := measurable_after (K := K) d (hg a)
    -- forward: replace the last factor
    let g' := Function.update g b (fun x => g b x * after K d (g a) x)
    have hg' : ∀ i, Measurable (g' i) := by
      intro i
      by_cases h : i = b
      · subst h; simp only [g', Function.update_self]; exact (hg i).mul hT
      · simpa [g', h] using hg i
    have hsplit (x : ℝ → ℝ) : ∏ i ∈ S, g' i (x i) = (∏ i ∈ S, g i (x i)) * after K d (g a) (x b) := by
      rw [← Finset.mul_prod_erase S _ hbS, ← Finset.mul_prod_erase S (fun i => g i (x i)) hbS]
      rw [Finset.prod_congr rfl (g := fun i => g i (x i)) fun i hi => by simp [g', (Finset.mem_erase.1 hi).1]]
      simp only [g', Function.update_self]
      ring
    have h1 : ∫⁻ ω, g a (X ω a) * ∏ i ∈ S, g i (X ω i) ∂P = ∫⁻ ω, ∏ i ∈ S, g' i (X ω i) ∂P := by
      have hF : Measurable (fun x : ℝ → ℝ => ∏ i ∈ S, g i (x i)) :=
        Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
      have hm := hK b (fun x => ∏ i ∈ S, g i (x i)) (fun y => g a (y d)) hF ((hg a).comp (measurable_pi_apply d))
      have hr (ω : Ω) : ∏ i ∈ S, g i (stopAt b (X ω) i) = ∏ i ∈ S, g i (X ω i) :=
        Finset.prod_congr rfl fun i hi => by simp [stopAt, hb i hi]
      have hr' (ω : Ω) : startAt b (X ω) d = X ω a := by simp [startAt, hd]
      simp only [hr, hr'] at hm
      simp_rw [hsplit, mul_comm (g a _)]
      exact hm
    -- backward
    let Φ : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun y => ∏ i ∈ S, g i (y (b - i).toNNReal)
    have hΦ : Measurable Φ := Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply _)
    let Ψ : ℝ → ℝ≥0∞ := fun x => ∫⁻ y, Φ y ∂K x
    have hΨ : Measurable Ψ := hΦ.lintegral_kernel
    have hr (ω : Ω) : Φ (startAt (-b) (X ω)) = ∏ i ∈ S, g i (X ω (-i)) :=
      Finset.prod_congr rfl fun i hi => by
        simp only [startAt, Real.coe_toNNReal _ (sub_nonneg.2 (hb i hi))]
        congr 2; ring
    have hab : -a + (d : ℝ) = -b := by rw [hd]; ring
    have hab' : -a ≤ -b := neg_le_neg (ha b hbS).le
    rw [h1, ih g' hg']
    simp_rw [fun ω => hsplit (fun i => X ω (-i))]
    calc ∫⁻ ω, (∏ i ∈ S, g i (X ω (-i))) * after K d (g a) (X ω (-b)) ∂P
        = ∫⁻ ω, after K d (g a) (X ω (-b)) * Ψ (X ω (-b)) ∂P := by
          have hm := hK (-b) (fun x => after K d (g a) (x (-b))) Φ (hT.comp (measurable_pi_apply _)) hΦ
          simp only [stopAt, min_self, hr] at hm
          simp_rw [mul_comm (∏ i ∈ S, _)]
          exact hm
      _ = ∫⁻ ω, after K d (g a) (X ω (-a)) * Ψ (X ω (-a)) ∂P := hSt (-b) (-a) (hT.mul hΨ)
      _ = ∫⁻ ω, Ψ (X ω (-a)) * g a (X ω (-b)) ∂P := by
          have hm := hK (-a) (fun x => Ψ (x (-a))) (fun y => g a (y d)) (hΨ.comp (measurable_pi_apply _))
            ((hg a).comp (measurable_pi_apply d))
          simp only [stopAt, min_self, startAt, hab] at hm
          simp_rw [mul_comm (after K d (g a) _)]
          exact hm.symm
      _ = ∫⁻ ω, Ψ (X ω (-b)) * g a (X ω (-a)) ∂P := by
          have := lint_exchange hX hE (-a) d hΨ (hg a)
          rwa [hab] at this
      _ = ∫⁻ ω, g a (X ω (-a)) * ∏ i ∈ S, g i (X ω (-i)) ∂P := by
          have hm := hK (-b) (fun x => g a (x (-a))) Φ ((hg a).comp (measurable_pi_apply _)) hΦ
          simp only [stopAt, min_eq_left hab', hr] at hm
          rw [hm]
          exact lintegral_congr fun ω => mul_comm _ _

omit [IsMarkovKernel K] in
/-- **A stationary Markov process whose pairs are exchangeable has the same law read backwards.** -/
theorem map_neg_eq (hX : Measurable X) (hS : ∀ s t, P.map (fun ω => X ω s) = P.map (fun ω => X ω t)) (hK : IsMarkovPath P X K)
    (hE : ∀ s (d : ℝ≥0), P.map (fun ω => (X ω s, X ω (s + d))) = P.map (fun ω => (X ω (s + d), X ω s))) :
    P.map (fun ω t => X ω (-t)) = P.map X := by
  classical
  have hx (t : ℝ) : Measurable (fun ω => X ω t) := (measurable_pi_apply t).comp hX
  have hX' : Measurable (fun ω t => X ω (-t)) := Measurable.of_eval fun t => hx (-t)
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (fun ω t => X ω (-t))) :=
    (Measure.isProbabilityMeasure_map_iff hX'.aemeasurable).2 inferInstance
  refine ext_of_generate_finite _ (generateFrom_squareCylinders (α := fun _ : ℝ => ℝ)).symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_ (by simp)
  rintro _ ⟨S, t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (mem_univ i)
  have hm : MeasurableSet ((S : Set ℝ).pi t) := MeasurableSet.pi S.countable_toSet fun i _ => ht' i
  rw [Measure.map_apply hX' hm, Measure.map_apply hX hm]
  have key (Y : Ω → ℝ → ℝ) (hY : Measurable Y) : P (Y ⁻¹' (S : Set ℝ).pi t) = ∫⁻ ω, ∏ i ∈ S, (t i).indicator 1 (Y ω i) ∂P := by
    rw [← lintegral_indicator_one (hY hm)]
    refine lintegral_congr fun ω => ?_
    by_cases h : ∀ i ∈ S, Y ω i ∈ t i
    · rw [Finset.prod_eq_one fun i hi => by simp [h i hi], indicator_of_mem (by simpa [Set.mem_pi] using h)]; rfl
    · push Not at h
      obtain ⟨i, hi, hn⟩ := h
      rw [Finset.prod_eq_zero hi (by simp [hn]), indicator_of_notMem]
      exact fun h' => hn (h' i hi)
  rw [key _ hX', key _ hX]
  exact (lint_prod_rev hX hS hK hE S _ fun i => measurable_one.indicator (ht' i)).symm

end MoT.S07F

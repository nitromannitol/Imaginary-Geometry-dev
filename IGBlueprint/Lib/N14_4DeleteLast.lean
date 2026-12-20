import IGBlueprint.Lib.N14_4LastPair
import IGBlueprint.Lib.N14_4FiberMarginal
import IGBlueprint.Lib.N14_4Pocket
import IGBlueprint.Lib.N14_4

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

theorem measurable_init (n : ℕ) : Measurable (Fin.init : (Fin (n+1) → Curve) → Fin n → Curve) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply i.castSucc

theorem measurable_snoc (n : ℕ) : Measurable (fun p : (Fin n → Curve) × Curve => Fin.snoc (n := n) (α := fun _ => Curve) p.1 p.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

theorem init_eraseAt {n : ℕ} (i : Fin n) :
    Fin.init ∘ (eraseAt i.castSucc : (Fin (n+1) → Curve) → _) = eraseAt i ∘ Fin.init := by
  funext a j
  by_cases h : j = i
  · subst j
    simp [Function.comp_apply, Fin.init, eraseAt]
  · have h' : j.castSucc ≠ i.castSucc := fun he => h (Fin.castSucc_injective _ he)
    simp [Function.comp_apply, Fin.init, eraseAt, Function.update_of_ne h, Function.update_of_ne h']

/-- Before the new rightmost site, the resampling kernels are exactly unchanged by
deleting the old rightmost path and adding two to the genuine right reading. -/
theorem resample_init {n : ℕ} (k : ℝ) (w : Word) (i : Fin n) (hi : i.val+1 < n) :
    resample k w i.castSucc =
      resample k (⟨w.left, (0, 2) :: w.right⟩ : Word) i ∘ Fin.init := by
  funext a
  have hi' : i.val+1 < n+1 := by omega
  have hn : i.val+1 ≠ n := by omega
  have hn' : i.val+1 ≠ n+1 := by omega
  have hL : ∀ f : SphereMap, (⟨w.left, (0, 2) :: w.right⟩ : Word).rechart f .left = w.rechart f .left :=
    fun _ => rfl
  by_cases h0 : 0 < i.val
  · have hn0 : i.val ≠ 0 := by omega
    have hnotn : i.val ≠ n := by omega
    simp [resample, hi, hi', hn, hn', h0, hn0, hnotn, Fin.init, shoreLaw]
  · have hzero : i.val = 0 := by omega
    have h1 : 1 < n := by omega
    have h1' : 1 < n+1 := by omega
    have hne1 : 1 ≠ n := by omega
    have hne1' : 1 ≠ n+1 := by omega
    have hne0 : n ≠ 0 := by omega
    simp [resample, hzero, h1, h1', hne1, hne1', hne0, Fin.init, shoreLaw, hL]

/-- The entire complement of the rightmost site carries exactly the same
conditioning information as the shortened stack. -/
theorem given_last_of_ordered {n : ℕ} {k : ℝ} {w : Word} {μ : Measure (Fin (n+2) → Curve)}
    (h : OrderedLaw k w μ) :
    Given μ Fin.init (fun a => a (Fin.last (n+1)))
      (fun a => shoreLaw k w (a (Fin.last n)) (alongRay .right) false true) := by
  haveI := h.1
  let i := Fin.last (n+1)
  let K := fun a : Fin (n+1) → Curve => shoreLaw k w (a (Fin.last n)) (alongRay .right) false true
  have hK : resample k w i = K ∘ Fin.init := by
    funext a
    have hi : i.val = n+1 := rfl
    have hp : 0 < n+1 := by omega
    simp [resample, hi, hp, K, Fin.init]
    rfl
  have hcond := h.2.2 i
  rw [hK] at hcond
  have hc := given_coarsen (measurable_eraseAt i) (measurable_pi_apply i)
    (measurable_init (n+1)) hcond
  have he : Fin.init ∘ eraseAt i = (Fin.init : (Fin (n+2) → Curve) → Fin (n+1) → Curve) := by
    funext a j
    exact Function.update_of_ne (Fin.castSucc_ne_last j) _ _
  rw [he] at hc
  exact hc

/-- The full law of a stack is determined by the marginal deleting its last
site, since the last-site conditional depends only on that marginal. -/
theorem orderedLaw_eq_of_init {n : ℕ} {k : ℝ} {w : Word}
    {μ ν : Measure (Fin (n+2) → Curve)} (hμ : OrderedLaw k w μ) (hν : OrderedLaw k w ν)
    (he : μ.map Fin.init = ν.map Fin.init) : μ = ν := by
  haveI := hμ.1
  haveI := hν.1
  have hj := map_pair_eq_of_given (given_last_of_ordered hμ) (given_last_of_ordered hν) he
  let A := fun a : Fin (n+2) → Curve => (Fin.init a, a (Fin.last (n+1)))
  let B := fun p : (Fin (n+1) → Curve) × Curve => Fin.snoc (n := n+1) (α := fun _ => Curve) p.1 p.2
  have hA : Measurable A := (measurable_init (n+1)).prodMk (measurable_pi_apply _)
  have hB : Measurable B := measurable_snoc (n+1)
  have hBA : B ∘ A = id := funext fun a => Fin.snoc_init_self a
  have hm := congrArg (Measure.map B) hj
  change (μ.map A).map B = (ν.map A).map B at hm
  simpa only [Measure.map_map hB hA, hBA, Measure.map_id] using hm

/-- All sites before the penultimate one retain the resampling conditionals in
the deleted-last marginal, with the new right reading. -/
theorem given_init_earlier {n : ℕ} {k : ℝ} {w : Word}
    {μ : Measure (Fin (n+1) → Curve)} (h : OrderedLaw k w μ)
    (i : Fin n) (hi : i.val+1 < n) :
    Given (μ.map Fin.init) (eraseAt i) (fun a => a i)
      (resample k (⟨w.left, (0, 2) :: w.right⟩ : Word) i) := by
  haveI := h.1
  have hG := h.2.2 i.castSucc
  rw [resample_init k w i hi] at hG
  have hC := given_coarsen (measurable_eraseAt i.castSucc) (measurable_pi_apply i.castSucc)
    (measurable_init n) hG
  rw [init_eraseAt i] at hC
  exact N14_1.given_map (measurable_init n) (measurable_eraseAt i) (measurable_pi_apply i) hC

end IGBlueprint.Lib.N14_4

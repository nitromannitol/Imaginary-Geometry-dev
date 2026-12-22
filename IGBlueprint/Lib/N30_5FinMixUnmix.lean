import IGBlueprint.Lib.N30_5FinMixDefs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Node 30.5, `RelMixed`: the measure theory of the resampling (`Unmix`)

Let `ν y` be the law of `v` given `a = y`, and `K i (y, z)` the law of the record `ρ (y, ·, z)` under `ν y` on the part of `G`
where `δ = i`. For almost every `u` the integer is read from the record of the resampled variables, so the measures `K i (y, g y u)`
are pairwise mutually singular for almost every `y`. Kernels have jointly measurable separating sets (`mutuallySingularSet`);
the reader is defined by them, and it is wrong only on a set to which the comparison of the laws applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace IGBlueprint.Lib.N30_5FinMix

namespace Unm

variable {A N C X : Type} [MeasurableSpace A] [MeasurableSpace N] [MeasurableSpace C] [MeasurableSpace X]

/-- The law of `(y, n, z)` when `n` has the law `ν y`. -/
def trip (ν : Kernel A N) : Kernel (A × C) (A × N × C) :=
  ((ν.comap Prod.fst measurable_fst) ×ₖ Kernel.id).map fun q => (q.2.1, q.1, q.2.2)

theorem measurable_swap3 : Measurable fun q : N × A × C => (q.2.1, q.1, q.2.2) := by fun_prop

theorem trip_apply (ν : Kernel A N) [IsMarkovKernel ν] (y : A) (z : C) :
    trip ν (y, z) = (ν y).map fun n => (y, n, z) := by
  have h : Measurable fun n : N => (n, (y, z)) := by fun_prop
  rw [trip, Kernel.map_apply _ measurable_swap3, Kernel.prod_apply, Kernel.comap_apply, Kernel.id_apply,
    Measure.prod_dirac, Measure.map_map measurable_swap3 h]
  rfl

instance (ν : Kernel A N) [IsMarkovKernel ν] : IsMarkovKernel (trip (C := C) ν) :=
  Kernel.IsMarkovKernel.map _ measurable_swap3

/-- The law of the record on the part of `G` where the integer is `i`. -/
def slc (ν : Kernel A N) {B : Set (A × N × C)} (hB : MeasurableSet B) (ρ : A × N × C → X) : Kernel (A × C) X :=
  ((trip ν).restrict hB).map ρ

instance (ν : Kernel A N) [IsMarkovKernel ν] {B : Set (A × N × C)} (hB : MeasurableSet B) (ρ : A × N × C → X) :
    IsFiniteKernel (slc ν hB ρ) := by unfold slc; infer_instance

theorem slc_null (ν : Kernel A N) [IsMarkovKernel ν] {B : Set (A × N × C)} (hB : MeasurableSet B) {ρ : A × N × C → X}
    (hρ : Measurable ρ) (y : A) (z : C) {S : Set X} (hS : MeasurableSet S) :
    slc ν hB ρ (y, z) S = 0 ↔ ∀ᵐ n ∂ν y, (y, n, z) ∈ B → ρ (y, n, z) ∉ S := by
  have h : Measurable fun n : N => (y, n, z) := by fun_prop
  rw [slc, Kernel.map_apply _ hρ, Measure.map_apply hρ hS, Kernel.restrict_apply, Measure.restrict_apply (hρ hS), trip_apply,
    Measure.map_apply h ((hρ hS).inter hB), measure_eq_zero_iff_ae_notMem]
  refine eventually_congr (Eventually.of_forall fun n => ?_)
  simp only [mem_preimage, mem_inter_iff]
  tauto

/-- Almost sure properties of `(a, v)` in terms of the law of `v` given `a`. -/
theorem ae_pair {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace N] [Nonempty N] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → A} {v : Ω → N} (ha : AEMeasurable a P) (hv : AEMeasurable v P) {B : Set (A × N)} (hB : MeasurableSet B) :
    (∀ᵐ x ∂P, (a x, v x) ∈ B) ↔ ∀ᵐ y ∂P.map a, ∀ᵐ n ∂condDistrib v a P y, (y, n) ∈ B := by
  rw [← Measure.ae_compProd_iff (p := fun q => q ∈ B) hB, compProd_map_condDistrib ha hv]
  exact (ae_map_iff (p := fun q => q ∈ B) (ha.prodMk hv) hB).symm

end Unm

open Unm in
/-- **The measure theory of the resampling.** -/
theorem unmix : Unmix := by
  intro Ω A N C X _ _ _ _ _ _ _ _ P _ a v c g E G δ ρ ha hv hc hg hG hδ hρ hT hu
  set ν : Kernel A N := condDistrib v a P with hν
  have hB : ∀ i : ℤ, MeasurableSet (G ∩ δ ⁻¹' {i}) := fun i => hG.inter (hδ (measurableSet_singleton i))
  let K : ℤ → Kernel (A × C) X := fun i => slc ν (hB i) ρ
  let S : ℤ → ℤ → Set ((A × C) × X) := fun i j => Kernel.mutuallySingularSet (K i) (K j)
  have hS : ∀ i j, MeasurableSet (S i j) := fun i j => Kernel.measurableSet_mutuallySingularSet _ _
  let W : ℤ → Set (A × C × X) := fun i =>
    ⋂ j : ℤ, ⋂ (_ : j ≠ i), (fun p : A × C × X => ((p.1, p.2.1), p.2.2)) ⁻¹' (S i j \ S j i)
  have hW : ∀ i, MeasurableSet (W i) := fun i => .iInter fun j => .iInter fun _ =>
    (by fun_prop : Measurable fun p : A × C × X => ((p.1, p.2.1), p.2.2)) ((hS i j).diff (hS j i))
  obtain ⟨F, hF, hFW⟩ := exists_measurable_piecewise W hW (fun i _ => i) (fun _ => measurable_const) (by
    intro i j hij p hp
    exact absurd (mem_iInter₂.1 hp.1 j hij.symm).1 (mem_iInter₂.1 hp.2 i hij).2)
  have hrd : Measurable fun t : A × N × C => (t.1, t.2.2, ρ t) := by fun_prop
  refine ⟨F, hF, ?_⟩
  have hTm : MeasurableSet (G ∩ {t : A × N × C | F (t.1, t.2.2, ρ t) = δ t}ᶜ) :=
    hG.inter (measurableSet_eq_fun (hF.comp hrd) hδ).compl
  have key := hT _ hTm ?_
  · filter_upwards [key] with x hx hE hxG
    by_contra h
    exact hx hE ⟨hxG, h⟩
  filter_upwards [hu] with u ⟨f, hf, hfu⟩
  have hgu : Measurable fun y => g y u := hg.comp (measurable_id.prodMk measurable_const)
  have hin : Measurable fun q : A × N => (q.1, q.2, g q.1 u) := by fun_prop
  have hgood : MeasurableSet {t : A × N × C | t ∈ G → f (ρ t) = δ t} := by
    have : {t : A × N × C | t ∈ G → f (ρ t) = δ t} = Gᶜ ∪ {t | f (ρ t) = δ t} := by
      ext t; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [this]
    exact hG.compl.union (measurableSet_eq_fun (hf.comp hρ) hδ)
  have h1 := (ae_pair ha hv (hin hgood)).1 hfu
  refine (ae_pair ha hv (hin hTm.compl)).2 ?_
  filter_upwards [h1] with y hy
  -- the measures are singular in pairs
  have hsep : ∀ i j, i ≠ j → K i (y, g y u) (Kernel.mutuallySingularSetSlice (K i) (K j) (y, g y u))ᶜ = 0 := by
    intro i j hij
    rw [← Kernel.withDensity_rnDeriv_eq_zero_iff_measure_eq_zero, Kernel.withDensity_rnDeriv_eq_zero_iff_mutuallySingular]
    refine ⟨f ⁻¹' {j}, hf (measurableSet_singleton j), ?_, ?_⟩
    · refine (slc_null ν (hB i) hρ y _ (hf (measurableSet_singleton j))).2 ?_
      filter_upwards [hy] with n hn hnB hj
      exact hij ((hnB.2.symm.trans (hn hnB.1).symm).trans hj)
    · refine (slc_null ν (hB j) hρ y _ (hf (measurableSet_singleton j)).compl).2 ?_
      filter_upwards [hy] with n hn hnB hj
      exact hj ((hn hnB.1).trans hnB.2)
  have h2 : ∀ i j, i ≠ j → ∀ᵐ n ∂ν y, (y, n, g y u) ∈ G ∩ δ ⁻¹' {i} →
      ((y, g y u), ρ (y, n, g y u)) ∈ S i j := by
    intro i j hij
    filter_upwards [(slc_null ν (hB i) hρ y _ (Kernel.measurableSet_mutuallySingularSetSlice (K i) (K j) _).compl).1
      (hsep i j hij)] with n hn hnB
    exact not_not.1 (hn hnB)
  have h3 : ∀ i j, ∀ᵐ n ∂ν y, (y, n, g y u) ∈ G ∩ δ ⁻¹' {i} →
      ((y, g y u), ρ (y, n, g y u)) ∉ S j i := by
    intro i j
    exact (slc_null ν (hB i) hρ y _ (Kernel.measurableSet_mutuallySingularSetSlice (K j) (K i) _)).1
      (Kernel.measure_mutuallySingularSetSlice (K j) (K i) (y, g y u))
  have h2' := ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun hij => h2 i j hij
  have h3' := ae_all_iff.2 fun i => ae_all_iff.2 fun j => h3 i j
  filter_upwards [h2', h3'] with n hn2 hn3
  rintro ⟨hnG, hne⟩
  refine hne ?_
  exact hFW (δ (y, n, g y u)) (mem_iInter₂.2 fun j hj => ⟨hn2 _ j hj.symm ⟨hnG, rfl⟩, hn3 _ j ⟨hnG, rfl⟩⟩)

end IGBlueprint.Lib.N30_5FinMix

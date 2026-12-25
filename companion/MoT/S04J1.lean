import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import MoT.S04J0
import MoT.POIA
import MoT.Sk04Def

/-!
# Pieces 4.B2f and 4.J1

* **4.B2f**: `S04J1.bead_first_hit` (file `S04J1A`).
* **4.J1**: `S04J1.law_of_samePoints`: the law of an unordered collection depends only on the intensity.

Two lists have the same point measure if and only if they are
the same up to the enumeration (`samePoints_of_pointMeasure`, for all lists, infinite multiplicities included). For lists which are finite on each of
countably many sets `B i` the point measure is read from countably many numbers `obs`. An event which does not see the enumeration and its complement have
disjoint analytic images under `obs`; a Borel set separates them (Lusin). So the event is an event of the point measure, whose law is unique (`POIA.identDistrib`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04J1

open Sk04

variable {X : Type} [MeasurableSpace X]

/-! ## The point measure determines the points -/

/-- The mass of a point is the number of its places in the list. -/
theorem pointMeasure_singleton [MeasurableSingletonClass X] (r : ℕ → Option X) (x : X) :
    pointMeasure r {x} = ({n | r n = some x} : Set ℕ).encard := by
  rw [S04J0.pointMeasure_apply _ (measurableSet_singleton x), ← ENNReal.tsum_set_one, tsum_subtype {n | r n = some x} fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun n => ?_
  rcases h : r n with _ | y
  · simp [h]
  · by_cases hy : y = x <;> simp [h, hy, indicator]

/-- Two sets of natural numbers with the same number of elements are in bijection. -/
theorem equiv_of_encard {A B : Set ℕ} (h : A.encard = B.encard) : Nonempty (A ≃ B) := by
  refine Cardinal.eq.1 ?_
  rw [← Set.toENat_cardinalMk, ← Set.toENat_cardinalMk] at h
  exact (Cardinal.toENat_eq_iff_of_le_aleph0 Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0).1 h

/-- **Two lists with the same point measure list the same points.** -/
theorem samePoints_of_pointMeasure [MeasurableSingletonClass X] {r s : ℕ → Option X} (h : pointMeasure r = pointMeasure s) : SamePoints r s := by
  have h1 : ∀ x, Nonempty ({n | r n = some x} ≃ {n | s n = some x}) := fun x => by
    refine equiv_of_encard ?_
    have h2 := congrArg (fun m : Measure X => m {x}) h
    simp only [pointMeasure_singleton] at h2
    exact_mod_cast h2
  let e := fun x => (h1 x).some
  let get (t : ℕ → Option X) : {n // (t n).isSome} → X := fun n => (t n).get n.2
  let fib (t : ℕ → Option X) (x : X) : {n // get t n = x} ≃ {n | t n = some x} :=
    { toFun := fun n => ⟨n.1.1, Option.eq_some_iff_get_eq.2 ⟨n.1.2, n.2⟩⟩
      invFun := fun n => ⟨⟨n.1, Option.isSome_iff_exists.2 ⟨x, n.2⟩⟩, (Option.eq_some_iff_get_eq.1 n.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E : {n // (r n).isSome} ≃ {n // (s n).isSome} :=
    ((Equiv.sigmaFiberEquiv (get r)).symm.trans (Equiv.sigmaCongrRight fun x => ((fib r x).trans (e x)).trans (fib s x).symm)).trans
      (Equiv.sigmaFiberEquiv (get s))
  exact ⟨E, fun n => (((fib s (get r n)).symm (e _ (fib r _ ⟨n, rfl⟩))).2).symm⟩

/-! ## The point measure read from countably many numbers -/

section
variable [MeasurableSpace.CountablyGenerated X]

/-- A countable algebra of sets which generates the σ-algebra. -/
def alg (X : Type) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] : Set (Set X) :=
  generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)

theorem countable_alg : (alg X).Countable := countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet (α := X))

instance : Countable (alg X) := countable_alg.to_subtype

theorem gen_alg : ‹MeasurableSpace X› = MeasurableSpace.generateFrom (alg X) := by
  rw [alg, generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]

theorem measurableSet_alg (C : alg X) : MeasurableSet C.1 := by
  have h : MeasurableSet[MeasurableSpace.generateFrom (alg X)] C.1 := MeasurableSpace.measurableSet_generateFrom C.2
  rwa [← gen_alg] at h

/-- The numbers: the masses of the sets `B i ∩ C`. -/
def obs (B : ℕ → Set X) (m : Measure X) (p : ℕ × alg X) : ℝ≥0∞ := m (B p.1 ∩ p.2.1)

theorem measurable_obs {B : ℕ → Set X} (hB : ∀ i, MeasurableSet (B i)) : Measurable (obs B) :=
  measurable_pi_iff.2 fun p => Measure.measurable_coe ((hB p.1).inter (measurableSet_alg p.2))

theorem obs_inj {B : ℕ → Set X} (hU : ⋃ i, B i = univ) {m n : Measure X} (hm : ∀ i, m (B i) < ⊤)
    (h : obs B m = obs B n) : m = n := by
  have hA : IsSetAlgebra (alg X) := isSetAlgebra_generateSetAlgebra
  refine Measure.ext_of_iUnion_eq_univ hU fun i => ?_
  have : IsFiniteMeasure (m.restrict (B i)) := ⟨by rw [Measure.restrict_apply_univ]; exact hm i⟩
  have h1 : ∀ s ∈ alg X, m.restrict (B i) s = n.restrict (B i) s := fun s hs => by
    rw [Measure.restrict_apply (measurableSet_alg ⟨s, hs⟩), Measure.restrict_apply (measurableSet_alg ⟨s, hs⟩), inter_comm]
    exact congrFun h (i, ⟨s, hs⟩)
  exact ext_of_generate_finite (alg X) gen_alg (fun s hs t ht _ => hA.inter_mem hs ht) h1 (h1 univ hA.univ_mem)

end

/-! ## 4.J1 -/

/-- **An event which does not see the enumeration is an event of the point measure**, for the lists which are finite on every `B i`. -/
theorem exists_borel [StandardBorelSpace X] [Inhabited X] {B : ℕ → Set X} (hB : ∀ i, MeasurableSet (B i)) (hU : ⋃ i, B i = univ)
    {T : Set (ℕ → Option X)} (hT : MeasurableSet T) (hinv : ∀ r s, SamePoints r s → (r ∈ T ↔ s ∈ T)) :
    ∃ V : Set (Measure X), MeasurableSet V ∧ ∀ r, (∀ i, pointMeasure r (B i) < ⊤) → (r ∈ T ↔ pointMeasure r ∈ V) := by
  have : StandardBorelSpace (Option X) := Lib.N79_1Std.option_standard
  let F : (ℕ → Option X) → (ℕ × alg X → ℝ≥0∞) := fun r => obs B (pointMeasure r)
  have hF : Measurable F := (measurable_obs hB).comp S04J0.measurable_pointMeasure
  let K : Set (ℕ → Option X) := {r | ∀ i, pointMeasure r (B i) < ⊤}
  have hK : MeasurableSet K := by
    have e : K = ⋂ i, {r | pointMeasure r (B i) < ⊤} := by ext r; simp [K]
    rw [e]
    exact MeasurableSet.iInter fun i => measurableSet_lt ((Measure.measurable_coe (hB i)).comp S04J0.measurable_pointMeasure) measurable_const
  have a1 : AnalyticSet (F '' (T ∩ K)) := (hT.inter hK).analyticSet_image hF
  have a2 : AnalyticSet (F '' (Tᶜ ∩ K)) := (hT.compl.inter hK).analyticSet_image hF
  have hd : Disjoint (F '' (T ∩ K)) (F '' (Tᶜ ∩ K)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩ ⟨s, ⟨hs, hs'⟩, h⟩
    exact hs ((hinv r s (samePoints_of_pointMeasure (obs_inj hU hr' h.symm))).1 hr)
  obtain ⟨V, h1, h2, hV⟩ := a1.measurablySeparable a2 hd
  refine ⟨obs B ⁻¹' V, measurable_obs hB hV, fun r hr => ⟨fun h => h1 ⟨r, ⟨h, hr⟩, rfl⟩, fun h => ?_⟩⟩
  by_contra h3
  exact Set.disjoint_left.1 h2 ⟨r, ⟨h3, hr⟩, rfl⟩ h

/-- Almost surely the points of a Poisson process are finite in number on sets of finite intensity. -/
theorem ae_finite {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure X} {μ : Measure X} [SigmaFinite μ] (h : Lev.IsPoisson N μ P) :
    ∀ᵐ ω ∂P, ∀ i, N ω (spanningSets μ i) < ⊤ :=
  ae_all_iff.2 fun i => (POIA.ae_natCast h (measurableSet_spanningSets μ i) (measure_spanningSets_lt_top μ i).ne).mono fun ω hω => by
    obtain ⟨k, hk⟩ := hω
    rw [hk]; exact ENNReal.natCast_lt_top k

/-- **4.J1, the law of an unordered collection depends only on the intensity** . `r` lists the points of a Poisson process of
intensity `μ`, in any enumeration; `Q` does not see the enumeration. Then `Q(r)` has the law of `Q` under the explicit sample `poissonSeq μ`. -/
theorem law_of_samePoints {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Inhabited X] {μ : Measure X} [SigmaFinite μ]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : Ω → ℕ → Option X} (hr : AEMeasurable r P)
    (hN : Lev.IsPoisson (fun ω => pointMeasure (r ω)) μ P) {Y : Type} [MeasurableSpace Y] {Q : (ℕ → Option X) → Y} (hQ : Measurable Q)
    (hinv : ∀ r s, SamePoints r s → Q r = Q s) :
    HasLawOn P (fun ω => Q (r ω)) ((poissonSeq μ).map Q) := by
  have hQr : AEMeasurable (fun ω => Q (r ω)) P := hQ.comp_aemeasurable hr
  refine ⟨hQr, Measure.ext fun A hA => ?_⟩
  have h0 := S04J0.isPoisson_poissonSeq μ
  have hpm := S04J0.measurable_pointMeasure (X := X)
  have hi := POIA.identDistrib hN h0 (hpm.comp_aemeasurable hr) hpm.aemeasurable
  obtain ⟨V, hV, h⟩ := exists_borel (fun i => measurableSet_spanningSets μ i) (iUnion_spanningSets μ) (hQ hA)
    (fun r s hrs => by rw [mem_preimage, mem_preimage, hinv r s hrs])
  rw [Measure.map_apply_of_aemeasurable hQr hA, Measure.map_apply hQ hA]
  have e1 : P ((fun ω => Q (r ω)) ⁻¹' A) = P ((fun ω => pointMeasure (r ω)) ⁻¹' V) :=
    measure_congr ((ae_finite hN).mono fun ω hω => propext (h (r ω) hω))
  have e2 : poissonSeq μ (Q ⁻¹' A) = poissonSeq μ (pointMeasure ⁻¹' V) :=
    measure_congr ((ae_finite h0).mono fun s hs => propext (h s hs))
  rw [e1, e2]
  exact hi.measure_mem_eq hV

end MoT.S04J1

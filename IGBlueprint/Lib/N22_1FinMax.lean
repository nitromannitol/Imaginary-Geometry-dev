import IGBlueprint.Lib.N22_1FinCons
import IGBlueprint.Lib.N22_1FinLimit

/-!
# Node 22.1: the maximal preterminal law

Given one law `J i` with the exit prescription for each window of an exhaustion, compatible under
restriction, there is exactly one law of consistent sequences with these marginals
(`existsUnique_maximal_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

variable {U : Window} {p : Seed} {V : ℕ → Window}

theorem exhausts_mono (hV : Exhausts U V) : Monotone fun i => points (V i) :=
  monotone_nat_of_le_succ fun i => subset_closure.trans (hV.1 i).2.2

/-- Consistent sequences of admissible exits are read from any later term. -/
theorem consistent_read (hV : Exhausts U V) {e : Ray} (hc : Ray.consistent V e)
    (ha : ∀ i, Adm p (V i) (e i)) {i n : ℕ} (hin : i ≤ n) : (e n).exitRay (V i) = e i := by
  induction n, hin using Nat.le_induction with
  | base => exact (hc i).1.2.2
  | succ n hn ih =>
    have h1 := exhausts_mono hV hn
    have h2 := exhausts_mono hV n.le_succ
    have h3 := exitRestrict_exitRestrict (U := U) (x := (e (n + 1), 0)) (hV.1 i).1.1 h1
      (ha (n + 1)) h2 (hV.1 n).1.1
    have h4 := congrArg Prod.fst h3
    simp only [exitRestrict] at h4
    rw [← h4, (hc n).2, ih]

abbrev PairCode (U : Window) := RayPath × Fld U

def pairDecode (s : PairCode U) : ExitPair U := (rayDecode s.1, s.2)
def pairCode (x : ExitPair U) : PairCode U := (rayCode x.1, x.2)

theorem measurable_pairDecode : Measurable (pairDecode (U := U)) :=
  (measurable_rayDecode.comp measurable_fst).prodMk measurable_snd

theorem measurable_pairCode : Measurable (pairCode (U := U)) :=
  (measurable_rayCode.comp measurable_fst).prodMk measurable_snd

theorem pairDecode_pairCode {x : ExitPair U} (h : x.1 ∈ Good) : pairDecode (pairCode x) = x :=
  Prod.ext (rayDecode_rayCode h) rfl

/-- The sequence of pairs of a maximal pair. -/
def spread (x : MaxPair U) (i : ℕ) : ExitPair U := (x.1 i, x.2)

theorem measurable_spread : Measurable (spread (U := U)) :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd

def gather (y : ℕ → ExitPair U) : MaxPair U := (fun i => (y i).1, (y 0).2)

theorem measurable_gather : Measurable (gather (U := U)) :=
  (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
    (measurable_snd.comp (measurable_pi_apply 0))

theorem gather_spread (x : MaxPair U) : gather (spread x) = x := rfl

/-- **Existence and uniqueness of the maximal law from compatible exit laws.** -/
theorem existsUnique_maximal_of {J : ℕ → Measure (ExitPair U)} (hV : Exhausts U V)
    (hP : ∀ i, IsProbabilityMeasure (J i)) (ha : ∀ i, ∀ᵐ x ∂J i, Adm p (V i) x.1)
    (hc : ∀ i, (J (i + 1)).map (exitRestrict (V i)) = J i) :
    ∃! T : Measure (MaxPair U), IsProbabilityMeasure T ∧
      (∀ᵐ x ∂T, Ray.consistent V x.1) ∧ ∀ i, HasLawOn T (fun x => (x.1 i, x.2)) (J i) := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : Nonempty (Fld U) := ⟨0⟩
  have hg : ∀ i, ∀ᵐ x ∂J i, x.1 ∈ Good := fun i => (ha i).mono fun _ h => h.good
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- existence
    let Q : ℕ → Measure (PairCode U) := fun i => (J i).map pairCode
    let ρ : ℕ → PairCode U → PairCode U := fun i s => pairCode (restr (V i) (pairDecode s))
    have hρ : ∀ i, Measurable (ρ i) := fun i =>
      measurable_pairCode.comp ((measurable_restr (V i)).comp measurable_pairDecode)
    have hQ : ∀ i, IsProbabilityMeasure (Q i) := fun i => inferInstance
    have hQJ : ∀ i, (Q i).map pairDecode = J i := fun i => by
      rw [Measure.map_map measurable_pairDecode measurable_pairCode]
      conv_rhs => rw [← Measure.map_id (μ := J i)]
      exact Measure.map_congr ((hg i).mono fun x hx => pairDecode_pairCode hx)
    have hcomp : ∀ i, (Q (i + 1)).map (ρ i) = Q i := fun i => by
      show ((J (i + 1)).map pairCode).map (ρ i) = (J i).map pairCode
      rw [Measure.map_map (hρ i) measurable_pairCode, ← hc i, map_exitRestrict (hg (i + 1)),
        Measure.map_map measurable_pairCode (measurable_restr _)]
      refine Measure.map_congr ((hg (i + 1)).mono fun x hx => ?_)
      show pairCode (restr (V i) (pairDecode (pairCode x))) = _
      rw [pairDecode_pairCode hx]; rfl
    obtain ⟨S, hS, hSm, hSc⟩ := exists_inverse_limit Q hQ ρ hρ hcomp
    let D : (ℕ → PairCode U) → MaxPair U := fun s => gather fun i => pairDecode (s i)
    have hD : Measurable D := measurable_gather.comp
      (measurable_pi_iff.2 fun i => measurable_pairDecode.comp (measurable_pi_apply i))
    -- almost sure properties of the coded sequences
    have hfield : ∀ᵐ s ∂S, ∀ i, (s i).2 = (s 0).2 := by
      filter_upwards [ae_all_iff.2 hSc] with s hs i
      induction i with
      | zero => rfl
      | succ i ih => rw [← ih, ← hs i]; rfl
    have hadm : ∀ᵐ s ∂S, ∀ i, Adm p (V i) (rayDecode (s i).1) := by
      refine ae_all_iff.2 fun i => ?_
      have h1 : ∀ᵐ x ∂(Q i).map pairDecode, Adm p (V i) x.1 := by rw [hQJ i]; exact ha i
      have h2 := ae_of_ae_map measurable_pairDecode.aemeasurable h1
      rw [← hSm i] at h2
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h2
    have hcons : ∀ᵐ s ∂S, Ray.consistent V (D s).1 := by
      filter_upwards [hadm, ae_all_iff.2 hSc] with s h1 h2 i
      refine ⟨(h1 i).1, ?_⟩
      have h3 : pairDecode (ρ i (s (i + 1))) = pairDecode (s i) := by rw [h2 i]
      have h4 : restr (V i) (pairDecode (s (i + 1))) = exitRestrict (V i) (pairDecode (s (i + 1))) :=
        restr_eq _ (rayDecode_good _)
      have h5 : (restr (V i) (pairDecode (s (i + 1)))).1 ∈ Good := by
        rw [h4]; exact good_absolute (rayDecode_good _) _
      rw [show pairDecode (ρ i (s (i + 1))) = restr (V i) (pairDecode (s (i + 1))) from
        pairDecode_pairCode h5, h4] at h3
      exact congrArg Prod.fst h3
    have hprob : IsProbabilityMeasure (S.map D) := inferInstance
    have hgoodT : ∀ᵐ x ∂S.map D, ∀ i, x.1 i ∈ Good := by
      have hms : MeasurableSet {x : MaxPair U | ∀ i, x.1 i ∈ Good} := by
        rw [show {x : MaxPair U | ∀ i, x.1 i ∈ Good} = ⋂ i, {x | x.1 i ∈ Good} by ext; simp]
        exact MeasurableSet.iInter fun i =>
          ((measurable_pi_apply i).comp measurable_fst) measurableSet_good
      exact (ae_map_iff hD.aemeasurable hms).2 (.of_forall fun s i => rayDecode_good _)
    refine ⟨S.map D, hprob, ?_, fun i => ⟨?_, ?_⟩⟩
    · refine ae_map_of_ae' hD ?_ ?_ hcons
      · exact ⟨ℕ → PairCode U, inferInstance, inferInstance, id, id, measurable_id, measurable_id,
          .of_forall fun _ => rfl⟩
      · refine ⟨ℕ → PairCode U, inferInstance, inferInstance, fun x i => pairCode (spread x i), D,
          measurable_pi_iff.2 fun i => measurable_pairCode.comp
            ((measurable_pi_apply i).comp measurable_spread), hD, ?_⟩
        filter_upwards [hgoodT] with x hx
        have : (fun i => pairDecode (pairCode (spread x i))) = spread x :=
          funext fun i => pairDecode_pairCode (hx i)
        show gather (fun i => pairDecode (pairCode (spread x i))) = x
        rw [this, gather_spread]
    · exact ((measurable_pi_apply i).comp measurable_spread).aemeasurable
    · have h1 : Measurable fun x : MaxPair U => (x.1 i, x.2) :=
        (measurable_pi_apply i).comp measurable_spread
      rw [Measure.map_map h1 hD, ← hQJ i, ← hSm i,
        Measure.map_map measurable_pairDecode (measurable_pi_apply i)]
      refine Measure.map_congr ?_
      filter_upwards [hfield] with s hs
      exact Prod.ext rfl (hs i).symm
  · -- uniqueness
    have key : ∀ T : Measure (MaxPair U), (IsProbabilityMeasure T ∧
        (∀ᵐ x ∂T, Ray.consistent V x.1) ∧ ∀ i, HasLawOn T (fun x => (x.1 i, x.2)) (J i)) →
        ∀ I : Finset ℕ, T.map (fun x => I.restrict (spread x)) =
          (J (I.sup id)).map fun y => I.restrict fun i => restr (V i) y := by
      rintro T ⟨hT, hcT, hlT⟩ I
      set n := I.sup id
      have hadm : ∀ᵐ x ∂T, ∀ i, Adm p (V i) (x.1 i) := ae_all_iff.2 fun i => by
        have h1 := ha i
        rw [← (hlT i).2] at h1
        exact ae_of_ae_map (hlT i).1 h1
      have hr : Measurable fun y : ExitPair U => I.restrict fun i => restr (V i) y :=
        (Finset.measurable_restrict I).comp (measurable_pi_iff.2 fun i => measurable_restr (V i))
      have hsn : Measurable fun x : MaxPair U => (x.1 n, x.2) :=
        (measurable_pi_apply n).comp measurable_spread
      rw [← (hlT n).2, Measure.map_map hr hsn]
      refine Measure.map_congr ?_
      filter_upwards [hadm, hcT] with x h1 h2
      funext i
      have hin : (i : ℕ) ≤ n := Finset.le_sup (f := id) i.2
      show spread x i = restr (V i) (x.1 n, x.2)
      rw [restr_eq _ (h1 n).good]
      exact Prod.ext (consistent_read hV h2 h1 hin).symm rfl
    intro T T' hT hT'
    have h1 : T.map spread = T'.map spread := by
      have := hT.1
      have := hT'.1
      have a := ProbabilityTheory.isProjectiveLimit_map (P := T)
        (X := fun (i : ℕ) (x : MaxPair U) => spread x i) measurable_spread.aemeasurable
      have b := ProbabilityTheory.isProjectiveLimit_map (P := T')
        (X := fun (i : ℕ) (x : MaxPair U) => spread x i) measurable_spread.aemeasurable
      have hI : ∀ I : Finset ℕ, T.map (fun x => I.restrict fun i => spread x i) =
          T'.map (fun x => I.restrict fun i => spread x i) := fun I =>
        (key T hT I).trans (key T' hT' I).symm
      simp_rw [hI] at a
      exact a.unique b
    have h2 := congrArg (Measure.map gather) h1
    rwa [Measure.map_map measurable_gather measurable_spread,
      Measure.map_map measurable_gather measurable_spread,
      show gather ∘ spread (U := U) = id from rfl, Measure.map_id, Measure.map_id] at h2

end IGBlueprint.Lib.N22_1Fin

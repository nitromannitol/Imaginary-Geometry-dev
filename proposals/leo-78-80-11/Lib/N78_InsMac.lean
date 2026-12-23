import IGBlueprint.Lib.N78_Acw
import IGBlueprint.Lib.N78_1FinSln
import IGBlueprint.Lib.N78_CcdFinCrs
import IGBlueprint.Lib.N77_5RayOuter

/-!
# Node 78.1: `mark_access`, `OuterMeasurable`, `stub_lenses` over the common words, without open hypotheses

`mark_access`: the exact words of `MarkAccess-STATEMENT.lean`, from `mark_access_of` and `onceStep`. `outer_measurable`: the access time is almost surely the first
visit of the mark, which is a measurable function of the first path. `stub_lenses`: the words of `StubLenses.lean` with both hypotheses put in.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_CrossPath (startPt)

/-- **`mark_access`**, in its words. -/
theorem mark_access (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ (o : OuterObservation) (I : AnnularCut),
      stubHull (orderedPrefix x.1 (u - (n : ℝ))) ⊆ o.region → cutProp o x (u - (n : ℝ)) I →
      x.2.firstTime {I.logPoint (I.force * Complex.I)} = accessTime (u - (n : ℝ)) x :=
  Lib.N78_MacFin.mark_access_of p P hp hP u hu n (onceStep p P hp hP u hu n)

/-- The access time is almost surely the first visit of a point which is a measurable function of the first path. -/
theorem access_eq_firstTime (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∃ q : Curve → Sph, Measurable q ∧ ∀ᵐ x ∂P, x.2.firstTime {q x.1} = accessTime (u - (n : ℝ)) x := by
  obtain ⟨Z, hZm, hZ⟩ := Lib.N78_SexOpg.openPointStep_generic hp hP (u - (n : ℝ)) (tip_level hu n)
  have hZe : ∀ᵐ x ∂P, Z x.1 = hZm.mk Z x.1 := ae_of_ae_map measurable_fst.aemeasurable hZm.ae_eq_mk
  refine ⟨hZm.mk Z, hZm.measurable_mk, ?_⟩
  filter_upwards [Lib.N78_MacFin.pair_ae p P hP _ (tip_level hu n) (onceStep p P hp hP u hu n), hZ, hZe] with x hx hz he
  obtain ⟨⟨a, b, hab⟩, honce⟩ := hx
  obtain ⟨I, hC⟩ := Lib.N78_Acw.exists_cut hab.first hab.geo hab.tip
  obtain ⟨t, ht⟩ := honce I hC
  have h6 := Lib.N78_MacFin.access_eq hC hab ht
  have h7 : I.fill = stubHull (orderedPrefix x.1 (u - (n : ℝ))) := by rw [← hC.stub]; rfl
  rw [h7, hz.2 I hC, he] at h6
  exact h6

theorem access_aemeasurable (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) (n : ℕ) : AEMeasurable (accessTime (u - (n : ℝ))) P := by
  obtain ⟨q, hq, h⟩ := access_eq_firstTime p P hp hP u hu n
  have h1 : Measurable fun x : DirectedPair => x.2.firstTime {q x.1} :=
    Lib.N78_CcdFin.ft_meas (Z := fun x : DirectedPair => x.2) (q := fun x : DirectedPair => q x.1) measurable_snd (hq.comp measurable_fst)
  exact h1.aemeasurable.congr h

theorem part_aemeasurable {P : Measure DirectedPair} {a : DirectedPair → ℝ} (h : AEMeasurable a P) :
    AEMeasurable (fun x : DirectedPair => x.2.part (a x) 1) P := by
  have h4 : AEMeasurable (fun x : DirectedPair => ((x.2, a x, (1:ℝ)) : Curve × ℝ × ℝ)) P :=
    measurable_snd.aemeasurable.prodMk (h.prodMk aemeasurable_const)
  exact Lib.CurveMeas.measurable_part.comp_aemeasurable h4

/-- **`OuterMeasurable`** (`stubOuter_aemeasurable`). -/
theorem outer_measurable (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) (n : ℕ) : OuterMeasurable p P u n := by
  have : IsProbabilityMeasure P := hP.1
  have h3 := Lib.N77_5RayMeas.aemeasurable_orderedPrefix P measurable_fst (Lib.N77_5Rlv.geometry_ae p hp P hP) (u - (n : ℝ))
  exact h3.prodMk (part_aemeasurable (access_aemeasurable p P hp hP u hu n))

/-- **`stub_lenses`** with every hypothesis put in. -/
theorem stub_lenses (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∃ h : (Curve × Curve) × (ℕ → Curve) → Curve, Measurable h ∧
      ∀ κ : Kernel Curve Curve, IsMarkovKernel κ → Given P Prod.fst Prod.snd (fun A => κ A) →
        ∀ᵐ A ∂P.map Prod.fst, pairComponents p A (κ A) →
          ∃ (lens : ℕ → Lens) (J J' : Set ℕ) (g : (ℕ → Curve) → Curve),
            (∀ m ∈ J ∪ J', (lens m).incident (heldLift A) ((heldLift A).translate 1) ∧ (lens m).scaled) ∧
            InjOn (fun m => (lens m).dom) (J ∪ J') ∧ Disjoint J J' ∧ (J ∪ J').Nonempty ∧ Measurable g ∧
            ∀ᵐ B ∂κ A,
              (stubOuter (u - (n : ℝ)) (A, B)).2
                  = g (J'.piecewise (fun m => lensPart A (lens m) B) (fun _ => default)) ∧
              ∀ ζ : ℕ → Curve, (∀ m ∈ J, ζ m = lensPart A (lens m) B) →
                B = h (stubOuter (u - (n : ℝ)) (A, B), ζ) :=
  Lib.N78_SlnFin.stub_lenses p P hP u hu n (outer_measurable p P hp hP u hu n) (firstGeometry p P hp hP)

end IGBlueprint.E3

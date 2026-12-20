import IGBlueprint.Lib.N15_1Diagonal
import IGBlueprint.Lib.N15_1Gt4
import IGBlueprint.CounterBands
import IGBlueprint.Lib.N15_3Ret
import IGBlueprint.Lib.N15_2Fill
import IGBlueprint.Lib.N15_4Complete
import IGBlueprint.Lib.N4_1ExperimentEquivActual

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def FrontierCase (K : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
    (X : Ω → Stage) (E : History Ω),
    b.valid → InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
    InteractingSLE.IsCenteredCounterflowDriver (dual K) P h
      (fun t ω => (X ω).W t) (fun ω => (X ω).life) →
    (∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated) →
    IGHistories (dual K) b P h E →
    ∀ᵐ ω ∂P, ∃ L R : Curve,
      L.finiteTrace = boundaryWalkSet (dual K) b E .left ω ∧
      R.finiteTrace = boundaryWalkSet (dual K) b E .right ω ∧
      frontierOrder L R ((X ω).path.map exchange)

/-- 15.1. The launch test uses the adjacent sums. Separated, possibly
killing changes are allowed elsewhere. -/
theorem n15_1 (K : ℝ) (hK : 4 < K) :
    (∀ w : Word, w.ready → ∀ᵐ c ∂chordal K w,
      NoSimplePiece c ∧ ((∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
        RayStart c ∧ EndScreen c ∧ c.times (pt 0) = {0})) ∧
    FrontierCase K := by
  exact ⟨Lib.N15_1.chord_clauses_gt4 K hK,
    Lib.N15_1.frontier_of_entry hK (Lib.N15_1.all_entries hK)⟩

/-- 15.2. Below and at the threshold the event is simultaneous.
Above it the null set may depend on the prescribed point. -/
theorem n15_2 (K a b : ℝ) (hK : narrow K) (ha : -2 < a) (hb : -2 < b) :
    ∀ s : Side, let r := s.select a b
      (r ≤ crit K → ∀ᵐ c ∂adjLaw K a b, s.physicalRay ⊆ c.trace) ∧
      (crit K < r → ∀ z ∈ s.physicalRay, ∀ᵐ c ∂adjLaw K a b, z ∉ c.trace) := by
  exact Lib.N15_2Fill.n15_2 K a b hK ha hb

def soleAccess (c : Curve) (z : Sph) :=
  let V := half \ (c.through {z}).trace
  ∃ U, IsComp V U ∧ pole ∈ closure U ∧
    (∃ f, Extended f disc U) ∧ ∀ f, Extended f disc U → (accesses f z).encard = 1

/-- 15.3. Test any open, mark-free subinterval, with no assertion of
simultaneous single visits of all its points. -/
theorem n15_3 (K : ℝ) (hK : narrow K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hJ : IsOpen J) (hI : IsConnected J) (hs : J ⊆ s.ray)
    (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 ∧ soleAccess c (realPt x) := by
  exact Lib.N15_3Ret.n15_3_of_band K hK w hw hc s J hs hf
    (fun w' hw' hq => (Lib.N15_1.chord_clauses_gt4 K hK.1 w' hw').mono fun c hc => (hc.2 hq).2.2)

def hitsWithin (E : Set ℝ) (U : Set ℂ) (c : Curve) :=
  ∃ t ∈ unitInterval, c.run t ∈ realPt '' E ∧ c.run '' Icc 0 t ⊆ pt '' U

/-- 15.4. The small test uses a chord from x, not a conditioning of the
original law at the new opening. -/
theorem n15_4 (k b x r : ℝ) (hk : flowing k) (hw : 0 < x) (hr : 0 < r)
    (w : Word) (hlegal : w.legal) (hb : b ∈ Ioo 0 (2*lam k))
    (hd : Disjoint (Icc (x-r) (x+r)) (insert 0 w.marks))
    (hh : ∀ y ∈ Icc (x-r) (x+r), w.heights k y = b - lam k)
    (E : Set ℝ) (he : IsCompact E) (hs : E ⊆ Ioo x (x+r))
    (hit : 0 < inChart (translate x) (adjLaw k (-b / lam k) (b / lam k - 2))
      {c | hitsWithin E (Metric.closedBall (x : ℂ) r) c}) :
    ∀ H₀ : ℝ, r < H₀ → 0 < chordal k w {c | hitsWithin E {z | z.im < H₀} c} := by
  exact Lib.N15_4.n15_4_of_launch41 k b x r hk hw hr w hlegal hb hd hh E he hs hit
    (fun q hq N A B hN hA hB hAB => by
      have hE := Lib.N4_1.experiment_equiv_actual_record hq.1 hN hA hB hAB
      exact ⟨hE, Lib.N4_1.agreement_common hq.1 hN hA hB hE⟩)

end IGBlueprint

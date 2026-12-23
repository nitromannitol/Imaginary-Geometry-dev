import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79Gaussian
import IGBlueprint.S79GaussianData
import IGBlueprint.S80Clock
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData

section File_S77OrderedData

set_option autoImplicit false
noncomputable section Nc_S77OrderedData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

namespace PairParameters


end PairParameters






instance : Nonempty Passage := ⟨⟨∅, 0, 0, 0⟩⟩




















end IGBlueprint

end Nc_S77OrderedData
end File_S77OrderedData

section File_S77SupportData

set_option autoImplicit false
noncomputable section Nc_S77SupportData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
















end IGBlueprint

end Nc_S77SupportData
end File_S77SupportData

section File_S78AnnulusData


set_option autoImplicit false
noncomputable section Nc_S78AnnulusData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! ig-max, 23 December 2026: new records (question ig-78-records), `receive` as one lift, `ordered`, `matched`. NOT COMPILED BY ME.
Every field of a record is a real or complex number, an integer, a bit, a curve, a field, or a finite list of pairs of reals, and every field is
observed. What the fields determine (`diskChart`, `map`, `rightBank`, ...) is a definition with the old name. -/


instance : MeasurableSpace OuterObservation := observed fun M : OuterObservation =>
  (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots)

namespace OuterObservation










end OuterObservation


instance : MeasurableSpace AnnularCut := observed fun I : AnnularCut =>
  (I.outer,I.stub,I.time,I.modulus,I.driver,I.force)

namespace AnnularCut

































end AnnularCut




instance : MeasurableSpace OuterTrial := observed fun T : OuterTrial =>
  (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test)








end IGBlueprint

end Nc_S78AnnulusData
end File_S78AnnulusData

section File_S78Annulus

set_option autoImplicit false
noncomputable section Nc_S78Annulus

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

theorem n78_2 (I : AnnularCut) (p : PairParameters) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    ∀ P Q : Measure DirectedPair, I.twoRules p P → I.twoRules p Q → P = Q := by
  sorry

theorem n78_1 (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) :
    ∃ N : ℕ,
      (∃ s t : ℚ, s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 s t}) ∧
      ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 s t
      let J := P.restrict {x | singleEnds x.1 s t}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n) ∧ ∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D) ∧
        ∀ᵐ z ∂J.map F, ∃ n, 0 < L n z {x | x.test = true} := by
  sorry

end IGBlueprint

end Nc_S78Annulus
end File_S78Annulus

section File_S79GaussianData


set_option autoImplicit false
noncomputable section Nc_S79GaussianData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace AnnularCut









/-! ### 1. The two graphs -/






instance : Nonempty Steps := ⟨⟨fun _ => 0, ∅⟩⟩


















/-! ### 2. Added clause of 79.1 -/




end AnnularCut

end IGBlueprint

end Nc_S79GaussianData
end File_S79GaussianData

section File_S79Gaussian

set_option autoImplicit false
noncomputable section Nc_S79Gaussian

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint


end IGBlueprint

end Nc_S79Gaussian
end File_S79Gaussian

section File_S80ClockData

set_option autoImplicit false
noncomputable section Nc_S80ClockData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint










end IGBlueprint

end Nc_S80ClockData
end File_S80ClockData

section File_S80Clock

set_option autoImplicit false
noncomputable section Nc_S80Clock

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint



end IGBlueprint

end Nc_S80Clock
end File_S80Clock

section File_S80EntranceData

set_option autoImplicit false
noncomputable section Nc_S80EntranceData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint










end IGBlueprint

end Nc_S80EntranceData
end File_S80EntranceData

section File_S80Entrance

set_option autoImplicit false
noncomputable section Nc_S80Entrance

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n80_4 (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p) :
    ∃ s₀ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₀ ≤ s 0 →
      selectedTransitions p M s μ →
      ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
        ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
          gaussianSteps p s ζ (R.map Prod.fst) := by
  sorry

/-- The reference on an initial segment includes its whole past
from minus infinity in physical log-capacity time. -/
theorem n80_5 (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (hs : selectedTransitions p M s μ)
    (R : Measure (markedHistory M)) (h : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (hζ : gaussianSteps p s ζ (R.map Prod.fst)) :
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
          ((M.regularDisk p c).map (restrictField V)) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c) := by
  sorry

end IGBlueprint

end Nc_S80Entrance
end File_S80Entrance

section File_S81EndsData

set_option autoImplicit false
noncomputable section Nc_S81EndsData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint


















end IGBlueprint

end Nc_S81EndsData
end File_S81EndsData

section File_S81Ends

set_option autoImplicit false
noncomputable section Nc_S81Ends

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n81_1 (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) :
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧
        windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse) := by
  sorry

theorem n81_2 (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (hP : fixedEnds p j P) :
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair,
      Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧ P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n,
        ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ)) := by
  sorry

theorem n81_3 (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) :
    let R := twoCanonicalEnds p j
    (∀ β t, let P := wpLaw p.q p.ρ (-β/Real.sqrt p.q)
      Recovers P (fun e s => cis (circlePhase p e (min t s)))
        (fun e => (e.prefixTo t,angleCorrection p e t))) ∧
    (∃ P : Measure (ℝ → ℝ),
      CircleBrownian (circleVariance p) (circleDrift p j.1) (circleDrift p j.2) P ∧
      (∀ S > (0 : ℝ), ∃ (K : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Measure ((ℝ → ℂ) × ℝ)),
        (∀ n, Given P (circleTails n) (recentCircle S) (K n)) ∧
        ∀ᵐ X ∂P, Tendsto
          (fun n => tv (K n (circleTails n X)) (P.map (recentCircle S))) atTop (𝓝 0)) ∧
      (∀ S > (0 : ℝ), ∀ n : ℕ, S < n →
        Conditional P (circleTails n) (midDisplacement S) (fun z J =>
          NormalAt J (S*z.2.2/n) (2*circleVariance p*S*(1-S/n)))) ∧
      ∃ F : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Curve × Curve × ℤ,
        (∀ n, Equivalent ((P.map (circleTails n)).map (F n)) (R.map (stubWithInteger p n))) ∧
        ∀ V, commonTailValue P circleTails V → ∃ c, ∀ᵐ X ∂P, V X = c) ∧
    ∀ Q : Measure ((PlaneRay × PlaneRay) × ℤ), Q ≪ R → IsProbabilityMeasure Q →
      ∀ V, commonTailValue Q (stubWithInteger p) V → ∃ c, ∀ᵐ x ∂Q, V x = c := by
  sorry

/-- The uniqueness statement is on a fiber with both winding
statistics held fixed. Dilation acts on the pair in the same chart. -/
theorem n77_0 (p : PairParameters) (hp : p.good) :
    (∀ j P Q, fixedEnds p j P → fixedEnds p j Q → P = Q) ∧
    (∀ j P, fixedEnds p j P →
      j.1 = j.2 ∧ P = canonicalPair p j.1 ∧
      (∀ a > 0, P.map (fun x => (x.1.map (dilation a),x.2.map (dilation a))) = P) ∧
      ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
    (∀ β, fixedEnds p (β,β) (canonicalPair p β)) := by
  sorry

end IGBlueprint

end Nc_S81Ends
end File_S81Ends

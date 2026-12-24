import IGBlueprint.Lib.N69_4FinUseEnd
import IGBlueprint.Lib.N53_5FinDefs
import IGBlueprint.Lib.N47_4FinDefs
import IGBlueprint.Lib.N44_2FinDefs
import IGBlueprint.Lib.N68_4FinDefs

/-!
# Node 71.1: the statement in the wording of the shared main, its clauses, and the assembly

`Statement R` is the 71.1 of the shared main (`S71Summary.lean`, `S71SummaryData.lean`) over the functions of `Lib` which read their `radialTarget` and
their conformal `flipField`. As in 68.3 the choice `R` of the rooted fillings below eight is an argument: `N49_2Fin.rootFill` gives the text as typed (false at `K = 6`, the
defect of 64.7), `N49_2Fin.rootFillN` the corrected text.

The clauses, each named by the node it comes from:
* `Low66_3`, `Low70_2`: the banks and the range at an interior target, `K < 8`. `N47_4Fin.Statement`: the same from eight on. `N53_5Fin.Shared53_5`: the plane.
* `Phys R`: the filling in a bounded domain. `Back R`: the reversal in area time. `Cross R`: no crossing. `Low68_3 R`: the stopped order. `High44_2`: from eight on.

`statement_of`: the node from the clauses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N71_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N67_2Fin (Rooting)
export IGBlueprint.Lib.N50_1Fin (lowerProper)
export IGBlueprint.Lib.N69_4Use (lowProgramRange)
export IGBlueprint.Lib.N47_4Fin (upperProper)
export IGBlueprint.Lib.N53_5Fin (conicalConclusion)
export IGBlueprint.Lib.N36_2Fin (physicalFilling)
export IGBlueprint.Lib.N68_3Fin (stoppedFilling treeFill)
export IGBlueprint.Lib.N44_2Fin (highFill highProjections highConclusion)

/-! ### The statement -/

/-- `correctedFill` of the shared main. -/
def correctedFill (R : Rooting) (K : ℝ) (w : Word) : HGraph :=
  if K < 8 then treeFill R K w else highFill K w

/-- `actualAreaReverse` of the shared main. -/
def actualAreaReverse (R : Rooting) (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  let j := w.complement K
  HasLawOn (w.field K) (exchangeSigned K) (j.field K) ∧
    ∀ᵐ g ∂w.field K,
      let A := correctedFill R K w g
      let B := correctedFill R K j (exchangeSigned K g)
      B.map exchange = A.rev ∧
        EqOn (areaPath U (B.map (f ∘ exchange)))
          (fun t => areaPath U (A.map f) (areaLength U-t)) (Icc 0 (areaLength U))

/-- **71.1** in the wording of the shared main. -/
def Statement (R : Rooting) : Prop := ∀ (K : ℝ) (_hK : 4 < K),
    (∀ (w : Word) (u : ℂ) (D : HitBook), w.branching K → u ∈ H →
      D.forProfile w u →
      (K < 8 → lowerProper K w u ∧ lowProgramRange D K w u) ∧
      (8 ≤ K → upperProper D K w u)) ∧
    (∀ p : Seed, p.sector K → conicalConclusion K p) ∧
    ∀ (w : Word) (U : Window) (f : SphereMap) (a b : Sph),
      w.stoppedProfile K → Bornology.IsBounded (points U) →
      StripChart f (onSphere U) a b →
      physicalFilling K w (correctedFill R K w) f U ∧ actualAreaReverse R K w U f ∧
      (∀ᵐ g ∂w.field K,
        noRectangleCrossing ((correctedFill R K w g).map f) ∧ noCrossingIntervals (correctedFill R K w g) f) ∧
      (K < 8 → stoppedFilling K w (treeFill R K w) ∧
        ∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill R K w) ∧
      (8 ≤ K → highProjections K w U f ∧ highConclusion K w U f ∧
        (w.filling K → highFill K w =ᵐ[w.field K] graphPath K w))

/-! ### The clauses -/

/-- **From 66.3.** -/
def Low66_3 : Prop := N50_1Fin.Open66_3

/-- **From 70.2.** -/
def Low70_2 : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u → lowProgramRange D K w u

/-- A clause on a bounded domain. -/
def OnDomain (C : ℝ → Word → Window → SphereMap → Prop) : Prop := ∀ (K : ℝ) (w : Word) (U : Window) (f : SphereMap) (a b : Sph), 4 < K →
  w.stoppedProfile K → Bornology.IsBounded (points U) → StripChart f (onSphere U) a b → C K w U f

/-- **The filling in the domain**, from 68.3 and 44.2. -/
def Phys (R : Rooting) : Prop := OnDomain fun K w U f => physicalFilling K w (correctedFill R K w) f U

/-- **The reversal in area time**, from 68.3 and 44.1. -/
def Back (R : Rooting) : Prop := OnDomain (actualAreaReverse R)

/-- **No crossing**, from 68.4 with 68.3 and 44.1. -/
def Cross (R : Rooting) : Prop := OnDomain fun K w _ f => ∀ᵐ g ∂w.field K,
  noRectangleCrossing ((correctedFill R K w g).map f) ∧ noCrossingIntervals (correctedFill R K w g) f

/-- **The stopped order below eight**, from 68.3. -/
def Low68_3 (R : Rooting) : Prop := OnDomain fun K w _ _ => K < 8 → stoppedFilling K w (treeFill R K w) ∧
  ∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill R K w

/-- **From eight on**, from 44.2. -/
def High44_2 : Prop := OnDomain fun K w U f => 8 ≤ K → highProjections K w U f ∧ highConclusion K w U f ∧
  (w.filling K → highFill K w =ᵐ[w.field K] graphPath K w)

/-- **The node from its clauses.** -/
theorem statement_of {R : Rooting} (h66 : Low66_3) (h70 : Low70_2) (h47 : N47_4Fin.Statement) (h53 : N53_5Fin.Shared53_5) (h1 : Phys R)
    (h2 : Back R) (h3 : Cross R) (h4 : Low68_3 R) (h5 : High44_2) : Statement R := fun K hK =>
  ⟨fun w u D hw hu hD => ⟨fun h8 => ⟨h66 K w u ⟨hK, h8⟩ hw hu, h70 D K w u ⟨hK, h8⟩ hw hu hD⟩, fun h8 => h47 D K w u h8 hw hu hD⟩,
    fun p hp => h53 K p hp,
    fun w U f a b hw hb hf => ⟨h1 K w U f a b hK hw hb hf, h2 K w U f a b hK hw hb hf, h3 K w U f a b hK hw hb hf, h4 K w U f a b hK hw hb hf,
      h5 K w U f a b hK hw hb hf⟩⟩

end IGBlueprint.Lib.N71_1Fin

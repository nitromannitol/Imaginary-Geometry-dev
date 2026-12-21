import IGBlueprint.Capacities

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

structure Advances (r : SurveyRun d m Ω) where
  count : ℕ → ℕ
  requests : ∀ j, Ω → Schedule n (count j)

namespace Advances

variable {r : SurveyRun d m Ω} (g : Advances r)

def stage (j : ℕ) : SurveyRun d (g.count j) Ω :=
  ⟨r.h,r.γ,g.requests j⟩

def records (x : Ω) := fun j => (g.stage j).Z x

/-- Follow the original labels. The vector is never reset at a
newly recorded end, even if the geometric choice of lift changes. -/
def plates (x : Ω) (j : ℕ) : Plates m :=
  fun i => if r.active x i then
    ⋃ l, ⋃ (_ : (g.requests j x l).label = (r.s x i).label), (g.stage j).pieces x l
  else ∅

def beforeJoin (P : Measure Ω) :=
  (∀ j, (g.stage j).geometric P ∧ (g.stage j).compact P) ∧
  ∀ᵐ x ∂P, ∀ j,
    (List.ofFn (r.s x)).IsPrefix (List.ofFn (g.requests j x)) ∧
    (List.ofFn (g.requests j x)).IsPrefix (List.ofFn (g.requests (j+1) x)) ∧
    (∀ l, (g.stage j).active x l → ∃ i, r.active x i ∧
      (g.requests j x l).label = (r.s x i).label) ∧
    (∀ i u, r.active x i → r.active x u →
      r.anchor x i ∈ connectedComponentIn (⋃ l, g.plates x j l) (r.anchor x u) →
        r.sameComponent x i u)

def joined (x : Ω) (i j : Fin m) :=
  r.active x i ∧ r.active x j ∧
    ((points d.b.U ∩ closure (⋃ t, g.plates x t i)) ∩
       closure (⋃ t, g.plates x t j)).Nonempty

def limitLaw (P : Measure Ω) :=
  (∃ K, Given P g.records r.J K ∧ ∀ᵐ x ∂P,
    latticeLaw d.p.r (r.lattice x (g.plates x)) (limitingCost d.b.U (g.plates x))
      (r.J x) (K (g.records x))) ∧
  Recovers P g.records (fun x => fun i j =>
    if g.joined x i j then some (r.J x i - r.J x j) else none)

end Advances

/-- 30.3. The law at a limit is on an entire coset, tested relative
to the realized vector. This includes its positive mass at every
translate in the language of finite-energy displacements. -/
theorem n30_3 (P : Measure Ω) (r : SurveyRun d m Ω) (hf : d.samples P r.h r.γ)
    (ho : d.ordinary) (ha : r.geometric P) (hc : r.compact P)
    (hp : ∀ᵐ x ∂P, x ∈ r.positive) (hr : r.relativeKnown P) :
    (∃ M, r.marked P M ∧ r.compactLaw P M) ∧
    ∀ g : Advances r, g.beforeJoin P → g.limitLaw P := by
  sorry

end IGBlueprint

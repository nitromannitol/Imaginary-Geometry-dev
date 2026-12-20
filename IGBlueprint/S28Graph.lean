import IGBlueprint.S28Returns
import IGBlueprint.S24Order
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N28_3EntranceRanks

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A measurable version of the *normalized* capacity trace given
the regular field modulo its common period. -/
def PlaneVersion (p : Seed) (F : WPField p.r → PlaneRay) :=
  Measurable F ∧ ∀ᵐ x ∂entrance p, F x.2 = x.1

def planeVersion (p : Seed) := Classical.epsilon (PlaneVersion p)

/-- 28.3. Both formulations of determination use the regular
coordinate, before adding the fixed conic singularity. -/
theorem n28_3 (k α β : ℝ) (hk : flowing k) (ha : -chi k < α) :
    let p := Seed.flow k α β
    p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    ∀ U m, properData U m → ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U := by
  intro p
  have hp : p.good := Lib.N28_3.flow_good k α β hk ha
  have hAlign := Lib.N28_3.ae_entrance_aligned hp
  have hRank := Lib.N28_3.exists_ranks_of_entrance_alignment hp hk.2 (n24_4 p hp).1 hAlign
  obtain ⟨hp,hr,hgraph,hrec,hproper⟩ := Lib.N28_3.n28_3_of_ranks k α β hk ha hRank
  exact ⟨hp,hr,hgraph,hrec.2,hproper⟩

namespace Curve

def tailPairs (a b : Curve) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ a.part p.1 1 = b.part p.2 1}

def merger (a b : Curve) := Classical.epsilon (IsLeast (a.tailPairs b))

def cleanJoin (a b : Curve) :=
  let t := a.merger b
  Disjoint (a.run '' Ico 0 t.1) (b.run '' Ico 0 t.2) ∧
    a.run t.1 ∉ a.run '' Ico 0 t.1 ∧ b.run t.2 ∉ b.run '' Ico 0 t.2

def joinPath (a b : Curve) :=
  if a.start = b.start then const a.start else
    let t := a.merger b
    (a.part 0 t.1).join (b.part 0 t.2).rev

end Curve

def coalesce (k θ : ℝ) (z w : ℂ) (X Y : Ray) :=
  let a := Passage.ray ⊤ z X k θ
  let b := Passage.ray ⊤ w Y k θ
  let c := Ray.limitPath ⊤ z X
  let d := Ray.limitPath ⊤ w Y
  directedLimit atTop (Ray.geometry ⊤ z X) c ∧ directedLimit atTop (Ray.geometry ⊤ w Y) d ∧
  c.finish = pole ∧ d.finish = pole ∧ a.crossPairs b = ∅ ∧
  IsLeast (c.tailPairs d) (c.merger d) ∧ (k ≤ 8/3 → c.cleanJoin d)

/-- 28.4. Includes the two-sample law (take ι = Fin 2). All
ordered, directed observations in a dense family are simultaneous.
No unconditional one-angle inverse in proper domains is asserted. -/
theorem n28_4 {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (k θ : ℝ)
    (b : Background) (P : Measure Ω) (z : ι → ℂ) (h : Ω → Fld b.U) (γ : Ω → ι → Ray)
    (hf : SameField b k P z (fun _ => θ) h γ) :
    let Z := fun x => geometries b.U z (γ x)
    Recovers P h Z ∧
    (b.U = ⊤ →
      (∀ᵐ x ∂P, ∀ i j, z i ≠ z j → coalesce k θ (z i) (z j) (γ x i) (γ x j)) ∧
      (denseList b.U z → Recovers P Z h)) := by
  sorry

end IGBlueprint

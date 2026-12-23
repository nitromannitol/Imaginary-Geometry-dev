import IGBlueprint.Lib.N64_6Fin
import IGBlueprint.Lib.N49_2FinNst
import IGBlueprint.Lib.N64_8FinDefs
import IGBlueprint.Lib.N66_3FinUsdOld
import IGBlueprint.Lib.N66_3FinUsdDbl

/-!
# Node 64.7: the statement, and the steps

`Statement` is 64.7. It needs the clause `nestedPlain` of `rooted`: the other clauses do not fix the order of the filling.

The proof. All is read in the logarithmic coordinate `z` of the cover, `wp z = exchange (pt z)`. `r'` is the radial path of the root word to `i`,
`Ye s r'` its lift together with the lap of the real line at its start.
* `RootStep` (random): the past of `i` in the filling is described on a dense set of points `z`. If `z` is in the past, then a lift of `z` is enclosed
  by the path and the lap (`Up`). If not, then `z` lies in an open set off the path which has boundary arcs of two different lifts of the path (`Dn`).
* `DetStep` (deterministic): the six clauses, by this description, if the path is `Rough` and the cover is injective on the joined band.
* From others: `N66_3Fin.old_inj` and `N66_3Fin.inj_of` (injectivity on the joined band if the root path has no double region, `NoDbl`), and
  `N64_8Fin.RoughStep` (no piece of the radial path lies on a simple arc).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint (rooted rootFill)
export IGBlueprint.Lib.N49_2Fin (rootFillN nestedPlain)
export IGBlueprint.Fusion (joined changed)
open IGBlueprint.Lib.N57_2Fin (wp lc ph rI liftC)

/-! ### The statement -/

section Rep

/-- `Fusion.rootedPast` for a curve `B` in place of `Fusion.block`. -/
def rootedPastOf (d : Fusion) (B : Curve) :=
  let F := coverIn d.u
  let V := changed d
  let X := B.byLabel d.u
  let E := Fusion.cell d \ F '' V.rim
  X.trace ∩ E = (F '' V.occupied) ∩ E ∧
  InjOn F (interior V.closed) ∧
  InjOn F (interior (joined d).closed) ∧
  InjOn F (joined d).occupied ∧
  Disjoint (F '' (joined d).occupied) (F '' (joined d).rim) ∧
  ∀ C ∈ (joined d).disks,
    IsComp (half \ F '' (joined d).rim) (F '' C.U) ∧
    ∀ B ∈ (joined d).disks, C ≠ B → Disjoint (F '' C.U) (F '' B.U)

/-- `Fusion.block`. -/
def blockN (d : Fusion) := (rootFillN d.K (Fusion.side d) (Fusion.unsigned d)).map (Fusion.chart d)

/-- **64.7**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, rootedPastOf (fusedAt K w g u) (blockN (fusedAt K w g u))

end Rep

/-! ### The objects -/

/-- The start of the force: `2π` on the left, `0` on the right. -/
def gate (s : Side) : ℝ := s.select (2 * π) 0

/-- The lifted path with the lap at its start, in the logarithmic coordinate. -/
def Ye (s : Side) (r : Radial) : Set ℂ := range (lc r) ∪ (fun x : ℝ => (x : ℂ)) '' Icc (gate s - 2 * π) (gate s)

/-- A lift of `z` is enclosed by the path and the lap. -/
def Up (s : Side) (r : Radial) (z : ℂ) : Prop := ∃ q ∈ H, wp q ∈ N66_3Fin.Gs s (liftC r) ∧ coverOut Complex.I (wp q) = pt z

/-- `z` lies in an open set off the path, and this set contains the points near a boundary point `x₀` at which two lifts of the path meet. -/
def Dn (s : Side) (r : Radial) (z : ℂ) : Prop := ∃ (U : Set Sph) (t : ℝ≥0) (x₀ ε : ℝ), IsOpen U ∧ IsPreconnected U ∧ U ⊆ half ∧ pt z ∈ U ∧
  pt Complex.I ∉ U ∧ (∀ v, coverOut Complex.I (wp (lc r v)) ∉ U) ∧ 0 < ε ∧
  (∀ y : ℂ, 0 < y.im → ‖y - x₀‖ < ε → coverOut Complex.I (wp (ph r.W t y)) ∈ U) ∧
  (∀ y : ℝ, x₀ - ε < y → y < x₀ → ph r.W t y ∈ Ye s r) ∧ ∀ y : ℝ, x₀ < y → y < x₀ + ε → ph r.W t y - 2 * π ∈ Ye s r

/-- `P` is the past of `i`, described on a dense set of points. -/
def RootPast (s : Side) (r : Radial) (P : Set Sph) : Prop := IsClosed P ∧ P ⊆ closure half ∧ ∃ S : Set ℂ, S ⊆ H ∧ H ⊆ closure S ∧
  P ⊆ closure (P ∩ pt '' S) ∧ ∀ z ∈ S, pt z ∈ P ∧ Up s r z ∨ pt z ∉ P ∧ Dn s r z

/-! ### The steps -/

/-- **The past of `i` in the rooted filling.** -/
def RootStep : Prop := N49_2Fin.Steps → Open35_3 → ∀ (K : ℝ) (s : Side) (G : HGraph), narrow K → rooted K s G → nestedPlain K s G →
  ∀ᵐ h ∂s.rootLaw K, RootPast s (rI K s h) ((G h).byLabel Complex.I).trace

/-- **The root path after the fusion has no double region**. -/
def NoDbl : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, ¬ N66_3Fin.Dbl (Fusion.side (fusedAt K w g u)) (N64_6Fin.Y (fusedAt K w g u))

/-- What is used of a fusion `d` and of the root path `r'` after it. -/
structure Ctx (d : Fusion) (r' : Radial) : Prop where
  base : N64_6Fin.Base d
  good : N65_2Fin.Good d
  whole : N47_2Fin.Whole r'
  gen : N23_1Fin.AllGen r'.W
  lift : N64_6Fin.Y d = liftC r'
  lift₀ : N64_6Fin.X d = liftC (Fusion.r d)
  inj : InjOn (coverDisk d.u) (joined d).occupied

/-- **The six clauses** (deterministic). -/
def DetStep : Prop := ∀ (d : Fusion) (r' : Radial) (P : Set Sph) (B : Curve), Ctx d r' → N64_8Fin.Rough (Fusion.r d) →
    RootPast (Fusion.side d) r' P → (B.byLabel d.u).trace = Fusion.chart d '' P → rootedPastOf d B

/-- **The past in the image of a curve** (deterministic). -/
def MapStep : Prop := ∀ (d : Fusion) (A : Curve), N65_2Fin.Good d → A.trace ⊆ closure half → pt Complex.I ∈ A.trace →
  ((A.map (Fusion.chart d)).byLabel d.u).trace = Fusion.chart d '' (A.byLabel Complex.I).trace

/-! ### The assembly -/

/-- The base of 64.6 holds almost surely. -/
theorem base_ae (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) (h64 : N65_2Fin.Open64_4)
    {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, N64_6Fin.Base (fusedAt K w g u) := by
  have h645 : N64_6Fin.Open64_5 := N64_5Fin.n64_5_of h35 h47 h57 h64
  filter_upwards [h645 K w u hK hw hu, N64_6Fin.innerGraphStep h35 h57 K w u hK hw hu,
    N64_6Fin.footStep h35 h47 h57 (N60_4Fin.n60_4_of h35 h47 N59_1Fin.n59_1) h645 (N64_4Fin.nullStep h35 (N64_4Fin.rootLift_of h57) h63) K w u hK hw hu]
    with g g1 g3 g5
  exact ⟨g1, g3.1.1, g3.1.2.1, g3.1.2.2, g5⟩

/-- The context holds almost surely. -/
theorem ctx_ae (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) (h64 : N65_2Fin.Open64_4) (hD : NoDbl)
    {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, Ctx (fusedAt K w g u) (rI K (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u))) := by
  filter_upwards [base_ae h35 h47 h57 h63 h64 hK hw hu, N65_2Fin.good_ae h35 hK hw hu, N64_5Fin.root_ae h35 hK hw hu, hD K w u hK hw hu,
    N60_4Fin.good_ae h35 h47 (L := ∅) hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _))] with g h1 ⟨_, _, h2⟩ ⟨a1, a2, _, a4, _, _⟩ h3 ⟨h4, _⟩
  have hg := h2 h1.glue.2.2.1.2.1.2.2.1
  exact ⟨h1, hg, a1, a2, a4, N57_2Fin.trace_eq hg.run.whole hg.run.gen _ hg.start,
    N66_3Fin.inj_of h1 hg h3 fun a ha b hb ha' hb' e => N66_3Fin.old_inj h4 h1.oldShape ha hb ha' hb' e⟩

/-- **64.7 from the steps.** -/
theorem statement_of_steps (s1 : RootStep) (s2 : DetStep) (s3 : MapStep) (s4 : N64_8Fin.RoughStep) (hD : NoDbl)
    (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h35 : Open35_3) (h47 : N47_2Fin.Statement)
    (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) (h64 : N65_2Fin.Open64_4) : Statement := by
  intro K w u hK hw hu
  have hS := N49_2Fin.steps_of (N49_1Fin.steps36 h2 h3 h4 h35)
  have hG := fun s => (N49_2Fin.n49_2_repaired h2 h3 h4 h35 K s hK).2.1
  have hR : ∀ s : Side, ∀ᵐ h ∂s.rootLaw K, RootPast s (rI K s h) ((rootFillN K s h).byLabel Complex.I).trace ∧
      (rootFillN K s h).trace = closure half := fun s => by
    filter_upwards [s1 hS h35 K s _ hK (hG s).1 (hG s).2, (hG s).1.2.2.2.2.1] with h a c using ⟨a, c.2⟩
  filter_upwards [ctx_ae h35 h47 h57 h63 h64 hD hK hw hu, N57_2Fin.avg_ae h35 hK hw hu hR, s4 h35 K w u hK hw hu] with g c ⟨a1, a3⟩ b2
  have hI : pt Complex.I ∈ (rootFillN K (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u))).trace := by
    rw [a3]; exact subset_closure ⟨_, N65_2Fin.I_mem, rfl⟩
  exact s2 _ _ _ _ c b2 a1 (s3 _ _ c.good a3.le hI)

end IGBlueprint.Lib.N64_7Fin

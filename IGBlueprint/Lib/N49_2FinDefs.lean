import IGBlueprint.S49RootData
import IGBlueprint.Lib.N49_1FinDefs

/-!
# Node 49.2: definitions and steps

The rooted filling is the union of the plain fillings in the domains of the cuts of one branch at small times. Its order of almost every pair
of points is `RuleR`, the rule of 36.2 for the word of the root, and this rule does not depend on the branch or the chart. So one curve has all
projections (`OrderStep` of 36.2: the order determines the curve). Here `g = rootSigned K x h` is the signed field, opening at zero.

The steps, each a `def … : Prop`.
* Laws: `LawStep`, `FineR`/`FineRStep`, `TimeStep`, `MarkovR`, `MoveR`, `CovStep`, `ScaleR`, `RuleMeasR`, `MapMeasR`.
* Deterministic: `ChartR`, `ShiftR`, `ComposeStep`, `SmallStep`, `UnionStep`, `OrdStep`, `ProjStep`, `UniqStep`, `PathStep`, `InjStep`, `CutField`.
* The graph: `PickStep`, `TargetR`, `PhysR`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (rootBranch rooted rootFill rootedPhysical)
export IGBlueprint (radialTarget interiorTarget)
export IGBlueprint (targetBranch plainFill)
export IGBlueprint.Lib.N36_2Fin (J HA Shape Once Prior Rule swl Open35_3)
open IGBlueprint.Lib.N49_1Fin (RT Cts Fine)

/-! ### The statement -/

section Rep

/-- `rootedPhysical` for a graph `G`. -/
def physicalOf (K : ℝ) (s : Side) (G : HGraph) (U : Window) (f : SphereMap) :=
  let P := s.rootLaw K
  let X := fun h => (G h).map f
  AEMeasurable (areaPath U ∘ X) P ∧
  (∀ᵐ h ∂P, IsChord (onSphere U) (f pole) (f pole) (X h) ∧ (X h).fillsByArea U) ∧
  Recovers P (areaPath U ∘ X) G ∧ Recovers P X id ∧
  (∀ a, Lift (points U) (localCoord (InverseOn f half)) a →
    Recovers P X (fieldIn U f a (dual K)) ∧ Recovers P (fieldIn U f a (dual K)) X) ∧
  ∀ v ∈ closure half, ∀ᵐ h ∂P,
    (G h).projectsTo half v (rootBranch K s 0 v h) ∧
    (InjOn f (closure half) →
      (X h).projectsTo (onSphere U) (f v) ((rootBranch K s 0 v h).map f))

/-- **49.2**. -/
def Stm49_2 : Prop := ∀ (K : ℝ) (s : Side), narrow K →
    (Side.left.rootHeight K = Side.right.rootHeight K ↔ K = 6) ∧
    rooted K s (rootFill K s) ∧
    ∀ U f, Bornology.IsBounded (points U) → Extended f half (onSphere U) →
      rootedPhysical K s U f

end Rep

/-! ### The objects -/

/-- The label of the mark of the root: `circular` numbers the right mark 1 and the left mark 3. -/
def ix (s : Side) : ℕ := s.select 3 1

/-- The law of the signed field. -/
abbrev JR (K : ℝ) (s : Side) : Measure HField := (s.rootWord K).field K

/-- The branch to `v`. -/
abbrev RR (K : ℝ) (s : Side) (v : ℂ) (g : HField) : Radial := radialTarget K (s.rootWord K) v g

/-- The branch to `v` as a curve. -/
abbrev TR (K : ℝ) (s : Side) (v : ℂ) (g : HField) : Curve := targetBranch K (s.rootWord K) (pt v) g

/-- The cut of the branch to `u` at the time `t`. -/
def cr (K : ℝ) (s : Side) (u : ℂ) (g : HField) (t : ℝ≥0) : OneCut := ⟨u, RR K s u g, ix s, t⟩

/-- The gap of the mark `i`. -/
def gq (i : ℕ) (r : Radial) : Angle := fun t => r.V i t - r.W t

/-- One path of the branch to `v`. The mark starts at the tip, on the side `s`. -/
structure FineR (s : Side) (v : ℂ) (r : Radial) : Prop where
  life : r.life = ⊤
  valid : r.valid
  cW : Continuous r.W
  cV : ∀ i, Continuous (r.V i)
  start : r.W 0 = 2 * v.arg
  gap : ∀ t, gq (ix s) r t ∈ Icc 0 (2*π)
  free : ∀ t, noCollisionTime (gq (ix s) r) t
  mark : ∀ t, r.V (ix s) t = 2 * v.arg + s.select (2*π) 0 + cotInt (gq (ix s) r) t
  tends : Tendsto r.tip atTop (𝓝 0)

/-- `r'` is the path `r` after the time `T`, turned such that the mark `i` starts at `2π`. -/
def ResR (i : ℕ) (r r' : Radial) (T : ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, r'.W t = r.W (T+t) + (2*π - r.V i T) ∧ r'.V 1 t = r.V i (T+t) + (2*π - r.V i T)

/-- The gaps at which the branch is cut. -/
def lvl (s : Side) (n : ℕ) : ℝ := s.select (2*π - ((n:ℝ)+1)⁻¹) ((n:ℝ)+1)⁻¹

/-- The time of the cut: the first time at which the gap is `lvl s n`, and at most one. -/
def tl (K : ℝ) (s : Side) (u : ℂ) (n : ℕ) (g : HField) : ℝ≥0 :=
  sInf (insert 1 {t | gq (ix s) (RR K s u g) t = lvl s n})

/-- The target in the half-plane of the cut at the gap `lvl s n`. -/
def ul (s : Side) (n : ℕ) : ℂ := cis ((fullTurn - lvl s n)/2)

/-- **The order rule for the root**: the branch to `v` separates `w`, and then the mark of the root is apart from the tip. -/
def RuleR (K : ℝ) (s : Side) (v w : ℂ) (g : HField) : Prop := let r := RR K s v g
  ∃ ζ ∈ D, diskToHalf v (pt ζ) = pt w ∧ (∃ t, ζ ∉ r.dom t) ∧ r.V (ix s) (swl r ζ) - r.W (swl r ζ) ∈ Ioo 0 (2*π)

/-- The clauses for one rooted curve. -/
def Loop (A : Curve) : Prop := A.start = pt 0 ∧ A.finish = pt 0 ∧ A.trace = closure half ∧ N36_2Fin.Sparse A

/-- The order of almost every pair of points is given by the rule. -/
def SortedR (K : ℝ) (s : Side) (A : Curve) (g : HField) : Prop := ∀ᵐ p ∂HA.prod HA, Prior A p.2 p.1 ↔ RuleR K s p.1 p.2 g

/-- The point `v` in the chart at `x`, with the root at zero. -/
def bk (x : ℝ) (v : ℂ) : ℂ := -(v - x)⁻¹

/-- The blocks of the curve `A` in the domains of the cuts of the branch to `u` are the plain fillings. -/
def Blocky (K : ℝ) (s : Side) (u : ℂ) (A : Curve) (g : HField) : Prop := ∀ᶠ n in atTop, let c := cr K s u g (tl K s u n g)
  c.separated ∧ A.singleBlock c.U ∧ A.inBlock c.U = (plainFill K (c.field K g)).map c.f

/-- The nested cuts. -/
structure Nest (φ ψ : ℕ → SphereMap) (U V : ℕ → Region) (B : ℕ → Curve) : Prop where
  ext : ∀ n, Extended (φ n) half (U n)
  sub : ∀ n, U n ⊆ half
  ext' : ∀ n, Extended (ψ n) half (V n)
  sub' : ∀ n, V n ⊆ half
  comp : ∀ n, ∀ x ∈ closure half, φ (n+1) (ψ n x) = φ n x
  img : ∀ n, U n = φ (n+1) '' V n
  shape : ∀ n, Shape (B n)
  sparse : ∀ n, N36_2Fin.Sparse (B n)
  block : ∀ n, (B (n+1)).singleBlock (V n) ∧ (B (n+1)).inBlock (V n) = (B n).map (ψ n)
  small : ∀ O ∈ 𝓝 (pt 0), ∀ᶠ n in atTop, half \ U n ⊆ O
  init : Tendsto (fun n => φ n (pt 0)) atTop (𝓝 (pt 0))
  fin : Tendsto (fun n => φ n pole) atTop (𝓝 (pt 0))

/-! ### Laws -/

section Law

/-- **The laws of the fields**, and the change of the chart at the root. -/
def LawStep : Prop := ∀ K s, narrow K →
  (∀ x, HasLawOn (s.rootLaw K) (rootSigned K x) (JR K s) ∧ Recovers (s.rootLaw K) (rootSigned K x) id) ∧
  ∀ x a : ℝ, 0 < a → let F := translate x ∘ dilation a
    HasLawOn (s.rootLaw K) (pullAdd hWin (localCoord F) 0) (s.rootLaw K) ∧
    ∀ᵐ h ∂s.rootLaw K, rootSigned K 0 (pullAdd hWin (localCoord F) 0 h) = scaleField a⁻¹ (rootSigned K x h)

/-- **The paths of the branches.** -/
def FineRStep : Prop := ∀ K s, narrow K → ∀ v ∈ H, ∀ᵐ g ∂JR K s, FineR s v (RR K s v g)

/-- **The times of the cuts** are stops, and the cuts shrink to the root. -/
def TimeStep : Prop := ∀ K s, narrow K → ∀ u ∈ H, (∀ n, radialStop (JR K s) (RR K s u) (ix s) (tl K s u n)) ∧
  ∀ᵐ g ∂JR K s, (∀ᶠ n in atTop, gq (ix s) (RR K s u g) (tl K s u n g) = lvl s n) ∧
    Antitone (fun n => tl K s u n g) ∧ Tendsto (fun n => tl K s u n g) atTop (𝓝 0)

/-- **The strong Markov property**: after a cut the field in the half-plane of the cut is the plain field, and the branch is its branch. -/
def MarkovR : Prop := ∀ K s, narrow K → ∀ v ∈ H, ∀ T, radialStop (JR K s) (RR K s v) (ix s) T →
  let P := (JR K s).restrict {g | (cr K s v g (T g)).separated}
  Given P (fun g => (T g, oneMark (RR K s v g) (ix s) (T g))) (fun g => (cr K s v g (T g)).field K g) (fun _ => J K) ∧
    ∀ᵐ g ∂P, let r' := RT K (cr K s v g (T g)).v ((cr K s v g (T g)).field K g)
      Cts r' ∧ ResR (ix s) (RR K s v g) r' (T g)

/-- **Change of the target**: a stop of the branch to `u` is a stop of the branch to `v` as long as `v` is not separated. -/
def MoveR : Prop := Open35_3 → ∀ K s, narrow K → ∀ u ∈ H, ∀ v ∈ H, ∀ T, radialStop (JR K s) (RR K s u) (ix s) T →
  ∃ S : ℕ → HField → ℝ≥0, (∀ n, radialStop (JR K s) (RR K s v) (ix s) (S n)) ∧
    ∀ᵐ g ∂JR K s, (cr K s u g (T g)).separated → pt v ∈ (cr K s u g (T g)).U →
      ∃ n, N49_1Fin.Same K g (cr K s u g (T g)) (cr K s v g (S n g))

/-- **The branches do not depend on the chart at the root.** -/
def CovStep : Prop := ∀ K s, narrow K → ∀ x : ℝ, ∀ v ∈ H, ∀ᵐ h ∂s.rootLaw K,
  (∀ w ∈ H, RuleR K s (bk x v) (bk x w) (rootSigned K x h) ↔ RuleR K s (bk 0 v) (bk 0 w) (rootSigned K 0 h)) ∧
    rootBranch K s x (pt v) h = rootBranch K s 0 (pt v) h

/-- **Change of the scale.** -/
def ScaleR : Prop := ∀ K s, narrow K → ∀ v ∈ H, ∀ t : ℝ, 0 < t → ∀ g, RR K s v (scaleField t g) = RR K s (t * v) g

/-- **The order rule is measurable.** -/
def RuleMeasR : Prop := ∀ K s, narrow K →
  MeasurableSet {p : ℂ × HField | p.1 ∈ H ∧ Cts (RR K s p.1 p.2)} ∧
  MeasurableSet {p : (ℂ × ℂ) × HField | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ Cts (RR K s p.1.1 p.2) ∧ RuleR K s p.1.1 p.1.2 p.2}

/-- **The chart of the cut is measurable.** -/
def MapMeasR : Prop := ∀ K s, narrow K → ∀ u ∈ H, ∀ T : HField → ℝ≥0, AEMeasurable T (JR K s) →
  NullMeasurableSet {g | (cr K s u g (T g)).separated} (JR K s) ∧ ∃ φ : ℂ × HField → ℂ, Measurable φ ∧
    ∀ᵐ g ∂JR K s, (cr K s u g (T g)).separated → ∀ z ∈ H, φ (z, g) = localCoord (cr K s u g (T g)).f z

end Law

/-! ### Deterministic steps -/

section Det

/-- **The chart of a cut.** -/
def ChartR : Prop := ∀ s v r T, v ∈ H → FineR s v r → let c : OneCut := ⟨v, r, ix s, T⟩
  c.separated → c.v ∈ H ∧ Extended c.f half c.U ∧ c.f (pt c.v) = pt c.u ∧ c.U ⊆ half

/-- **The rule before the cut is the rule after the cut.** -/
def ShiftR : Prop := ∀ K s v g g' T, v ∈ H → let c := cr K s v g T
  FineR s v (RR K s v g) → c.separated → Cts (RT K c.v g') → ResR (ix s) (RR K s v g) (RT K c.v g') T →
    ∀ w' ∈ H, ∀ w, c.f (pt w') = pt w → (RuleR K s v w g ↔ Rule K c.v w' g')

/-- **A cut after a cut.** -/
def ComposeStep : Prop := ∀ s q r r' T₁ T₂, q ∈ H → FineR s q r → T₂ ≤ T₁ →
  let c₁ : OneCut := ⟨q, r, ix s, T₁⟩
  let c₂ : OneCut := ⟨q, r, ix s, T₂⟩
  c₁.separated → c₂.separated → Fine c₂.v r' → ResR (ix s) r r' T₂ →
    let c : OneCut := ⟨c₂.v, r', 1, T₁ - T₂⟩
    Extended c.f half c.U ∧ c.U ⊆ half ∧ (∀ x ∈ closure half, c₂.f (c.f x) = c₁.f x) ∧ c₁.U = c₂.f '' c.U

/-- **The domains of the cuts exhaust the half-plane**, and their two marked points tend to the root. -/
def SmallStep : Prop := ∀ s q r, q ∈ H → FineR s q r → ∀ T : ℕ → ℝ≥0, Tendsto T atTop (𝓝 0) →
  (∀ O ∈ 𝓝 (pt 0), ∀ᶠ n in atTop, half \ (⟨q, r, ix s, T n⟩ : OneCut).U ⊆ O) ∧
  ((∀ n, (⟨q, r, ix s, T n⟩ : OneCut).separated) → Tendsto (fun n => (⟨q, r, ix s, T n⟩ : OneCut).f (pt 0)) atTop (𝓝 (pt 0)) ∧
    Tendsto (fun n => (⟨q, r, ix s, T n⟩ : OneCut).f pole) atTop (𝓝 (pt 0)))

/-- **The union of nested blocks.** -/
def UnionStep : Prop := ∀ φ ψ U V B, Nest φ ψ U V B →
  ∃ G : Curve, Loop G ∧ ∀ n, G.singleBlock (U n) ∧ G.inBlock (U n) = (B n).map (φ n)

/-- **The order in a block.** -/
def OrdStep : Prop := ∀ (G B : Curve) (f : SphereMap) (U : Region), G.trace = closure half → Shape B → N36_2Fin.Sparse B → Extended f half U →
  U ⊆ half → G.singleBlock U → G.inBlock U = B.map f → ∀ v ∈ H, ∀ w ∈ H, Prior G (localCoord f w) (localCoord f v) ↔ Prior B w v

/-- **The projection of the union to the target of the cuts.** -/
def ProjStep : Prop := ∀ s q r G, q ∈ H → FineR s q r → Loop G → ∀ (T : ℕ → ℝ≥0) (r' : ℕ → Radial) (B : ℕ → Curve),
  Tendsto T atTop (𝓝 0) → (∀ n, let c : OneCut := ⟨q, r, ix s, T n⟩
    c.separated ∧ Shape (B n) ∧ (B n).projectsTo half (pt c.v) ((r' n).path.map (diskToHalf c.v)) ∧ Once (B n) c.v ∧ N36_2Fin.Sparse (B n) ∧
      Fine c.v (r' n) ∧ ResR (ix s) r (r' n) (T n) ∧ G.singleBlock c.U ∧ G.inBlock c.U = (B n).map c.f) →
    G.projectsTo half (pt q) (r.path.map (diskToHalf q)) ∧ Once G q

/-- **The projection is unique.** -/
def UniqStep : Prop := ∀ (G : Curve) (x : Sph) (b b' : Curve), Loop G → x ∈ closure half →
  G.projectsTo half x b → G.projectsTo half x b' → b = b'

/-- **The curve determines the driver and the mark.** -/
def PathStep : Prop := ∀ s q r r', q ∈ H → FineR s q r → FineR s q r' →
  r.path.map (diskToHalf q) = r'.path.map (diskToHalf q) → r.W = r'.W ∧ r.V (ix s) = r'.V (ix s)

/-- **A chart is injective on the curves.** -/
def InjStep : Prop := ∀ (A B : Curve) (f : SphereMap) (U : Region), Shape A → N36_2Fin.Sparse A → Shape B → N36_2Fin.Sparse B →
  Extended f half U → A.map f = B.map f → A = B

/-- **The fields in the domains of the cuts determine the field.** -/
def CutField : Prop := ∀ K s q r r' g g', q ∈ H → FineR s q r → FineR s q r' → r.W = r'.W → r.V (ix s) = r'.V (ix s) →
  ∀ T : ℕ → ℝ≥0, Tendsto T atTop (𝓝 0) → (∀ n, (⟨q, r, ix s, T n⟩ : OneCut).separated ∧
    (⟨q, r, ix s, T n⟩ : OneCut).field K g = (⟨q, r', ix s, T n⟩ : OneCut).field K g') → g = g'

end Det

/-! ### The graph -/

section Graph

/-- **A measurable choice of the curve with the order of the rule.** -/
def PickStep : Prop := ∀ K s, narrow K → ∃ G : HGraph, Measurable G ∧
  ∀ᵐ g ∂JR K s, ∀ A, Loop A → SortedR K s A g → G g = A

/-- **From a dense set of targets to each target.** -/
def TargetR : Prop := Open35_3 → ∀ K s, narrow K → ∀ (P : Measure HField) (φ : HField → HField), HasLawOn P φ (JR K s) →
  ∀ G : HField → Curve, (∀ᵐ h ∂P, Loop (G h)) → ∀ S : Set ℂ, S ⊆ H → S.Countable → H ⊆ closure S →
    (∀ᵐ h ∂P, ∀ y ∈ S, (G h).projectsTo half (pt y) (TR K s y (φ h)) ∧ Once (G h) y) →
      ∀ v ∈ closure half, ∀ᵐ h ∂P, (G h).projectsTo half v (targetBranch K (s.rootWord K) v (φ h))

/-- **The rooted filling of a bounded domain.** -/
def PhysR : Prop := ∀ K s, narrow K → ∀ G : HGraph, rooted K s G → ∀ (U : Window) (f : SphereMap),
  Bornology.IsBounded (points U) → Extended f half (onSphere U) → physicalOf K s G U f

end Graph

end IGBlueprint.Lib.N49_2Fin

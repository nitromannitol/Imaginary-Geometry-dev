import IGBlueprint.Lib.N47_2FinWalFix
import IGBlueprint.Lib.N29_8PlaneRel

/-!
# Node 47.2, step `LawStep`: codes of the cells in the half-plane of a slit

A code `c : Cod` is a map of the closed half-plane (with its value at the pole), the lift of its secants, the lift of its derivative, the
word, and the secants of a walk from one time to its end. `Rel K p L R n c`: the code belongs to the component between the walks `L`, `R`
which contains the point `n` of `planeList` as the first one; the data on the line are those of `p`. `GoodAt K p L R ν`: under the law `ν`
the fields in the cells are independent and have the laws of their words, and the pieces of the chord are read from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N29_8Plane (Hs ext0)

/-- The closed half-plane, the closed half of the sphere, the pairs of different points, the times before the end. -/
abbrev Ch := {z : ℂ // z ∈ closure H}
abbrev Cp := {p : Sph // p ∈ closure half}
abbrev Dm := {q : Ch × Ch // q.1 ≠ q.2}
abbrev Ic := {r : ℝ // r ∈ Ico (0 : ℝ) 1}

/-- The space of codes. -/
abbrev Cod := (C(Cp, Sph) × C(Ch, ℂ)) × (C(Dm, ℝ) × C(Hs, ℝ)) × Word × (C(Ic, ℝ) × (ℝ × ℝ × ℝ × ℝ))

namespace Cod

variable (c : Cod)

/-- The map on the sphere. -/
def sp (p : Sph) : Sph := open Classical in if h : p ∈ closure half then c.1.1 ⟨p, h⟩ else pole
/-- The map on the plane. -/
def f (z : ℂ) : ℂ := open Classical in if h : z ∈ closure H then c.1.2 ⟨z, h⟩ else 0
/-- The lift of the secants. -/
def tn (z w : ℂ) : ℝ := open Classical in
  if h : (z ∈ closure H ∧ w ∈ closure H) ∧ z ≠ w then c.2.1.1 ⟨(⟨z, h.1.1⟩, ⟨w, h.1.2⟩), fun e => h.2 (congrArg Subtype.val e)⟩ else 0
/-- The lift of the derivative. -/
def ar : ℂ → ℝ := ext0 c.2.1.2
def v : Word := c.2.2.1
/-- The secants of the walk from the time `t`. -/
def th (r : ℝ) : ℝ := open Classical in if h : r ∈ Ico (0 : ℝ) 1 then c.2.2.2.1 ⟨r, h⟩ else 0
def t : ℝ := c.2.2.2.2.1
def t' : ℝ := c.2.2.2.2.2.1
def x : ℝ := c.2.2.2.2.2.2.1
def y : ℝ := c.2.2.2.2.2.2.2

/-- The chamber of a code. -/
def cham : Chamber := ⟨pt '' (c.f '' H), c.sp pole, c.sp (pt 0)⟩

/-- The field in the cell. -/
def act (K : ℝ) (h : HField) : HField := signedIn (dual K) (coordField hWin c.f c.ar (chi (dual K)) h)

end Cod

/-- The data on the line at the tip. -/
abbrev tipB (K : ℝ) (p : Word × ℝ) : Steps := tipSteps (dual K) p.1 p.2

/-- **The data on the sides of the cell**: on each interval without marks they are those on the line, or those of a walk. -/
def WordOK (K : ℝ) (b : Steps) (c : Cod) : Prop :=
  ∀ s : Side, ∀ p q : ℝ, p < q → Icc p q ⊆ s.ray → Disjoint (Icc p q) (c.v.outerSteps K).changes →
    (∀ x ∈ Icc p q, (c.f x).im = 0 ∧ (c.f x).re ∉ b.changes ∧ (c.v.outerSteps K).value x = b.value (c.f x).re) ∨
    ((∀ p' q', p ≤ p' → p' < q' → q' ≤ q → ∃ x ∈ Ioo p' q', 0 < (c.f x).im) ∧
      ∀ x ∈ Icc p q, (c.v.outerSteps K).value x = -s.sign * lam K)

/-- **The lift of the secants of the map is the lift along one of the walks.** -/
def Pin (L R : Curve) (c : Cod) : Prop :=
  ∃ s : Side, let W := s.select L R
    0 ≤ c.t ∧ c.t < c.t' ∧ c.t' < 1 ∧ c.x ∈ s.ray ∧ c.y ∈ s.ray ∧
    (∀ r ∈ Icc c.t c.t', W.run r ∈ half) ∧ W.run c.t = pt (c.f c.x) ∧ W.run c.t' = pt (c.f c.y) ∧
    (∀ r ∈ Ico c.t' 1, ArgOf (c.th r) (value (W.run r) - value (W.run c.t))) ∧
    (∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), c.th r ∈ Ioo (-ε) (π + ε)) ∧
    c.th c.t' = c.tn c.x c.y + s.select π 0

/-- **A code of a cell between the walks.** -/
structure Rel (K : ℝ) (p : Word × ℝ) (L R : Curve) (n : ℕ) (c : Cod) : Prop where
  hol : DifferentiableOn ℂ c.f H
  val : ∀ z ∈ closure H, c.sp (pt z) = pt (c.f z)
  inj : InjOn c.sp (closure half)
  up : ∀ z ∈ H, c.f z ∈ H
  off : ∀ z ∈ H, pt (c.f z) ∉ L.trace ∧ pt (c.f z) ∉ R.trace
  base : ∃ z ∈ H, c.f z = planeList n
  first : ∀ i < n, ∀ z ∈ H, c.f z ≠ planeList i
  rgt : ∀ x : ℝ, 0 ≤ x → pt (c.f x) ∈ R.trace
  lft : ∀ x : ℝ, x ≤ 0 → pt (c.f x) ∈ L.trace
  far : c.sp pole ∈ L.trace ∧ c.sp pole ∈ R.trace
  ord : L.precedes (c.sp (pt 0)) (c.sp pole) ∧ R.precedes (c.sp (pt 0)) (c.sp pole)
  pair : ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → ArgOf (c.tn z w) ((c.f w - c.f z) / (w - z)) ∧ c.tn z w = c.tn w z
  arg : ∀ z ∈ H, Tendsto (fun m : ℕ => c.tn z (z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ))) atTop (𝓝 (c.ar z))
  leg : c.v.legal
  fil : ∀ s r, 0 ≤ r → c.v.cum s r ≤ crit K
  wrd : WordOK K (tipB K p) c
  pin : Pin L R c

/-- The point `n` of `planeList` lies between the walks. -/
def Btw (L R : Curve) (n : ℕ) : Prop := ∃ V ∈ InteractingSLE.betweenComponents R.finiteTrace L.finiteTrace, planeList n ∈ V

/-- One of the walks has a point in the open half-plane. -/
def Into (L R : Curve) : Prop := (∃ r ∈ Ioo (0 : ℝ) 1, L.run r ∈ half) ∨ ∃ r ∈ Ioo (0 : ℝ) 1, R.run r ∈ half

/-- The path at the tip, from the pole to the tip, read from the field `h`. -/
def out (K : ℝ) (p : Word × ℝ) (h : HField) : Curve :=
  (jointGraph ((K, (tipB K p).innerWord K), signedIn (dual K) h)).map exchange

/-- **The piece of the path in the cell is read from the field in the cell.** -/
def Drn (K : ℝ) (p : Word × ℝ) (c : Cod) (h : HField) : Prop :=
  c.cham.piece (out K p h) = (jointGraph ((K, c.v), c.act K h)).map (c.sp ∘ exchange)

/-- **The cells under a law of the field at the tip.** -/
structure GoodAt (K : ℝ) (p : Word × ℝ) (L R : Curve) (ν : Measure HField) : Prop where
  ex : Into L R → ∀ n, Btw L R n → ∃ i ≤ n, ∃ c, Rel K p L R i c ∧ ∃ z ∈ H, c.f z = planeList n
  law : ∀ n, Btw L R n → ∀ c, Rel K p L R n c → HasLawOn ν (c.act K) (c.v.field K) ∧ ∀ᵐ h ∂ν, Drn K p c h
  ind : ∀ S : Finset ℕ, (∀ n ∈ S, Btw L R n) → ∀ c : ℕ → Cod, (∀ n ∈ S, Rel K p L R n (c n)) →
    iIndepFun (fun (n : S) => (c n).act K) ν

/-- The two walks for the step data `b` and the field `h`. -/
def wks (K : ℝ) (b : Steps) (h : HField) : Curve × Curve := (Wal.wk (dual K) b .left h, Wal.wk (dual K) b .right h)

/-- **The cells for fixed step data** (the first paper, Theorem 1.4). -/
def FixStep : Prop := ∀ (K : ℝ) (p : Word × ℝ), 4 < K → (tipB K p).permits (dual K) tipPlan →
  ∀ θ : Kernel (Curve × Curve) HField, IsMarkovKernel θ →
    (tipB K p).law.map (fun h => (wks K (tipB K p) h, h)) = (tipB K p).law.map (wks K (tipB K p)) ⊗ₘ θ →
    ∀ᵐ h ∂(tipB K p).law, GoodAt K p (wks K (tipB K p) h).1 (wks K (tipB K p) h).2 (θ (wks K (tipB K p) h))

/-- **The good laws are measurable up to null sets.** -/
def MeaStep : Prop := ∀ (K : ℝ), 4 < K → ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (p : X → Word × ℝ) (L R : X → Curve),
  Measurable p → Measurable L → Measurable R → ∀ κ : Kernel X HField, IsMarkovKernel κ → ∀ μ : Measure X, IsFiniteMeasure μ →
    NullMeasurableSet {x | GoodAt K (p x) (L x) (R x) (κ x)} μ

end IGBlueprint.Lib.N47_2FinLaw

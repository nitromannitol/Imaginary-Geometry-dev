import MoT.ZipCode
import MoT.ZipSkel

/-!
# Statements of Sections 34 and 35, words

Texts: `48-bank.tex`, `49-slide.tex`.
Everything else is a word of `Zip*.lean`, `For*.lean`, `Lev*.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk35

/-! ## The two-sided marked process of any process with marks -/

section Two
variable {𝓓 : Type}

/-- `Y_t` for `t ≥ 0`, `X^-_{(-t)-}` for `t < 0`. `(Zip.sideCode γ x e F).path` is this word, by definition. -/
def twoPath (y xm : ℝ≥0 → ℝ) (t : ℝ) : ℝ := if 0 ≤ t then y t.toNNReal else Function.leftLim xm (-t).toNNReal

/-- The marks of both half-axes. -/
def twoMark (d dm : ℝ≥0 → 𝓓) (t : ℝ) : 𝓓 := if 0 ≤ t then d t.toNNReal else dm (-t).toNNReal

/-- The marked downward jumps of a path on `ℝ`, on `(time, size, mark)`; `Zip.SideCode.list` is this word. -/
def fallList [MeasurableSpace 𝓓] (y : ℝ → ℝ) (m : ℝ → 𝓓) : Measure (ℝ × ℝ × 𝓓) :=
  Measure.sum fun r : Zip.falls y => Measure.dirac ((r : ℝ), -Lev.jump y r, m r)

/-- Path and marked jumps after the signed shift by `u`: `(Y_{u+t} - Y_u)_t`, every mark kept. -/
def shifted [MeasurableSpace 𝓓] (u : ℝ) (y : ℝ → ℝ) (m : ℝ → 𝓓) : (ℝ → ℝ) × Measure (ℝ × ℝ × 𝓓) :=
  (fun t => y (u + t) - y u, fallList (fun t => y (u + t) - y u) fun t => m (u + t))

theorem sideCode_path (γ : ℝ) (x : HField × Curve) (e : Side) (F : For.Forest γ e.opp) :
    (Zip.sideCode γ x e F).path = twoPath (Zip.netPath γ x e) F.path := rfl

theorem sideCode_mark (γ : ℝ) (x : HField × Curve) (e : Side) (F : For.Forest γ e.opp) :
    (Zip.sideCode γ x e F).mark = twoMark (Zip.markAt γ x e) F.disk := rfl

theorem sideCode_list {γ : ℝ} (s : Zip.SideCode γ) : s.list = fallList s.path s.mark := rfl

end Two

/-! ## Figures as points of one space -/

/-- Upper surface in its chart, forest below the left bank, forest below the right bank: the space of `Zip.Full.law`. -/
abbrev Fig (γ : ℝ) : Type := (HField × Curve) × For.Forest γ Side.left.opp × For.Forest γ Side.right.opp

/-- The two lower forests of a figure, by the side of the bank. -/
def Fig.low {γ : ℝ} (q : Fig γ) : (e : Side) → For.Forest γ e.opp
  | .left => q.2.1
  | .right => q.2.2

/-- The code of a figure. -/
def Fig.code {γ : ℝ} (q : Fig γ) : Zip.Code γ := Zip.codeOf γ q.1 q.low

/-- The figure with its upper surface as a surface. -/
def Fig.surf {γ : ℝ} (q : Fig γ) : DBead γ 1 × For.Forest γ Side.left.opp × For.Forest γ Side.right.opp :=
  (Zip.deco γ q.1, q.2)

/-- The figure of a sample. -/
def figOf {γ : ℝ} {Ω : Type} (h : Ω → HField) (c : Ω → Curve) (F : (e : Side) → Ω → For.Forest γ e.opp) (ω : Ω) : Fig γ :=
  ((h ω, c ω), F .left ω, F .right ω)

/-- **A reader**: one Borel map which gives back almost every figure, in its first-hit chart, from its code. Text, Section 35: "the almost
sure reconstruction in Proposition 33.2", with the two lower forests. -/
structure IsReader (γ : ℝ) (R : Zip.Code γ → Fig γ) : Prop where
  meas : Measurable R
  reads : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → HField) (c : Ω → Curve)
    (F : (e : Side) → Ω → For.Forest γ e.opp), Zip.Full γ P h c F → ∀ᵐ ω ∂P, R (figOf h c F ω).code = figOf h c F ω

/-! ## One side of the figure, intrinsically -/

/-- **The space of one side as a topological space with its closed disks**: `X` the space, `Q` the contour, `Dk r φ g` "`φ` is the closed
disk of the time `r`, with field `g`", `s` the code. -/
structure DiskSpace (γ : ℝ) (e : Side) (s : Zip.SideCode γ) (X : Set For.Pos) (Q : ℝ → For.Pos)
    (Dk : ℝ → (Sph → For.Pos) → HField → Prop) : Prop where
  cont : Continuous Q
  proper : ∀ K ⊆ X, IsCompact K → IsCompact (Q ⁻¹' K)
  union : X = range Q ∪ {w | ∃ r φ g, ∃ z ∈ IGBlueprint.H, Dk r φ g ∧ w = φ (pt z)}
  /-- sequences are enough in `X` -/
  metr : TopologicalSpace.MetrizableSpace X
  /-- the closed disks are in `X`, and `φ` is continuous on the closed half-plane with `∞` -/
  closed : ∀ r φ g, Dk r φ g → MapsTo φ (closure half) X ∧ ContinuousOn φ (closure half)
  open_inj : ∀ r φ g, Dk r φ g → InjOn φ half ∧ Disjoint (φ '' half) (range Q)
  open_disj : ∀ r φ g r' φ' g', Dk r φ g → Dk r' φ' g' → r ≠ r' → Disjoint (φ '' half) (φ' '' half)
  /-- one disk for each jump -/
  uniq : ∀ r φ g φ' g', Dk r φ g → Dk r φ' g' → φ = φ' ∧ g = g'
  /-- the coordinate `z ∈ (0, l_r)` runs continuously through the whole boundary without the root -/
  bdry : ∀ r φ g, Dk r φ g → ContinuousOn (Zip.zPt γ e g) (Ioo 0 (-Lev.jump s.path r)) ∧
    Zip.zPt γ e g '' Ioo 0 (-Lev.jump s.path r) = range realPt
  /-- and does not depend on the chart -/
  chart : ∀ r φ g, Dk r φ g → ∀ a b : ℝ, 0 < a → ∀ z,
    Zip.zPt γ e g z = atInfinity (For.affChart a b) (Zip.zPt γ e (chg γ hWin (For.affChart a b) g) z)
  /-- distinct disks shrink to their roots -/
  shrink : ∀ (r : ℕ → ℝ) (φ : ℕ → Sph → For.Pos) (g : ℕ → HField) (w : ℕ → Sph), Function.Injective r →
    (∀ n, Dk (r n) (φ n) (g n)) → (∀ n, w n ∈ closure half) → ∀ x : For.Pos,
      (Tendsto (fun n => φ n (w n)) atTop (𝓝 x) ↔ Tendsto (fun n => φ n pole) atTop (𝓝 x))

/-- **The intrinsic description of one doubly forested side** (Lemma 35.1): the space with its disks, and the rules by which it is read from
the code. -/
structure IsSlide (γ : ℝ) (e : Side) (s : Zip.SideCode γ) (X : Set For.Pos) (Q : ℝ → For.Pos)
    (Dk : ℝ → (Sph → For.Pos) → HField → Prop) : Prop extends DiskSpace γ e s X Q Dk where
  /-- the code is right continuous with left limits, and falls below every level towards `-∞` (else the infimum and the supremum in the two
  rules could be Lean's default value `0`, and would not follow a shift) -/
  cadlag : IsCadlag s.path
  low : ∀ r m : ℝ, ∃ v < r, s.path v < m
  /-- (slidetime) -/
  fibre : ∀ t t', t < t' → (Q t = Q t' ↔ s.path t = s.path t' ∧ s.path t' = sInf (s.path '' Ico t t'))
  /-- each downward jump has a disk -/
  disk : ∀ r ∈ Zip.falls s.path, ∃ φ g, Dk r φ g
  /-- its size, field and root are those of the code -/
  mark : ∀ r φ g, Dk r φ g → r ∈ Zip.falls s.path ∧ For.RDisk.mk γ g = s.mark r ∧ Zip.perim γ g = -Lev.jump s.path r ∧ φ pole = Q r
  /-- (slidepass) -/
  pass : ∀ r φ g, Dk r φ g → ∀ z ∈ Ioo 0 (-Lev.jump s.path r),
    φ (Zip.zPt γ e g z) = Q (sSup {v | v < r ∧ s.path v < s.path r + z})

/-- The side `e` of the figure `(x, F)`, with the list `d` of its exterior beads. -/
def SideSlide (γ : ℝ) (x : HField × Curve) (F : (e : Side) → For.Forest γ e.opp) (e : Side) (d : CutData) : Prop :=
  IsSlide γ e (Zip.codeOf γ x F e) (Zip.sideSpace γ d.out (Zip.forestOf γ x e) (F e))
    (Zip.skel γ d.out (Zip.forestOf γ x e) (F e)) (Zip.DiskAt γ d.out (Zip.forestOf γ x e) (F e))

end MoT.Sk35

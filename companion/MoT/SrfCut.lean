import MoT.SrfMeas
import MoT.SrfChain

/-!
# Cutting a surface along curves, and the position along a bank (text §5, §12, Theorem 15.4)

A sector lies between a left wall and a right wall, two curves from `0` to `∞`; the walls at the two
ends of the half-plane are the two real rays. The pieces of the sector are the components of the
complement of the walls whose left bank runs along the left wall and whose right bank runs along the
right wall. They are ordered along the walls. For a whole-plane slit both walls are the curve itself.
Text, Theorem 15.4: "take the *entire ordered chain* on each side, allowing a single component."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- The finite plane in the sphere. -/
def planeRegion : Region := pt '' univ

/-- The real ray on the side `s`, as a curve from `0` to `∞`. -/
def rayCurve (s : Side) : Curve :=
  Curve.ofFun fun t => if t < 1 then realPt (s.sign * (t / (1 - t))) else pole

/-- One component, with a chart `F` from `(ℍ; 0, ∞)`. The bank `s` is run by the wall `s` during the
time interval `(a s, b s)`: the bank point at distance `x` from `0` in the chart is the point of the
wall at time `u s x`. The chart remembers the access: the two banks may lie over the same points. -/
structure Piece where
  U : Region
  F : SphereMap
  a : Side → ℝ
  b : Side → ℝ
  u : Side → ℝ → ℝ

instance : Inhabited Piece := ⟨⟨∅, id, fun _ => 0, fun _ => 0, fun _ _ => 0⟩⟩

/-- The wall `C` runs along the bank `s` of the chart `F`, outwards. -/
def RunsAlong (F : SphereMap) (s : Side) (C : Curve) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ContinuousOn u (Ioi 0) ∧ StrictMonoOn u (Ioi 0) ∧ u '' Ioi 0 = Ioo a b ∧
    ∀ x > 0, F (realPt (s.sign * x)) = C.run (u x)

/-- `p` is a piece of the sector of `K` between the walls `A .left` and `A .right`. Its two marks are
the points where the two walls enclose it. -/
def IsPiece (K : Region) (A : Side → Curve) (p : Piece) : Prop :=
  IsComp (K \ ((A .left).trace ∪ (A .right).trace)) p.U ∧
    ∀ s, ChordChart p.F p.U ((A s).run (p.a s)) ((A s).run (p.b s)) ∧
      RunsAlong p.F s (A s) (p.a s) (p.b s) (p.u s)

/-- Label and object of an entry. -/
def lab {X : Type} (r : RawChain X) (n : ℕ) : ℝ := ((r n).map Prod.fst).getD 0
def fieldAt (r : RawChain HField) (n : ℕ) : HField := ((r n).map Prod.snd).getD 0

/-- A labelled list of the pieces of one sector in all beads: `idx m` is the bead which contains the
piece `m`, and `out m` is its field in the chart. -/
structure CutData where
  idx : ℕ → ℕ
  piece : ℕ → Piece
  out : RawChain HField

/-- `d` lists the pieces of the sector with the walls `A`, each once, each with the restricted field
in its chart, in the order "first the bead, then the wall". The curves `c` of a bead give its walls. -/
def CutData.Of (d : CutData) (γ : ℝ) (K : Region) {V : Window} {n : ℕ}
    (A : (Fin n → Curve) → Side → Curve) (r : RawChain (Dec V n)) : Prop :=
  (∀ m l' g, d.out m = some (l', g) → ∃ l h c, r (d.idx m) = some (l, h, c) ∧
    IsPiece K (A c) (d.piece m) ∧ g = chg γ hWin (localCoord (d.piece m).F) h) ∧
  (∀ m m', (d.out m).isSome → (d.out m').isSome → d.idx m = d.idx m' →
    (d.piece m).U = (d.piece m').U → m = m') ∧
  (∀ i l h c, r i = some (l, h, c) → ∀ p, IsPiece K (A c) p →
    ∃ m, (d.out m).isSome ∧ d.idx m = i ∧ (d.piece m).U = p.U) ∧
  ∀ m m', (d.out m).isSome → (d.out m').isSome →
    (lab d.out m < lab d.out m' ↔ lab r (d.idx m) < lab r (d.idx m') ∨
      (d.idx m = d.idx m' ∧ (d.piece m).a .left < (d.piece m').a .left))

/-- The sector as an ordered chain of surfaces. The choice of the list does not matter
(`GEN.cut_eq`, open obligation). -/
def cut (γ : ℝ) (K : Region) {V : Window} {n : ℕ} (A : (Fin n → Curve) → Side → Curve)
    (r : RawChain (Dec V n)) : Chain (Bead γ) :=
  if H : ∃ d : CutData, d.Of γ K A r then plainBeads γ H.choose.out else default

/-- The walls of the sector `i ∈ {0, …, n}` of the half-plane with the curves `c 0, …, c (n-1)` in
order from left to right. -/
def walls {n : ℕ} (i : Fin (n + 1)) (c : Fin n → Curve) (s : Side) : Curve :=
  s.select (if h : 0 < i.1 then c ⟨i.1 - 1, by omega⟩ else rayCurve .left)
    (if h : i.1 < n then c ⟨i.1, h⟩ else rayCurve .right)

/-- **The sector `i`** of a chain of beads, each cut by `n` curves. With one curve, the sector `0` is
the chain of surfaces to the left of the curve and the sector `1` the one to the right (DMS 1.2). -/
def sector (γ : ℝ) {n : ℕ} (i : Fin (n + 1)) (r : RawChain (Dec hWin n)) : Chain (Bead γ) :=
  cut γ half (walls i) r

/-- Both walls of a slit plane are the slit. -/
def slitWalls (c : Fin 1 → Curve) (_ : Side) : Curve := c 0

/-- **Cutting the plane along a curve** from `0` to `∞` (DMS 1.5: the surface `(ℂ \ η, h, 0, ∞)`). -/
def coneCut (γ : ℝ) (p : Dec ⊤ 1) : Chain (Bead γ) :=
  cut γ planeRegion slitWalls (RawChain.single p)

/-! ## Position along a bank, and welding -/

/-- Length, on the bank `s` of the whole chain, from its opening point to the point at distance `x`
in the chart of the piece `m`: all earlier beads, and the initial part of this one. Text §4.3: "the
prefix on a bank is the sum of the lengths on that bank of all preceding beads". -/
def bankPos (γ : ℝ) (r : RawChain HField) (s : Side) (m : ℕ) (x : ℝ) : ℝ≥0∞ :=
  (∑' j, if (r j).isSome ∧ lab r j < lab r m then bankTotal γ (fieldAt r j) s else 0) +
    bankLen γ (fieldAt r m) s (Ioc 0 x)

/-- **Matching**: the bank `s` of the chain `d` and the bank `t` of the chain `e` lie on the same
curves, and two bank points sit at the same moment of the same curve exactly when they are at the
same finite quantum length from the opening point. -/
def Matched (γ : ℝ) (d : CutData) (s : Side) (e : CutData) (t : Side) : Prop :=
  (∀ m x, (d.out m).isSome → 0 < x → bankPos γ d.out s m x < ⊤) ∧
  (∀ m x, (e.out m).isSome → 0 < x → bankPos γ e.out t m x < ⊤) ∧
  ∀ m m' x y, (d.out m).isSome → (e.out m').isSome → 0 < x → 0 < y →
    ((d.idx m = e.idx m' ∧ (d.piece m).u s x = (e.piece m').u t y) ↔
      bankPos γ d.out s m x = bankPos γ e.out t m' y)

end MoT
